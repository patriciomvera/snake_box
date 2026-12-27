import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1541740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422862408) (lf 155653) (lf 155653)) (lf 128104447385737) (lf 127008023060679) (lf 1859763)) (node (node (lf 139273) (lf 1187936) (lf 139273) (lf 139273)) (lf 12416606357) (lf 132505178579145) (lf 70927023743041)) (node (node (lf 84628054252200188107194376) (lf 138551351017536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1531963) (lf 53332690001951) (lf 3195163)) (node (lf 53328528777241) (lf 7084410014100092207262) (lf 57731273269289) (lf 3391835))) (node (node (node (lf 1122437) (lf 17046741118) (lf 1122437) (lf 1122437)) (lf 12685025453) (lf 128106595147973) (lf 17114833147)) (node (node (lf 801725406134829203) (lf 117657945423896) (lf 801725406134829203) (lf 801725406134829203)) (lf 1396149973103861798) (lf 1540282755446259734) (lf 141304358969537)) (node (node (lf 120407194837147) (lf 139652339056726) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860061) (lf 53332690051105) (lf 3522857)) (node (lf 1017911383462019235) (lf 141300197744829) (lf 16175145161) (lf 3441009))) (node (node (node (lf 7379382255801213173892) (lf 14362402902) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 14027432133) (lf 139104127525053)) (node (node (lf 47830433718291) (lf 131952670539816) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 1794139) (lf 3285391)) (node (node (lf 10537361557) (lf 136355548954736) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 15906660517) (lf 3350935)) (node (lf 56628003282983) (lf 565315) (lf 1135039063399170220) (lf 3375485))) (node (node (node (lf 253969) (lf 10201735192) (lf 253969) (lf 253969)) (lf 106114751766697) (lf 16040730831) (lf 141304358756543)) (node (node (lf 7895918115861830975622) (lf 109963645616186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719513) (lf 68725987057755) (lf 3260687)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 196819494158374) (lf 3424585)) (node (lf 8486322021408760414342) (lf 1630279) (lf 1657395039200477232) (lf 1089543)))) (node (node (node (node (lf 1204359) (lf 14630821978) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 7896134315035445444742) (lf 2039929)) (node (node (lf 1187977) (lf 16107315312) (lf 1187977) (lf 1187977)) (lf 12685090965) (lf 14832672917) (lf 70926889590849)) (node (node (lf 720660063086346376) (lf 13422559304) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911276699) (lf 52232909938719) (lf 3522847)) (node (lf 106113677910169) (lf 9371806279240076607646) (lf 66527500509225) (lf 3473761))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 15906349229) (lf 8560226109437932765320) (lf 17114816699)) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (lf 105015777091763) (lf 14430027926) (lf 141304224686273)) (node (node (lf 102815008776339) (lf 136354072559706) (lf 102815008776339) (lf 102815008776339)) (lf 12953559227) (lf 106390194929471084095471648) (lf 3260721)) (node (lf 11342749859) (lf 141300197744817) (lf 15638012073) (lf 3539313))) (node (node (node (lf 630801) (lf 1106016) (lf 630801) (lf 630801)) (lf 35737416622121) (lf 15906480325) (lf 1139548160517701820)) (node (node (lf 47830836371475) (lf 102266795671606) (lf 47830836371475) (lf 47830836371475)) (lf 31339772715033) (lf 1558297154291458074) (lf 3482023)) (node (node (lf 12684894365) (lf 139654620758136) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401632412) (lf 15637979301) (lf 3473729)) (node (lf 88859811084653856798556166) (lf 15235342531) (lf 140203907735759) (lf 3473789))) (node (node (node (lf 9961593105864873607174) (lf 12215001142) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 1071978771065200838) (lf 1153061709118423230)) (node (node (lf 18143619768329) (lf 126456320278586) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297241) (lf 16980353243) (lf 3227925)) (node (lf 14966595743) (lf 106115691372719) (lf 131407143297191) (lf 3162443)) (node (lf 57727649128487) (lf 56630151028807) (lf 141303419347177) (lf 1187973)))) (node (node (node (node (lf 1597587) (lf 15436128358) (lf 1597587) (lf 1597587)) (lf 483375) (lf 1646665) (lf 8121032761)) (node (node (lf 1204243) (lf 16912621692) (lf 1204243) (lf 1204243)) (lf 103366442500244) (lf 14765555860) (lf 70926621089889)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 1126004373065261210) (lf 122610245099679) (lf 3162407)) (node (lf 864779649745617040) (lf 35737953509409) (lf 15638257833) (lf 3359079))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 745549) (lf 1711438235534327868)) (node (node (lf 1220755) (lf 100066832859176) (lf 1220755) (lf 1220755)) (lf 105015642841255) (lf 53332287348761) (lf 1157564758855909568)) (node (node (lf 837756402579759250) (lf 16107044960) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107373) (lf 1859779) (lf 3473719)) (node (lf 11611218085) (lf 106115288670369) (lf 9150666052579047833768) (lf 3408249))) (node (node (node (lf 9887797121271134814212) (lf 16107233392) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695672361) (lf 663631) (lf 210015311880254)) (node (node (lf 118207768879251) (lf 119858981978166) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023593) (lf 138003676356763) (lf 3178765)) (node (lf 14832607389) (lf 35738356244511) (lf 127558517031076) (lf 3178821)) (node (lf 100617059377319) (lf 13490495683) (lf 1080995317645164718) (lf 3383707))) (node (node (node (lf 1302663) (lf 12886089792) (lf 1302663) (lf 1302663)) (lf 1466531) (lf 62128917192783) (lf 70927023841401)) (node (node (lf 48929945346057) (lf 139650460008506) (lf 48929945346057) (lf 48929945346057)) (lf 12416524441) (lf 16980353229) (lf 3277079)) (node (lf 12819095703) (lf 140200686117023) (lf 1071984270166769830) (lf 3178833)) (node (lf 89464347826474012186542088) (lf 98530627489893313900199942) (lf 9445818464107210014928) (lf 11275378728)))) (node (node (node (node (lf 73733) (lf 16644087928) (lf 73733) (lf 73733)) (lf 401453) (lf 99135164195684672269221896) (lf 140754200363192)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 1540282755513507910) (lf 141304359002361)) (node (node (lf 50031738707987) (lf 126458199326806) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026797) (lf 140202699579551) (lf 3408169)) (node (lf 11208532131) (lf 96718788228421268288176160) (lf 136904835915977) (lf 3539303))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 1679437) (lf 139105067049149)) (node (node (lf 1286293) (lf 117659019165736) (lf 1286293) (lf 1286293)) (lf 855785096552530070) (lf 66526963769417) (lf 3195139)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 15906709731) (lf 3391803)) (node (lf 1368103) (lf 9445602264933595480224) (lf 139104396091597) (lf 3506553))) (node (node (node (lf 1417373) (lf 16912539772) (lf 1417373) (lf 1417373)) (lf 91882494582086001678942224) (lf 778319) (lf 210015244501054)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (lf 12416639145) (lf 137453719216282) (lf 3326221)) (node (lf 2080595991) (lf 69823216705591) (lf 196819561537606) (lf 3227975)) (node (lf 127005875298467) (lf 13758963909) (lf 62129454063665) (lf 3506559))) (node (node (node (lf 1695903) (lf 14362484822) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 62128917192777) (lf 70927023808625)) (node (node (lf 84628054144109948558278664) (lf 12885688384) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136902151184553) (lf 53332690034775) (lf 3473689)) (node (lf 35736342749209) (lf 140200551866543) (lf 62129454243913) (lf 3473751)) (node (lf 128104447402149) (lf 118210990497987) (lf 9445818464106941382832) (lf 12483338298))))) (node (node (node (node (node (lf 286725) (lf 14362001413) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 118211393151171) (lf 16779067570)) (node (node (lf 270353) (lf 15435874321) (lf 270353) (lf 270353)) (lf 12685041813) (lf 941365585509941392) (lf 70927023611969)) (node (node (lf 88520954912905) (lf 139650862661696) (lf 88520954912905) (lf 88520954912905)) (lf 4228358203) (lf 69825498701903) (lf 3277083)) (node (lf 53330676293657) (lf 9371810785588751548590) (lf 66528037642313) (lf 3440987))) (node (node (node (lf 1220741) (lf 1105937) (lf 1220741) (lf 1220741)) (lf 15906250925) (lf 128107132035269) (lf 16980599003)) (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (lf 1396149973103861782) (lf 122609976533143) (lf 141304358904001)) (node (node (lf 102814874558611) (lf 14630518874) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311917) (lf 53332555800657) (lf 3260715)) (node (lf 1351717) (lf 106115691389105) (lf 16175145129) (lf 3457393))) (node (node (node (lf 7379454313395251101828) (lf 14630469639) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 14832771277) (lf 1153060609606910172)) (node (node (lf 30238650343447) (lf 136350717116456) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 6376104027) (lf 3326211)) (node (node (lf 12684861595) (lf 138554572243056) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 15235326117) (lf 3375425)) (node (lf 56628540153895) (lf 581699) (lf 140203907735783) (lf 3391869))) (node (node (node (lf 385041) (lf 11274616849) (lf 385041) (lf 385041)) (lf 132504104607917) (lf 14966972615) (lf 140203773386943)) (node (node (lf 7896026205551489900678) (lf 117660227125306) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136902151184567) (lf 53332555816989) (lf 3326223)) (node (lf 10805829787) (lf 96111964126363120197550110) (lf 131407277777095) (lf 3457353)) (node (lf 8486322024707295297670) (lf 47833655337027) (lf 13577380161131920359472) (lf 139269)))) (node (node (node (node (lf 1335431) (lf 786437) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 8486430125394151096454) (lf 8658034793)) (node (node (lf 1319057) (lf 16643981329) (lf 1319057) (lf 1319057)) (lf 12416491669) (lf 1802436) (lf 70926889525345)) (node (node (lf 828746454143238280) (lf 126457259802696) (lf 828746454143238280) (lf 828746454143238280)) (lf 855787295844221082) (lf 69825364418639) (lf 3178785)) (node (lf 106113677893785) (lf 1581121) (lf 16175145191) (lf 3490145))) (node (node (node (lf 188423) (lf 11274616839) (lf 188423) (lf 188423)) (lf 1062952877965025444) (lf 1044945627757707400) (lf 16846119099)) (node (node (lf 10268876947) (lf 136349643374616) (lf 10268876947) (lf 10268876947)) (lf 105015777091751) (lf 122060220711062) (lf 141303956250817)) (node (node (lf 120407194820755) (lf 138553095848026) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187757) (lf 106390194929471083827036192) (lf 3359031)) (node (lf 11611185315) (lf 141300197744801) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 237573) (lf 15435874311) (lf 237573) (lf 237573)) (lf 62125695688745) (lf 15906611405) (lf 1153060608667254972)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 138003676373211) (lf 3514795)) (node (node (lf 14832378013) (lf 139654889193596) (lf 14832378013) (lf 14832378013)) (lf 1564735) (lf 15906414757) (lf 3506497)) (node (lf 88859811120685952352403462) (lf 124258103099587) (lf 140203907735727) (lf 3506557))) (node (node (node (lf 1302673) (lf 12482723857) (lf 1302673) (lf 1302673)) (lf 8855301943827497287824) (lf 1712209) (lf 1153061708313116862)) (node (node (lf 31338296188951) (lf 131953878499386) (lf 31338296188951) (lf 31338296188951)) (lf 12953526441) (lf 14832853149) (lf 3162391)) (node (lf 10671579287) (lf 106115691372703) (lf 1071984270166999238) (lf 3195211)) (node (lf 31338833174537) (lf 56630687899719) (lf 141303419314385) (lf 10200743941)))) (node (node (node (node (lf 1597603) (lf 16107044869) (lf 1597603) (lf 1597603)) (lf 483363) (lf 48933703852103) (lf 13872528070709319761976)) (node (node (lf 1543675923) (lf 17046683665) (lf 1543675923) (lf 1543675923)) (lf 101167016476820) (lf 14765555860) (lf 70926621089857)) (node (node (lf 32437673631771) (lf 139651399532616) (lf 32437673631771) (lf 32437673631771)) (lf 1126003273486450842) (lf 140202699612367) (lf 3211559)) (node (lf 1335331) (lf 70922862469153) (lf 136905372803303) (lf 3424615))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (lf 385063) (lf 745551) (lf 141304224768237)) (node (node (lf 10537345173) (lf 102265856147496) (lf 10537345173) (lf 10537345173)) (lf 105015642841239) (lf 66526426882121) (lf 1157563659344281792)) (node (node (lf 981871590655615122) (lf 16643981408) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107357) (lf 1859747) (lf 3506487)) (node (lf 11611218085) (lf 7121298999747529801888) (lf 16980517101) (lf 3424633))) (node (node (node (lf 1286289) (lf 16643981319) (lf 1286289) (lf 1286289)) (lf 62126769446957) (lf 5436465223) (lf 1720445434923302974)) (node (node (lf 118208171548823) (lf 12214599734) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023577) (lf 137453853442267) (lf 3195149)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 129757540286628) (lf 3195205)) (node (lf 127005338443943) (lf 13490495683) (lf 1144046262788145326) (lf 3408255))) (node (node (node (lf 1433735) (lf 13422362641) (lf 1433735) (lf 1433735)) (lf 1466515) (lf 53331750395977) (lf 70927023841393)) (node (node (lf 48932092846103) (lf 109964048269376) (lf 48932092846103) (lf 48932092846103)) (lf 16711622825) (lf 16980353181) (lf 3375385)) (node (lf 14966579351) (lf 105015911309487) (lf 1071983720075411622) (lf 3359063)) (node (lf 89464347826477860678582280) (lf 98531217785703672605851654) (lf 9445818464107210014896) (lf 12214255621)))) (node (node (node (node (lf 172037) (lf 16912449541) (lf 172037) (lf 172037)) (lf 3288703013) (lf 99135754527523827993837576) (lf 17181909176)) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 31339772698647) (lf 1540282755513507862) (lf 141304359002353)) (node (node (lf 10404224882845128286226) (lf 131955757547606) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222026781) (lf 1004422578034032798) (lf 3424553)) (node (lf 12013838499) (lf 96718788228421268019740704) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 13422362631) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 663629) (lf 141304224653533)) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 53332287234073) (lf 3219847)) (node (node (lf 4093878299) (lf 136354877866086) (lf 4093878299) (lf 4093878299)) (lf 12953559213) (lf 15638225093) (lf 3522875)) (node (lf 30239321546787) (lf 9445602264933327044768) (lf 139104396091565) (lf 3539321))) (node (node (node (lf 1679517) (lf 17046683655) (lf 1679517) (lf 1679517)) (lf 91882494649641645491191824) (lf 6375989319) (lf 141304358985967)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 12416639129) (lf 137453853434010) (lf 3162383)) (node (lf 4228112407) (lf 69823216705583) (lf 196819561537574) (lf 3260743)) (node (lf 127005875364007) (lf 13758963909) (lf 1657395039200673872) (lf 3539327))) (node (node (node (lf 1695919) (lf 14630469649) (lf 1695919) (lf 1695919)) (lf 12550824099) (lf 101553310987325458780586000) (lf 70927023808609)) (node (node (lf 84628054252200188107210772) (lf 126456722931776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184537) (lf 69825498701915) (lf 3490073)) (node (lf 53328528793625) (lf 140200551866527) (lf 62129454243881) (lf 3490135)) (node (lf 128104984289447) (lf 127007083520195) (lf 9445818463007429755056) (lf 12885426181))))) (node (node (node (node (node (lf 548869) (lf 14362386518) (lf 548869) (lf 548869)) (lf 8560118009301034123428) (lf 127008023044291) (lf 1024121)) (node (node (lf 401425) (lf 15436226662) (lf 401425) (lf 401425)) (lf 12013838485) (lf 1080978823360118928) (lf 70926889590897)) (node (node (lf 101715094446217) (lf 117661166649416) (lf 101715094446217) (lf 101715094446217)) (lf 4228341787) (lf 69825498701855) (lf 3359007)) (node (lf 87045020344130017658339344) (lf 9371810785588751548574) (lf 66528037642281) (lf 3375457))) (node (node (node (lf 1613957) (lf 1187975) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 1044949476249747652) (lf 16980598971)) (node (node (lf 15944596496403) (lf 10201333784) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501730326) (lf 14899929286) (lf 141304224751857)) (node (node (lf 120407060603027) (lf 126458467762266) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311901) (lf 106390194929471084095537232) (lf 3178801)) (node (lf 1315075282931302404) (lf 106115691389089) (lf 16712016073) (lf 3482023))) (node (node (node (lf 237585) (lf 14630838362) (lf 237585) (lf 237585)) (lf 1071961176731410598) (lf 15906513101) (lf 1153060609606910140)) (node (node (lf 47830836387863) (lf 138549740404776) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 6241869851) (lf 3350935)) (node (node (lf 14832345243) (lf 139654083887216) (lf 14832345243) (lf 14832345243)) (lf 16980091053) (lf 15906709701) (lf 3408193)) (node (lf 56628540137507) (lf 13356277955) (lf 132507192058063) (lf 3416479))) (node (node (node (lf 647185) (lf 11275477032) (lf 647185) (lf 647185)) (lf 132504104607913) (lf 16040714439) (lf 1153061709118554334)) (node (node (lf 7896026205551422750854) (lf 119859250413626) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 68725987057693) (lf 3424531)) (node (lf 10805829783) (lf 106115691405495) (lf 131407277777063) (lf 3490121)) (node (lf 1384489) (lf 56629748359235) (lf 13577380161131920359472) (lf 1187845)))) (node (node (node (node (lf 1597575) (lf 1089632) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 8486466157489772093574) (lf 8658034745)) (node (node (lf 1450129) (lf 16644186232) (lf 1450129) (lf 1450129)) (lf 12684927125) (lf 1802388) (lf 70926889525313)) (node (node (lf 828750302635278472) (lf 131954818023496) (lf 828750302635278472) (lf 828750302635278472)) (lf 1126004373065261234) (lf 122610245099727) (lf 3277089)) (node (lf 725166411895472272) (lf 35738356162593) (lf 16712016103) (lf 3514795))) (node (node (node (lf 319495) (lf 11275395112) (lf 319495) (lf 319495)) (lf 1433647) (lf 1044949476249747592) (lf 1144052860663316666)) (node (node (lf 10537312403) (lf 138548666662936) (lf 10537312403) (lf 10537312403)) (lf 105015777091735) (lf 53332287348809) (lf 1157564759124410560)) (node (node (lf 120409073901723) (lf 139652607492186) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187741) (lf 106390194929469984315408416) (lf 3408183)) (node (lf 11611185315) (lf 141300197728441) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 368645) (lf 15436144742) (lf 368645) (lf 368645)) (lf 62126769446959) (lf 1062970472298815684) (lf 2089087)) (node (node (lf 84023517546408279781031942) (lf 109963377180726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136281) (lf 122610379350171) (lf 3547567)) (node (lf 12684861589) (lf 35738356244535) (lf 129757943185604) (lf 3522881)) (node (lf 100616656707747) (lf 1613893) (lf 140203773452495) (lf 3539325))) (node (node (node (lf 1433745) (lf 12483436602) (lf 1433745) (lf 1433745)) (lf 1499315) (lf 53331750412361) (lf 1148555359906676926)) (node (node (lf 48930482233367) (lf 136351925076026) (lf 48930482233367) (lf 48930482233367)) (lf 12953526425) (lf 139103053766861) (lf 3211543)) (node (lf 12819095707) (lf 140200686117047) (lf 1071984270166999206) (lf 3244363)) (node (lf 89462576903014139050622984) (lf 56630687883331) (lf 141303419314353) (lf 10201636888)))) (node (node (node (node (lf 873787397950718084) (lf 16107217008) (lf 873787397950718084) (lf 873787397950718084)) (lf 1342104577880981538) (lf 44535120453641) (lf 141303956185273)) (node (node (lf 1234000593027235859) (lf 17046839422) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103366039732372) (lf 1761367) (lf 70926620958785)) (node (node (lf 50031738724379) (lf 119861129461846) (lf 50031738724379) (lf 50031738724379)) (lf 1126004372998078618) (lf 140202699612319) (lf 3227943)) (node (lf 303139) (lf 96718788228421268288241712) (lf 132506789404873) (lf 3457383))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (lf 516143) (lf 745539) (lf 141304224768221)) (node (node (lf 10537345173) (lf 105564391079976) (lf 10537345173) (lf 10537345173)) (lf 7010591510958326464662) (lf 48934106505241) (lf 3162371)) (node (node (lf 981886983952629915) (lf 16912449632) (lf 981886983952629915) (lf 981886983952629915)) (lf 16980091067) (lf 15504007363) (lf 3522871)) (node (lf 1384613) (lf 9445602264933595545776) (lf 16175177933) (lf 3449251))) (node (node (node (lf 1417361) (lf 16644104312) (lf 1417361) (lf 1417361)) (lf 62126769446953) (lf 6376005711) (lf 1720445434923302974)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 66524279021593) (lf 122060556427418) (lf 3244301)) (node (lf 2214846487) (lf 35738356211759) (lf 129757942939812) (lf 3342661)) (node (lf 127005875314855) (lf 13758931139) (lf 1144045712428351662) (lf 3441023))) (node (node (node (lf 1695879) (lf 13422960712) (lf 1695879) (lf 1695879)) (lf 12550856883) (lf 62127843418185) (lf 70927023841377)) (node (node (lf 31338296188937) (lf 117660629778496) (lf 31338296188937) (lf 31338296188937)) (lf 16711622809) (lf 1135028616763637916) (lf 3408153)) (node (lf 14966841503) (lf 105015911309471) (lf 1908841) (lf 3408215)) (node (lf 89464347826477860678565896) (lf 98531217821735768159698950) (lf 8892402629997261095088) (lf 12214902838)))) (node (node (node (node (lf 303109) (lf 16912523388) (lf 303109) (lf 303109)) (lf 4094009381) (lf 99135754527527676485877768) (lf 16712007864)) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (lf 34638307581975) (lf 1540279456911376406) (lf 141304359002305)) (node (node (lf 10404368998033204142098) (lf 136353804124246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311931) (lf 1144036915530023070) (lf 3457321)) (node (lf 12013854883) (lf 96718788228420168508112928) (lf 128108608430249) (lf 3375473))) (node (node (node (lf 110512261243017) (lf 13422878792) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 630853) (lf 141304224653501)) (node (node (lf 17044108140563) (lf 11275075624) (lf 17044108140563) (lf 17044108140563)) (lf 855785096552431766) (lf 66526963769369) (lf 3227907)) (node (node (lf 6241394717) (lf 138553901154406) (lf 6241394717) (lf 6241394717)) (lf 12953559197) (lf 15638225061) (lf 3277117)) (node (lf 56627600613411) (lf 9445602263833815416992) (lf 16980484301) (lf 3187075))) (node (node (node (lf 1679533) (lf 17046757502) (lf 1679533) (lf 1679533)) (lf 132503030849709) (lf 14027448519) (lf 141304358985951)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 16711622839) (lf 1810525) (lf 3211535)) (node (lf 6375596055) (lf 69823216705567) (lf 1612345848116068390) (lf 3342663)) (node (lf 6715398561535624495238) (lf 1646789) (lf 1657395039200673840) (lf 57349))) (node (node (node (lf 927837191354318982) (lf 14630920282) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550824083) (lf 101553901350691461298487312) (lf 70927023808577)) (node (node (lf 84628054252196339615170568) (lf 131954281152576) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614182553) (lf 53332690034719) (lf 3522841)) (node (lf 53330676293663) (lf 140200551833775) (lf 66527500755017) (lf 3539287)) (node (lf 128105521160359) (lf 118211393167559) (lf 2056419) (lf 12885991488))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14630469637) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 127008023109831) (lf 24965513336)) (node (node (lf 663569) (lf 16107044881) (lf 663569) (lf 663569)) (lf 12685090981) (lf 1080978823225868432) (lf 70926889590881)) (node (node (lf 6789122479188201341064) (lf 119860189937736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371881811994) (lf 69825364451415) (lf 3440927)) (node (lf 87046201075363972919820304) (lf 9371810785588751483038) (lf 62129453998121) (lf 3440993))) (node (node (node (lf 1105927) (lf 10200743943) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 936859236700815496) (lf 17114816731)) (node (node (lf 1243008891726479364) (lf 126454038577176) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11437260579666835849238) (lf 14899929238) (lf 141304224751809)) (node (node (lf 120409073885339) (lf 131956025983066) (lf 120409073885339) (lf 120409073885339)) (lf 11658630518499585654812) (lf 106390194929471084095537184) (lf 3211569)) (node (lf 11342749859) (lf 141300197744825) (lf 16712016041) (lf 3506545))) (node (node (node (lf 368657) (lf 786439) (lf 368657) (lf 368657)) (lf 1450033) (lf 14832738501) (lf 1153060609606779068)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 6376087579) (lf 3449251)) (node (node (lf 10805813397) (lf 138555109113976) (lf 10805813397) (lf 10805813397)) (lf 16980091037) (lf 15906709669) (lf 3440961)) (node (lf 56628540203047) (lf 15235326147) (lf 132507192058031) (lf 3441021))) (node (node (node (lf 385055) (lf 12214255633) (lf 385055) (lf 385055)) (lf 7084346957107568115856) (lf 16040845519) (lf 1153061709118554302)) (node (node (lf 1253401) (lf 12483035194) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 14832853197) (lf 3178773)) (node (lf 12819112095) (lf 140200686117051) (lf 128108608413863) (lf 3539273)) (node (lf 31339370061863) (lf 47834058006599) (lf 141303419363561) (lf 1089553)))) (node (node (node (node (lf 1335443) (lf 15435874309) (lf 1335443) (lf 1335443)) (lf 483373) (lf 8486466157489704943750) (lf 8121032793)) (node (node (lf 1712273) (lf 16912449553) (lf 1712273) (lf 1712273)) (lf 103366442500260) (lf 1605780) (lf 70926889394241)) (node (node (lf 828750302635262088) (lf 136352864600136) (lf 828750302635262088) (lf 828750302635262088)) (lf 9224227824150620029082) (lf 140202699612375) (lf 3178789)) (node (lf 864779649745649808) (lf 35738221944865) (lf 15638257865) (lf 3539297))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 3288719399) (lf 1044949476249731208) (lf 2072701)) (node (node (lf 10537312403) (lf 139648178307096) (lf 10537312403) (lf 10537312403)) (lf 101717107859607) (lf 66526963769431) (lf 1157564759124345024)) (node (node (lf 120409073868947) (lf 15435874400) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 1892579) (lf 3424567)) (node (lf 1351843) (lf 141300197728433) (lf 136904835670185) (lf 3375481))) (node (node (node (lf 630789) (lf 16107044871) (lf 630789) (lf 630789)) (lf 35737416605737) (lf 1695823) (lf 210015311880286)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 35737953443865) (lf 138003542139035) (lf 3383707)) (node (lf 14832345237) (lf 35738356244527) (lf 129757943185572) (lf 3547567)) (node (lf 127004935774371) (lf 1459208065340948484) (lf 140203773452463) (lf 3359103))) (node (node (node (lf 1695889) (lf 12885426193) (lf 1695889) (lf 1695889)) (lf 1532083) (lf 62127843434569) (lf 2105473)) (node (node (lf 31337759301641) (lf 138550948364346) (lf 31337759301641) (lf 31337759301641)) (lf 16711688377) (lf 139103053766813) (lf 3227927)) (node (lf 14966579355) (lf 140200686117039) (lf 1044962122311188646) (lf 3342667)) (node (lf 89464347790445215167578120) (lf 56630687948871) (lf 132506789224625) (lf 11274616837)))) (node (node (node (node (lf 1089541) (lf 16643981317) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 99135754527527676485877828) (lf 17181909224)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (lf 103366442385556) (lf 48934106488855) (lf 70926084087873)) (node (node (lf 50031738740763) (lf 14362083414) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 140202699579599) (lf 3375401)) (node (lf 319523) (lf 96718788228421268288241696) (lf 132506789404841) (lf 3506535))) (node (node (node (lf 1630343) (lf 12885426183) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 1486237360290627650) (lf 141304224768189)) (node (node (lf 1253525) (lf 109962437656616) (lf 1253525) (lf 1253525)) (lf 855785096552530086) (lf 66526426882073) (lf 3187075)) (node (node (lf 981886983952621714) (lf 17046683744) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021037) (lf 15504007331) (lf 3359035)) (node (lf 1417381) (lf 9445602264933595545760) (lf 16175177901) (lf 3473785))) (node (node (node (lf 1679505) (lf 16912449543) (lf 1679505) (lf 1679505)) (lf 91880723694654925561987088) (lf 647239) (lf 1720445434923302974)) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 12953526455) (lf 1126021967399051418) (lf 3260685)) (node (lf 4228128799) (lf 69823350956087) (lf 1892455) (lf 3162439)) (node (lf 127005338427555) (lf 1614019) (lf 1974385) (lf 3473791))) (node (node (node (lf 1433759) (lf 14362001425) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 62128917192781) (lf 70927023841345)) (node (node (lf 84626873552489231146975240) (lf 119859653066816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288604825) (lf 1826911) (lf 3424537)) (node (lf 1318945) (lf 140200551866551) (lf 66528037642343) (lf 3424599)) (node (lf 97318121824421) (lf 113812943986883) (lf 9445818464107209818288) (lf 12482723845)))) (node (node (node (node (lf 565253) (lf 17046683653) (lf 565253) (lf 565253)) (lf 11879686309) (lf 99135754527527676485861384) (lf 140754200363192)) (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 12617996333166656798742) (lf 141304358969585)) (node (node (lf 87421711769747) (lf 138552827412566) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860077) (lf 1144036915261587614) (lf 3506473)) (node (lf 15235080355) (lf 106115691421881) (lf 16712081641) (lf 3408241))) (node (node (node (lf 6198790635083801870468) (lf 14362001415) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 6241755205) (lf 141304224522429)) (node (node (lf 30238247673875) (lf 126455112319016) (lf 30238247673875) (lf 30238247673875)) (lf 855784546461073558) (lf 66526426767385) (lf 3252619)) (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 16980123837) (lf 15906660549) (lf 3277119)) (node (lf 30239724216359) (lf 4765294659) (lf 16980484269) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 10200743953) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607919) (lf 14966989007) (lf 141304358985919)) (node (node (lf 6715326495144419672198) (lf 105565599039546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719529) (lf 53332555817037) (lf 3244303)) (node (lf 6375858207) (lf 69823216672815) (lf 1612345848116068390) (lf 3375433)) (node (lf 8486285992611741450374) (lf 1679557) (lf 1657386792259289136) (lf 1105925))) (node (node (node (lf 1187857) (lf 786449) (lf 1187857) (lf 1187857)) (lf 12416606373) (lf 132505178595529) (lf 70927023743073)) (node (node (lf 84628054252200188107210760) (lf 136352327729216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9150449853405433495704) (lf 69825498701911) (lf 3162395)) (node (lf 35736342732825) (lf 140200551833759) (lf 66527500754985) (lf 3359067)) (node (lf 128104984289445) (lf 127007486189767) (lf 2056371) (lf 13422362629))))))
set_option maxRecDepth 524288 in
private def p1541740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1c058805f002a0f7c2de85310aa528060f889ff0e2d013e02787ef13fa27fe367872b0541095e12b871c93fb007400c871703e227ee2bf858913f326c440749f78a2212aa4f7c1b5051d013e3f2801705421cac36787af009e15d44f7880f13561fec302881b0a5e06d4175833f0a9e0a5c2de85bf0172017a4fac265077927ce33e89f19352194a4f7c04f0aea15dc2be88130ffe181440d89ed87ba06d42d9855493c719f4328404f82ee1f9400b86130cde181440d81b513561fec19f82eb051e0ef414b85ff04c202e432285bd00bd000e0278003018e1fcc3f781b90176277a001c003009e1fbc4f189e9102d27ae17c8265041527a62ba89d493cf172c03e49e38aea278c3f749e58b6617ea4f1c1b901ce26ac22987fa93c30d0402f49df84da0b6415d4003809e1fbc07680eb02b202ec001881713bb169c4ea49db8d4e186a4ecc2f90c39275e38a875e93ab0bcc30e49d38d9e1f3c328400381ce26ac00149d187ae122a4e5c6790c262726328896b8f5e1c563e887ce88a71f943ef80170c0a08cc40d8041036a0bac4e44233836a0bac104404d8d9e25aa001c7fb10061fbc0dc87e50fbe012c3f18017000a000c3ee823305d6013422980690db61b7c35b86bf0e161c543ac8187039206d44e5820504120994020881308221a441f889cf8c2627362ac89a10f5d272e2d485a30ffe204c34884790c26178c394c7b30f6a1e82229c7fb0fde0bac39486cf0ebe114c3ff8605103606d42d489c987ba0cfc2a88601051d271e28784aa92af1f7c00b8605103606d41ee89570aa11ca63c887fb0fde0bac1198729138e1fec3f781b90fca1f7c02587e3002e000c3ee81c9101e1c444d186b700821ffc385820b08a6061c132876310261b2434889a78f6e184a394c591101e16a43ff83e90ab1095e3d287b6809b1fec3f782eb046605dc026804b0fc6000c3ee824704ae1c9439486b70d821c4438681c9030e271c36787af0c2619bc34389a6938f1e442ac89c587c212a24e1c7df002e270613c8277002926fe1718618937315fc4dc880e936f1f943ef82e3057a0dac1b4807c936b1a7432147658d4e1c4e171861a88fb0f7421743938b1a185a10ac41b03d31b2c3b2404f837202ec11981e9009e070c3f982150afe26d2182c6a50c2d08563f9815901da03ac05d804b0fc6007400c87dd03ea1c5c38e86cf0d921e443db826d135a205c30982150e0601a436d86b70e1626ac3fd818705ae19ec15a836d103d08560ac804b0fc600043ee80cd0dda0e4c377404f83d205641198215060a012c3f1800300021f7402781cb0e261c541c9c6bb0d7e1c0436f8393023911b63bb87b50fa9013e40781b901da03ac05d804f0fc6007c00c87dd018e200c4db85751372205c4d187ff0b0e204c297856d0ade170c1f0881f13761f3c367875f083211b403486db0d6e1dc423e81830ff626f617786ab0c3126ee328866f0c2d11b6236880a937315d42c487ff0a5e10042b749b79006203c3f1801f003a006400287dd03ea1c7c365876513461ffc229841b00d20fd436f89a58f5a1d620f4c1b9017607a44d287f2936b26b440b49a584da269415d49b38ca2207a4d2c2d70dff26ac3fd4393886601a20f4c04b02b2000411986ff023a07a407680eb01761f8c00f8019000a1f7406381c31006203c4d28817086601a436d86df0d6e1afc1c987590c260fd43db86c90ec6106c4d8c9a30ffd26be2e185f8934b200c4078247042a0c140bb804d00961f8c00f8019000a1f744d187ff086601a436d86df0d6e1afc38587250eb20fd420d875f0ec21b3c36387cf0f0e26ac3fd818704b60bbc23c89a5135313dc25349a593522692229c01f0032114a4d2c2ef0a4a194c270881f10361a84391c33f07791bfe0f48233037203b407580bb0fc61f7437f87010d6e1aec36e86ed0e2601a44d287f30e461e4436787af135a205c1c98612935b09b416e82ba934b1c9438581e901da03ac05d801f0032031c0e18803101e268c3ff89a5102e0e4c30987b70d921d8c22949a5934a26ae0c1880a934b091c0bb804d00961f8c00f80190ff6061c12d82ef08e2107c3b086c70f4226944d4c66f0d16269e1de833f10352696026804b0fc6061c12d84710bb50e4e392870b009a012c3f18393030e1a4412d44538836114c20f49a3880212a2391c00300021f7406681cb0e070fbc2ac4215809a012c001800102360854381879b0e4526863e88790933f111c02f499d8676017a4cdc5510a9e11242db805e932f11944cb4999839e166c2b74997848601f24cac69f0cc9264e29b8014931b14c44c649918f22263e3e88716931b14cc00a498b86f60de403e49898a66180a4c3c5c90d3619924c2c55b13071cc44c0c7a50f2925864b0800692ff1e842ed497d86f61464336497b818e0a8a4bcc1c3054125de276805e92eb09ec13e801492e71b74369c0510d761b4a35ac6b5000d25c600380510d6a1ef4368496f8fa21caa4b6c6cf07d625ae3c8855892d309bc194830e92cf18044ac496586b219424b1c40109490fde1fb83ca92c301a435c87bf0db9257e36e806892bb073c2b7495b81aa12a24acc1d50add255e30085310a66005405882950c7e12324aac0b1091d254e0d78273050a00544a8c3d7091d253e05b848e929b253448b84b91209253625784b31211) (q (ReplayFast.packedGroup 6 0x1a8440d8a798c0a205a53bc10114eb1ee4537c78d0df529a633789ff05920b343f7881714a3007c00c84a713aa12a427b85750b5e0f8432987ff042a1f624ffc01b003204044ff86f2931702ec0798a6f103e1a844d949758fe6200c001811101761f7c00b898b14a229a41a586c1069a207c3fb8629101612ec3ff831509520fe44ba4a3f9482205c3378a3f0d3e206c409880b097611c43ff84a9094e0f8420084f70a1e203c40384e10a5215844d0878494d31fcc53482c514e7290440b801d0032185c405857509761ffc2d585af10261fbc34b8a2783e2095438e8a27073529c62d5861694d729ac3284a698fe6200c53487f3058a200c52d8803103e19bc53687f2936312ec4d84a69822229a440f82c514df19bc5364a69858a29bc40d866f149a29a2537c66f147e207c536c4a709ee194c535c7d50d8e1cbc1504a6985420e5c533c72b0fa21d0a528c80313161fcc05d8a5094cb295c30b4a6389761ffa530c61714ae1ffc52fc4bb1015295e4d18a5694bb1b1c3d94a5b8cc2129a52cc7b30f6a1d1a52ac5930b5a29544074a57901e16bc52ac1c30fdd27c636787cf13e1294e1ee848a94a3290440b880b09761ffc4d1880f038629163f78a438b5e2752520c4bd101528fe34c89b3901612f440b498b8fe60b14001801b0032040437986cf0e5629041a582a106961bdc36387470de61b3c3e78159147e206c4c5866f0d12290a4c5c34b0fca1f7c02587e300021f741cb839b063a08bc3fb811b0e021aec36e8069089e262c4d94a3f8df61b2c3dc86f70d8e1d1c37986cf0f9e28fc52286f70d8e1d1c5218a4b8c4226ec523c695101526ee3f28017072e0c5c4dd4a418df61b2c3dc86f70d8e1e1c37986cf0f9e1cac0888a471482206c52886f70d8e1d1c5268a4b072e0d343fb862904de0c52526c317063a1fdc1378629061d29065268a4114a3207c527c35705412936337804f103e29261ab8650809f19bc34c869b102e204c3098257009d291e14e8a4710362924525c68f1015292637b86c70e8e1bcc36787cf02220e5c18b831d0fee09bc18786291365291e37d86cb0f721bdc36387870e8e1bcc36787cf147e2904522c81f13c6290e40b86f90d921c7430d861714860bcc3f74a438aea007400c81c303ea203c12a8593102529063f287df0c42199c33484f70a32145c287880b00fa201c2e588130d2e13142934a3f8cde0e6c4abca15103e07de33786990d36205c409861304aa013e2ba85830fde255c3ff4003817603ac0768003009e031c4d587fb0fe605dc00e8019101607dc1a5836d103e13fc50f881705c61d9440d86750ca61f3c3ea86cf0d8e1c5c3bb8a3f0c3215d42d38a28947f0b8c1b6881f09fe1f943ef8369002e0e8424c83e104da26b4148828f035e06d40db80b10172077c02f80150a6a0f561ea83ca943f13fc3ef80170cf6194c3ea86c70eee181424c881b07c20cfc13682d705220a3c05881af002a0ad629883d7079507de3f98a1f0ff61fcc51e87e5067e09b416b8a3907660a3c15a86a90472087c0fb8268947b181440d4a3b8d9e1f3c3294a39867e0b5c1db4a3784ca0eea51ac7f706ee207a519c335061d28c613a82b8945f0b7430d4a2d851a154a515ca030fdd28a60f887ee944f1b243a44a258fae288e4c0855c9443106c3f783eb03aa203a50fca11102d285e1ef805e84af007400c82550b0a07b412b8612942309b416e82b88dff1b2438e404f822202ec027834b142e205c4d587fb143a207c37f8a10943b1a8450dc2ef0c35285e027834b022202ec302881b13561fec19f89e9103e25a4508c7f706b228243f949698c4a25a24f4c7e5002e188434e89bb8c8e19144c7c4f109e61d6e2df805e8e1719bc32746ff84de0ca418546c182b2012c00087dd06a60d5c08d80cd0e021efc37641878f8a1f0a027c803000603ac05d804f102e061c40786c105421fcc4d587fb0fca1f7c4d68a0903b60dac03e840709511bc6297858d0ad51b060fd87ef003a0064395872f0d9e1b1c38b87d503e215d436089bb103d1b060fd87ef003a00644d587fb03e215d4350861683f7166c4ea4187809e205c00180eb02b202ec02580010fba155c37f87f3019a07ec37586ed0de2207c35b86bb0d821c2c380875b023a061c4c787ee830f155c0fd881f0fca1f7c02587e305ce26ac3fd818709f627a422789b703a201f41b58a0893d300143ee86590faa1b1c3c9855b0ac215d41f886190af2284237fc01d00320a8439586cf0e2e27a43f786ff03e127a615087310d921e544f4855a83f707ec50b4a1985c61f7c13689ad141208fc0ef8199051e0e8430d498f803a006416e861d0c3615d450a81f1131e1f3a50bc1770fbe202c0c187fb05c61a841b682b9057a0eec13b823903bd2856337865083f70b9c0bb880b03061fec350836d057a0eec0fd86189427163430e4a118d56204a507c2ef0c311bfe2ba857b1026185c35586fe940f15d42bd881313fb1a7c30b404f9006000c07680eb02b202ec02587e300021f7402787f3019a1bac37686b70d761c2c380811d140e203c3028a0310361fbc297826d13fa180c36786210f9e207c4f98187141b19ec505c4fb0ca5282613682d70571281e4018a030fde27f42bf86cf140b1e442ad4a038fca1f7c00b8605103609b416c89df036a07341478293068a) (ReplayFast.packedGroup 6 0x2ec53f800512ea207a002c9ad05ba18742ba81b90cde007400c89dd0fde07c44f887168007200c05d87e50fbe000c002834b053a0d341ab87f7103e18a450086690cce203c28c8517101601f425d85cb0ffe204c25483e10c2e039c2d787ee800b03cc07680bb14c229ca001c0c3100603cc07680bb0fc600143ee8003053a0d5c1aa881f147e280434f8069101e202c40986df09761afc3ff875907e22914073c01d0032281c12a81ef13221572001c66f0006207c500869f101e202c40984bb0ffe291400e8019140e070c513400380062804407400393ba1fbc33781c314d9000600180bb01ce031c3f9811b0002205c0ac89e707ff0b5416987ef0ff609b416083fe93cf006400d81010df21b2438e834b04da280c3f789e703720afa4f3c01d003207c42ba857f0b12161440787ff10261814297881b0b661c061ee854c82b305643fd8a0906da207c36eca1f10151aee2dc8a6888a70db450443ff93de0cfc51e41598036006416981010de61bdc37c86fb0d9e1b1c36486cb0f9e1e1c38e87b902b2278c40f8215145608ce2ba87e50fbe007400c857f0b12161440787ff1026170c297856d0ad606e40ed83ff03da01f4123837f0bf219ac23584f710161a542954215948e184a0acc66f0c261814328881b103e1a6c4098a030b0a1fba000c0e7018e1fcc05d8a7f01ce031c3f980030236056405d8453103e0004517411d93ce0fac025c2150f2d000611987e50fbe19bc35086990d3e1fec40d881310160b3c3f789ad142207441bf837700fa1fdc227831d00021b3c3c889e713a9000602587e300021f743a187850732093403486dd0d761c0408e84f91385114e05d800301ce031c3f9811b08a628ba50ac3eb0ab1279e2ba81b903aa16bc40787ff07d61572229c233058219bc22987fb0d56202c40984ff0ca61f3c36787850a5611e43ff85d98b4a1872229c233059e1fbc4d68a1503aa203c0dc826d071619bc16087cf0faa1b3c36387430f0a1e4c229839913ce206c352880b102613fc29585d90ab5279e317864d0d5e26e62d689d492af0fac24c4453862e27ba119c01b0032040437986f70df21b3c36386c90f9e1d1c38e87630466114a376c36514611b060ea856c88a7007c00e8019135a0b740dc86190aea0d7c0f88a210ffd08ce33782330ff61a84405881f04af13fc32942338cde04441cb8651103e1a6440d8a4d063a0ddc3fb411b8962202a073c00302b202ec02580010fba039c14c80cd0dda1aec380811b04662904229895706962a0c1a588030176095c50487fb13ce1b0440f495792ae006c00c81010de61bdc36786c70f9e1d1c52587fb14120db44dc881e9497278c40f8a4b10361a2418e8396950f145c542c5cd0cc9114e52082330096056400087dd01ce0a6406686ed0d761c0408e811b000602ec33784530696095c541c2c104da0ae212bc34b1006000c05d801b0032040437d86cb04da28243dc82b9057e1fec30982d903721b042ba87ef103e15fc2c48257101e1ffc40985c30a5e2a06200856a88a7114c4abc2d51455114e00d801902021bcc37b86fb0d9e1b1c36587cf0e8e1ee44ab87fb08a619bc32984fb1015255e337839707360c744ab881a94832904119c0e70176205c1198a7f86962842528c64f12d31c543c24233902e012c0ac80010fba039c14c80cd0dda1aec380811d0236200c00180bb12d208cc1608a510c3529f611f807c94c714b452dc6c70f0d2946119866f14a21a9c350880b1036207c27d84e10a4e28ec3c24a518cde1fec16787ef1422294452d881e8467006c00c81010dee1b1c3a38787135a284411f8a2f0cde08cc1b686a7103e202c40d84fb1387138429342338cde0c043fd8397063a206c34c823292d3205c025815900021f740738299019a1bb435d8701023a130408d8803017625a4171861b05c61a8452f87ff09520fe42538463138614741b582b892d3205c4018969145d29562c9861694530f842ac496992ea25a440f497594b628424b4c64d060226b4508823f04670e1c0ba84a681cf200c001815902221fcc4ba87fb01ce08cc4c5881712d2114e229881e93cf279c405496986960d643fb860512d2206a229c60508a5279e3f287df0d0e1a4440d88130c4219a433385190a2e279a4ffc01513d302c4050498b94361fea1afc01d003215d42d78a2884670d2c0888233102e181440d869d12d2207c1ac87f6846719bc088804b0fc600043ee86a70d421aac405881b103e204c1af83590fee046c38086bb0dba01a428184710e161f3c36787850a52137427088070c561362073c00301ce02ec00d8019131627fc0dc829b14c6040437986f90df61b3c36486cb0f9e1d8c3dc8a7d103e295440b823310161a1c229c81b067e27a2119c7e50fbe005c30982330aea114c01f4a5594ca1ffc30b880b003e00642ba8a55083e11e44094a7d9436205c4dcca7d101508ce3098575137208cc3f74a7d8cf6194253dc3e10835298e50d89b2940312a4405840114c527fe4c58003140227fc16082cd0c36205a500c98b01e628044d94a698b76017a500c01d0032186c30b82f90aea28043f74a5792de1c5a4c5c0030176006c00c866f13160a6c52b81010de61b3c3e7865114f5295e52f87ff136627662548401101e070c3f78a5713b1262e00180bb131629a453dc81f0d3a))) (q (q (ReplayFast.packedGroup 6 0xf84202888503861572518c27104e60052515c72b0fa21bca513c62309a52886312830c8d731efc35c4a1f83060e724b9c97300d1286620c8416940f176c026c04d0f39280e179820c94031e5406386c90e620a924fdc1b90ab526be047808d0d3626ba368c6d100a11ade16a88648d6b1adc35a49f9841e084c2648115023210d4218897093eb1a044f9c3530ca91da63de876893e3191c32284f30d75278604e80de841707541054343868627824ddc445088215323bbc4070eed048609084d486830d042de85bf1375279e444867f11292766297855093ab0d042dd85b9137725dc02f89b78686191a1a0c6430c8a0d044bb49b38c42188c4a484fb125125de277897693631a2c33f89470c42252223fc5c908fe17e24c8c36d0c4219a24c5c33f0521202e0a5844b14d1200e13283b487a70f4c2a847ef839a0aea3b1c7a50ec51dde2e2856a8097012c2ac473f83720aea39bc2c10c391c7638a87c08003000440b46fb8d9e1e442ae46e189fe1b761ab865288ab13fc12b83ff88da12621eac7b50eed0e3e17a861a86c726440f8400180021fac11980010fd60bd405d87e50fbe005c05b810b000a169c021423385ea1872002c2f50bb1000e3e887728003001440b8001018e1fcc1ff800281db01a41b186e10f361cfa00cc1b50b46153a001c001018e1fcc0028817000602ec00c87fb01da114c40f40ed8ff628241a586dc8033000406387f3000a205c00180bb003600643028a0310361fbc076881f10161a540c181010dee1be437d86c70d921b2c3c3871d0f72184c2c282330d36204a076c80b0cfa006c00c818309fe040437986cf01d908562bb8a14809f02c409780a08003200c002881701761f943ef8017009e1fcc13680010ff6282416b836906d60aec03e86051406206c19f8291051e02e405881b7035e005402f81df0a6a100c1ea4001809e1fcc1368803000a205c00180010176007400d801905a6280c3f789fb042a1ebc3db87b90d9e1b2436587370f9e1c7437d81f503e204041c6838f037227cc1838a35057d047622a864e809f001440b80030fca005c027811d0ff6181440d833f131616fc2de805f135713cc4d4c0b90919262e3f280170c96191427884f30bfa17fc02f81b70aa625d62448294900f0bac51b47f785d627d208ec2cd00360064302881b023a207c310880b0d2a060c08086f70d8e1d1c4dd834b069a1fdc13787dd866a0c3208ec9ab0cfa0b3408e404f800a205c4018003017619bc02787fb0fba206c34e86a9103e204c16687e30c2615dc2c189f88fc71ebc36787cf1352193a3eec00514f11b8e1378329051d07de17582650765013e0028a79103626ac3378005102e0b34001801b0032040437b86fb0d8e1b2c3a387b9023a207c02781f70d8b0a741cd411d8032006c08086f30d9e1f3c524411b80d21b1437140058176001406387f302360b04001811d0c351c8623c852a823b0b0430e85750cde1f7c00f8019142226b4136834b047e04743f782cf0ff61a8435583a11016207c409828f04ae06643e781df0d9e16643af87dc823b15d400f80191486166c3ff811d101d10663c887d10ebd046e00180bb000a031c08d8a2f0fe5046e40587f30236060c3fd86a105c6207c27f861d0aea1a8440f82e30cde007400c8a09135a09b41a583a10372194c14787cf03f21b3c3f7871703e1046e00c801b02021bcc36787cf0cde046c3fd86a10831046e00c801b02021be4364871d0dee1b1c3a3866f02361fca20cc81f06bf13fc327411b803a006450889ad04da0b741a581b90c3a0e5c2ba831703e20a3c0fc87ee81d704bc26d40059006000c05d800501d6046c160861a823719bc08d87fb0d56202c409811b0ff60b0400f8019094e12a427b861d07c215d41af87ff08f2106c2958a5b0ec10d7e2cc85af0fde0b2450c87f282371f943ef82c5059e1fcc3f78a11135a074425484a708c605d403e4005800a262c0028803000602ec00d801906be1b2437c811a86bf185c2ba84a907c2007c00c871d0ec6106c3ff8a2f06be29943f94159878a102a002c803000602ec00287fb0d56204c350881f101619bc00f8019094e12a427b83e102b21ffc23c84190ebe1b3c3e7870a82b3129c254846307c213dc2008159101d00163378803000602ec00d8019000a207c34c880b1036060c08086f70d8e1e1c25384f70a1e149c2708806800b00141a580bb06ae28443f940ed8f9e193a002c66f1006000c05d87210ff61a84355880b103e204c00287ff08f2007c00c84a7095213dc1f0841914761d7a002c4a7095213dc23186530f9e1f5436786c70e2e1cbc07680050fe51c863378003003e006c00c8721103e1a7c40588130306040437b86f90d8e1b243a38763073609543f789d5148615d43eec7ff08f2107a3acc2dd0c391c863378803000602ec00d8019094e13dc32987cf0d9e1bcc08dc9ab0201000e08d80028e3704bc18a46bf8b6a017a1f8c33f0c8d0d561aa87ba8007000c4d9435583e203ce36687208007200c07980bb00061fec50d866f0d421aac52f880b103e204c3ff89b109520ff4253880f07c213dc0acc64f0f9e1f5436786c70e2e1e4c07687f313b2157c1af857b0c3a0be43f740ed85c626dc30e81b906bd00164ec82a08007000c3f98005145d039e3da871a800b000c3f9880301e6) (ReplayFast.packedGroup 6 0x29fc2ad887903861f744344af78a5e06d42c8855095eb0d4c3284af387d62bc61ff864e95df031c1628a9506ae2bb655182a28dbf1b7c0344a7f8b8629fa575c58b0a99279631087b30f6a1e1c39188890d3627943324ae9912a13e444489e708f229442924ae787d62b9624c877915c71e943ca855893cb023c04685c3110a0fac24c87790f4a1e544f2855895c3023c04689e58aea279256fc2a310d12b762c4861295ab13ec3274ac58ef61e343ec864e954319ec046808b0d5222242c187230f0e1e2c3da878d0f661f64309865305820d2c1d94a63935e19bc34d869d0c26222443887b308f2060c5314a9183061a542938a5b94b6184a4e2cac5157221a44c88870935f15d42be8583110a26bc44449918d3a26424c9c3bb10e126363c6878a8e3b01ac41280b70e391b1e02b805309ea1b1c3148135131a180c18484da931b18a409a80eb104a1fa44c646cf84de180a363c6c70c522b02363c26f0c7e18a409a805700a613d4363869f0cda180c075806f00da264c2e846c78c7e2ad4448413589ba13dc09a88790d8e2714550888d15aa21c4367886915b6218456f8661110228442588add01762a443c24adf8d9e21a45508a2f11191b3e56a8aa1111a271409a887909ee137444086cf09622b6c43046cf90e22b743c286cf0ee62b6c54a886095b7022c0448ada95bb022c04485270306218456dc2f515852b660c18a9515af2b4c2934ad58d8e2a8450e888c95931a84046808b06da0b8c1dd4aa195922b1a54dc2c705a62a844348861019e02dc54d4ad380061e124e2cac911222ad456489c511212b2609a806f00d613a428d49c58cde185c3378a1b10e21a342cf88888d8f04d4037806b0a3d04d609a8895138a2244363866f0ce219dc4468a1b10e12896512864e8e3b025c06f46c78e3a21a409a889509ee13744408ac9111a2b4c30e82c10d8d2b4e44a85750b3e1694444887515a311e4567c64f159b176c565c7cf0e5f1f443ce46c785de0bcc17a887110ca21841ab86dd03061f3c3ea86cf0d8e1e14397852705420a8c25d81c3017621d44d18884959304d44e28ac78c0a2242562c08b01120b041668861158702dc087471d826a2714448871d156b1814446471d826a22544e2889109ee1374037806b05ba187430d866f0a3a132c1368603152e0c5c327871d0c612a5e29e828e946f022c0448a0581aa0ba408649c580de01ac274851c8e471a4423c84b90a491b2e05d89c4826b28dc444805300ae143c27a888109ba04d444686990c36185c2ba82f3071e0b7450d886510c221a443881830d2e095431c8885156a21d423c84bb0a5a1906365878a8c7309540e18a050d9e1e742ee4135946e222402980570a1e13d43108881011a022c41287e90c121a443ee8869026a1a7419f83bd05d60bb454b87230c8a2b0c13f828110c209cc13884bd002a184c1eb8638826b143c029805709ea1f7451b862100de01b403588250fd204d431d864115861804137827304e20e0400a866707ae174420283ca958720943f48603131214c42a0801513ff02c414a41358a1e014c02b84f50fba1884046808900da20943f481351586180c4c4852f0a62078c00a80b101a2123c29d8543040e0bfc149413580a6015c28784f50c42143c0358053158627fc09a8335158219843224ac3904a1fa4300827304e200541eb89530aa527fe41287e90c06262429889fe958309bc18647dd8c4201ac41280530fd209b430189890a62005405880db014204d41bb87dc9573022c04482c1058e0b4c4348a4d10c128de02980570a1e13d4310888109ba023c046869b15822b0c53485fb0bee0c5c2ba85c315722214438859f111a16842d1833510ea219443684b905a2184c3d787b30d9e1b1c3c887470f0e156c2ac8a3703860f840c1886912b62182561c05300ae143c2d984f49583014c02b850f09ea1a6c4408ab910e21a544468abf8b3e185a55ec55d0d931e54364873105412ae602b850f00a613d434d808f011a2ae455dc5b30bed2ae6287805300ae13d434d808d0116198c19f83b8956f023c04685f90c7617d255ac08f011210042cc842c9567060c2934ab190ca2abe0e1855a955b11e42924aab8faa2aa63da872e954f1f54552c7b50f251c8e046808b05820b1c3918870949b035408646cb949a1b2c3d34aa38ef61e343994993904a1fa429a89929543022c04482c105a604344304a978aea023c046808b067e0ef41dc82eb0cc621942fc8a9694b7296c3d94a9f84aa07ca54ec2e310e12a6e045808900d6209407080e505b6043a54cc0030f5d2a5e2c28888952b031c24d4a93818e2a46367877309352a3e12a85dc8417023404482e704152a3634186e0951713a42694a8985c621a2541c2f30c3129fe50a888494f317f40ec857294e71894311886d10fa29b61a98a0a94d3188434d864494cb188434d86428e9b1f6c1cb86cd8d9a1d32530c2dd04da0a3a52fc4790bb5293634b8a4b88f21792523c34b06b20ee4197886c948b13dc2694a41818e28fe1a682a2947b022c044806b104a02dc149810704e609b40724a3589ba0f34248463989ba2184160888d10ca1ebc3d986cf0d8e1e443a38787146a0a5418b833f066a18e431f887110da060c34a8a37872e149c1a5835309ee19a444a4a35904a1fa4300827104e609b400a88690796)) (q (ReplayFast.packedGroup 6 0x176a222c44509052c061618ae3869a0a82541c5ad15052af60e18abc94fb00d453e4ac98b960de4333402593e2008e0118025091d2a260b684da9463167c2aa4a1f90aa01f2507c14309b11b6e3de86da8f9f008c01284908f8719b433283670d651e2e1bb82be841703d4274889111021e2c444820b0cde1a3c438859f141d082e3c588890b3e082c4fe889484171e2c444871d0416220444284950f8621d41f584ad0f9d27962ea85f48f9f13fc1ff835e8f8716ac544479584aa17923c5c71d04162244440888509ba1a2c23e8adb10ea2184256847907d615e42ac87910f2a1f443d287850ebe1de420e849d01d214b2385c7e9104a28c2105c58d0e3a137430b866f04161a7c3558881112a21c427f870b0f9e1f443c28adb10c212c4559470b91021a7c44a84ff0e151b1e13a860284172a84448888901ea04d426e866f110218741608ab70c4e1b1c350886d10e20c7431887c30f8a1d144f2878b10d2082c174886510c2095450f4ab785de1aba38ec0f509d21c7237bc7b50ded270657187d68e3b21e455b888d01ea04d403588251122129c38e866f110219d4347889510e2189c564861b05f62c0406f478b86960d3433486a110e11c7607a8881156e223409a8879094e1e2c035882515b61c7443080df13c2123c4e088950c4e2c024e0c86913820d64583886c9383129c05d889113822c24585c6ab14352c26434887103060b14583886d063a0e5c53382a2960f18ac07549c1911219443e787d10e86270416082ef05e621c4432818304aa0e6a4e0c61d0a920a4a3c5c879156e223407a8135094e129406d878b160e225431389c107922aea583c64d145e0b743578a378b3e18723c5c2e30c361aac4448ac9112a187451b858d08fa1e2a3b0c7b50ec12c1655482a28e6b1d3c39a4b0387c202ec25549c18fd2209400a89c113112c0604d84da95ff06d4101405380d6014c56fc09f026127063f4882513812b3e2978abb84da180a55bcaa1158d2ab63f488251462180a550c4e901e92a664c087789513023c044882500de10b421783d1081d298e4b5864e948f26bc3a44a29811a022c1a58a2915120eea514c08d0116291a4f2c2c1072e0e540c1825510c20bf443249c5895a2ab24a9caa70c9d03d6029805701ea13d23d9c35705461cd43a787db0ca11e2e43a83e100da01ac412806f110a102c2bc80110026156406f879305ba09b43da861d0faa169c32881df06960ada3b9c58d0ad91cae25f86128c6b21d423ec5a508f9066e29e860281eb21f409a80f512a622343c5866f0c7e18d40cd8889156e162c2d085a30d361aa42ba8881110a21d4432889510e212e427d82d10c261ecc3d787b50fa21f543b986531542255c43c419b8e5621d40cd889512a6223443e84dd110211f42ba858f138a22120cdc78b0c7618d43378953111a21f409a808f01121fa4412869d110221c41ee847d084e15d42d483e110ca0b440cd887909f212bc24c8a990c25066e1ee83f9094e123c04b80150a6626240cd85528e57254c44685830f1618d433780f510fa04d426e8a290d3a220443884b913ca2ae433684a70c26298c1a580bb0f5e21843e880d50e562b7a514c9530bae1e2c31f887d09ba28a44404aa1869601ac029835706a621a44368275061e04cc04d84a69453225444684b909f62a84358478b92a6223407a887d026a1374440899311121a443c5847d10ea160c23c8a9d112a13ec567447d811e022423e4993811e023455d478b8aea28a4442858f0b2221d4432808b110212e4348808d153a225427d87230f0e1e2c3da878d0f661f64309865305820b441a589929453220454e8895138b1a44047808909f6193c3ea87cf0f6a1f443c987850e4621d41ee8a29084d254e07a887d026a2be444489530aea16942d3887510ca220423c8aff0c36271454ec6210cc9271644485a510ea11e42d388650b1a22142ba889513ce13ec32787d50fae1ed43d287930f4627142f1886904aa2a7257fc66f0d321a9c44a887109f6193c12a87d715d3178c4d7c7a50f45254e57c888910fa04d43f4882509ba185c33786990c6a18ec44a888109f62ba44d7852f0a9e254c30149af87ba2094037888502b2129432789af10f12ba630b88810d322be40478089104a01bc2a6842f0a5e14c443a840b094a21e42568ae8956315e450a49c58aea169c55849af8faa0f341ee87b510ea1d842bc84ad0fbb0fac23c841681eb1f7407a888d00da01bc2e985d10d320e4a07ac7dd111221f409a808f011201b403784dd0ba6174444080f5135e21d42c7842e935f1a444d784b908f2176c3d087a30f6a1e943d987890c261c8c4e284f910f103d6348808b011213741e683dd091221d44d784b908f2176c3d087a30f6a1e943b087b30f12107c309852d01ea0b040878860953701b4037852f0ba127964d7888110f213e44f28a9b0c252bf6569849895f709cc3014af98b66023c04686a50b3e17ea3eec5b310fa023c046808b011213743ee852f0b16170c2a685fb112a19bc35286a9111a21c444084fb07ba122432788750faa1f3c25c87b50fa21ecc3c285270306218408782c10c26162417888648fbb01b403788850baa1f744404a7f87c212923eec5b3011e023434d85fb0b3e22342d088750972168c432857514d20cfc438869505a2184c3db87a50f2a) (ReplayFast.packedGroup 6 0x56c0ab80fe9717002c3b54b8980161e6a3e5c7cb131a149a4dfc59f137d2e1e1ee8554970b294c4394b838afa22fa5c0c5810abd2dfe31186470c8a16fc4bb4b7d87c2105a5bdc903069a23725bcc0d513452dde0ec840716dd2dd6040808503e92dce1e6855296e3169430b49b78c4613bc4db4b6f801a002401a4b6d8076107a41ac52f0b16153a3e7c62309d2191c3218a8b0f9e053426c809910691f3e11484e90f9e188c2488449141e017a5b5c479097614925b4c4f70176129a1dfc3bf07e52d9e4b5882c96cb220c425897296c712ec01d818301fd2d8606a84a689bf07040de896088e7137c2398524937726ec2414b5f84aa0e525aec0d505712d6e3ab875096b316342cf8b4f08f224e25abc78313f12d5624c8ad313892d4e36687da96a3070c47d4b4f8b1a1694485461f85f6187a5a6c35905452d2e2328408969314bc2a64b478496178a5a2c35d06b625ca5a1c601057125c6174861a823304644b84b4188f2107259fc3430c8921f643e800d0012002c3a04b3d84aa1fb259dc2fb0c351c1e38389f88e1b0f2c22484470c85029e05386c30e190f3e0178457079e001c3ae476d8d7a1db259ccb391676248c2838916967713ec27f8914967324dc49084f9125926ce4d98932966724cc27089289653117c231842c962f0d3418e839494e711dc238897293ab02e419e82909397031c24f485d90ba22c416a889890bb0b34165889690b30b5401d81f490ab1afc02f83df0aa5214612081a083af075c2b9484d88c60f2a424c07100ea146a422c037006612a2420c8a9114e2b8444f483982e6038a418c839106120f61a98359119520e6329882d162d20d60b781309063237c36e88c8905b0d64329482988f200ec20e482580ee147a411c2710c0520860b980e0900b201440ec81d097212fc452481d921212f444f4805926622ac25d890e8ffb20143fe48198a6a15aa021c0890085205640888b1058a225a408c2cf05862262406c8a3018e2342402c805122e12dc4524809891e053c2454805895e12f445048018f5612bc3df47fd9266247425888aa8ff300dc01a85728feb166430e47f1869a0b0c1ca47ed869a0b0c0e182a114ce0e52294c5290fd31e8c2f247e78d522cca3f0c68314e51f7e2bb89ca8fa3188c4ea47c58cea0d7a00ac81500291efe40287de8f7b1ff43e847b58fea1f123d6c81d0f7d1eae40687bc8f3720643da478d90421eb23c0c8010f551dfe3f6879a8ef720443c6476b8fe21e023a7c7f90efd1d06404877a84b7189412d407d8fd21daa018c7e70e9d00860108030804f1f840134017802e1d02021c021008500fe010803e80830084020400d801a01f2005c00b00f90026004807c802b214400a47df908200523e8c83900291f1641880148f7f216400a47bd909200523dac85500291eb642e80148f5720f400a479b905200523c6c84d00291e0641680148eff20d400a477b908a00523b5c82500291d3e411801480e701cc00a407180e2005201bc037002900d601a8014806300c400a4027804e00523a0c7df002901d603a8014806700cc00a40518e820142003c741000d1b0e3cd86c28d7b1eb435e46ef8f5a1bba374c7ad0dd11cee3df876a8e231ef438846eb8f7a1baa04ac7b501291ce63e287808e131f1439c46d98fa21b62383c7d10efd05863a781608e0b1d3c39d46fd8e9e1bf2372c78d0ef5181e3d5860682c31c240b046d98e0a058236bc70702c10256372809480a31b6402846d58daa0142361c6d700a1001e36180068d7b1af40034b0f8aee222440a85750afe23040da857d121a0f742a8853110a214cc00a80b10922180414a81510aaa08a4225805e961319d459446db81161b6a576c037161d275635489d495c31a2c5844a338cfa29221fac27715d9096e1378a3284b31a6c57041a5810a096a0c2c08504b1029e04181848037006c053401d803a0692066c02b0199072601681c8839700b40e543f3805e0fd21e7c02f07e5007e00f83ce88f7021c23d49878c42261a4ccc53713312c861758b20888b023c2224159806e05624d8c6911361278601989e0881f00dc2074409806e1022206c0370819102e01b840a808700c4021497d8c5225f2243c08f090d120e0478482890b023c2424269811a09a2133c08d04cd09ae046826a8323022c0c8403f806200fa020c03100810636045818c932f00dc4cb40df8066037a070c03301c1038e01980e283bb00d40ee40e5806603920c7c08b031d078601a81e083c700d40f141df806a077a59bc5a70c392cd625b8a949667189419786db077911862f984610bf52cc601e810e85f30be4591480b87b61552187c16f061d1b6e322880b0c8d01a636d8068965f107420f83bf079d1e963398b2e8f471e8c3d28788965f11e4566cacd06bd2cb63d287a30bb51ae635c8006965708c411782a08ea71efc3a94b2986be2c9e56585dc838b07142ad4b258a1e19b2591c5a70c311e462ed872f8e5e1e424a9c9530ab52c860da86e2963f061c3cf4b1d87b6153235fc5b70d7d1d5e3de87569637075415b4b1992ca194458bc35311952bb60ec82be870b031c5768b1287070e1403b8382962b2b344b24b13818e12d424e49c193821942588c55f0f271e4c3da87d50ca12c3e204845d08ca17d2586c4f309e2017a1d6c3ad07420ada584c4790af2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f44f887bd0b761a5c2d787be8b77008c42245af80460a0c279807100fa13c44f8818f0f7a1eac03a83b1090a13a43a084dd002a17fc0198037004213e44db8781144210b42d7876b04aa04243bf818309620b3c293878f0d9a0e745da83170b76191434c878c93e3008c2ff86a7167d26de011828309d21d043d584f909ba0ec400a8601006a00dc2568479138a1e1c3c483d5135e255c3bd856f0aea176a141c5ff0c920a0c24647e78046180401a80370aea15dc4db47d1828604c22ddc35717d10ec603e80230bfe18042d983b1161a13cc1a281b7133627c42f6822a8763008c2ff864917aa0a0c1ef84908537184c30287ad026e09b43de82c70f69096e0118c1c826f008c01a80330b760ec401185bb04b61a743c686a70f361eac3378137002a0cfc0388033006e01cc03a87b50fa21d3c1ac87e7184619242e989650faa0f5455284e90e82147427d829b0c0212ac14887bf166a02dc3bf429b8f6a1e343cd80230f5600d40198037095615cc3df88010ef6301c3ef8577053528862448426936f15bc3bd47e780461e343d5801500e200d4019803700e601d42fe86230e8214742e984fb095615cc32787bf10021dec2bb87df0faa0f545528c0705370a6c2ad47d1804616ec19f807d04de189414887d10c920c4c0a0875a8fa3008c312826f00e2053c2748133062516ee12d87ab0d3a1e34353879b0cde04dc00a833f05820bac17682d7074e1dac3bf87b50b0a12f430987af0e2a25943a7826f1441096e0118137002a0cfc039807504b616ec16082ef05d60bb416b879b04d21dfc3da82230c8a17f431086250f1a174c3a783590ff21dec3d584bd0fbd16ee011825b026e0cfc039807d0b761f442ff86450446112c134805f029e06d414b47d1804601f4147821f161916ee011825b026e0cfc039864717c217fc4f7826884b7008c01a80330fa2096c1d8c26d0575096e011833f00fa16ec12d807100e60ec23e8c023067e01f42dd825b00e201cc16b83b187621d6c32245bb8046096c19f807100e601f402c83a5077a0b5c1d88b0d07e10ec631083b0874b0cfc1d2814b028e191c2ff829084b704dc00a833f076a0ee416082ef05d60bb416b879b0ed61dfc3da85850b76052c4db813f1832191c3a087ab04b6188425e874f0f1a184c27d8b668b77008c038818c826f008c19f807100e61aa43f3813705da0b5c61280590b761f440c683b8984b1aa419f8c250b66192a612c02300fa2c323e8ca690c8a0ec63128388826f008c3f3807d0fa21aa419f80710746098c1d881370c4a096c1f88c21828a04ca09bc02300e201f409b8c250d763084613c0b902a53096011807d18491f9e011807d0d520cfc0388035006601cc3f382630b663096586864a8fcf008c354833f0fce0ed41de8c250db61aec2ff81470521309653486450bfe0aec1c44aff85d62bfa611cc23184226a2611c02300fa1d6a610c023131f01f44c74c1f88f22c5260ec8451001306e27f8524983319bc33c86850d261e343d687bd0c420fc260bc1c10ab5305606380fa9827141c3274c1189f21262607c40b09551426062850882c3045c1a881608a13142424d4c0d81ba0afa5becb7d09491cfe05d873e9817141c24d4c098a0e194a603c4f90935301633685e70cd1300e11f81de883310642ac4c0187d62f625ffc1870e892ff6351836d0ccd274e4e9874297f709545254bf986f20c325fbc21b07292fd62cb856c960b02ec582450b94b20e5a1f3c50b07ce1262515c0fd14560a921b0c36101860a8a401c6a910052fce149839f05291cf61e084368d871cd415240cb8196126a193c6c30e7a0c9a5f8c33f05292fbe5f5879a95e3142c5784bed83a20da415e4beb8c0a1eb25f4c7b506a609d43a740d381a6063a3f8c2550fe12f9e087810b02ca063a596c525165a1e225f2c76112fd2ec65d8839697c705a40c74be1868a191c32585ff044e0a3a5efc69713892f7617a8bdb816e0a425ecc49d17af2a642ae4419883210721c6c1c3018e0fac2c0803b16261de43be86ff0dfa1cd40f980ff071a0a9a1f7c3ed07de25825eac345068e017a4cfc6450c860d141a3899e97a7049c26c4bd1878a103a5e7c31d16792f360da854e864b09542c285e282ff0c940bf839c9797220400580090f55257e16e82b682bf00bc369815e88b705ac06f415f88b6057c4af49bf8d5626fa50bc48d091e054450b499d93aa26725e4c5470a9211325e3c00b001a00ca5e2c4a908c60562575c3df15d52f0e0438081083e21ca4c9c06f00da17544c94bc184c617da578c3e715e12efe5528a14977b021c04285e286b70d6c328475b8b7a1d6a5ddc62306812a062978a809773164c30e4bb7859e2e521dfc4bb077d2ed61678183073506f60de855a97230d4c5c84b8f8b1e2e3a5d9c3dd091d2ec6366878e96e7068c5b94baf8a5e16c2118c23103e52eb6274848c975713a4529425184a217725d4c08714e52e9e295847302f625ca5cdcb9b09a51ae635c835c974b162c29785b30a9d2e862718ba0827b12b423c89c5027a14aa5d1c4750bb52e8608a84c8973f00ec20d4b9d82de02825cdc16f09b12e6618387090e890efe01d841d077e107a5a0c02f00522d0441d4b9791e61aa44864a818b1e2a021aec35d06b6257a5cac35317270c745c8c183072d2e3e2978700971b) (ReplayFast.packedGroup 6 0x80c0dc8a3d17b203bc4304a2381ea182420881b50b6103d651b8879110a0fac44084ad0aea168c55a886501ea21a41658c31112a288c30986870d2a2244438833f14d1288e0e18a230f6d03d62ba8a3710f2221444084ad07d6168c55a8c251862225461d80f514ca2b1a61dc08b0c4e2aea618c881095a19ec27f861318621eba612c86510f2022c03682c105a221c41368553035e077c44082b705760d2c1b680bb112a19ec27f849f08da095a5cac0b709212b6e13680d505b60aea55ac5b3140528de24a871d8e3a122a501c07f1121140e2818c24936b125438e897f112a2204036806b00de193c27d84f7144e21f24bfc621136925762c38a5e8fe30c743f8407f8c0a223403f85a7011a02242af47e5816e1b0e17882928c6b10244ae455f836a280a23ec2eb051d10fe2468097094d01fe55a886500fe10fc442847d10ea161c444857514260bd45ca443f8afe160431a888c80ff01fc55a419d833a077211bc0a314de04020bfc55f02bf1b0c3cc407f90ca01fc0af8a371111057e440847d10ea2b6c43084bb041611e40af876116da0f34245415f910211e4345897e80ff219456d886108fa21d4160817f0b3e222403f82ef10e101fe44084790d1612ec01d807f0fca057a0bfc2c1110211f443a886515b6218425d803b00fe1f945ca88890d1611e4177887102bf060c12a87950f421e9c3d480e70ec2263436681f303ea2db420e852d0a560e741cd817f046e087421f815e972b023c046806d00de27f45ca88710d560e4c2ea85f8972b225444086750582219423e887510c200ec105806d00d601bc0c182dd10d230ec37986f70e2a1d1c4ac86dd172a21f427b886d0c56014a61dc88108fa21d425d820b0202028c246461f8d56187a61cc6a1167530de19a864896630bc405b8b3087e3188434e83f08bcb1e842f24c338f421e525dfc2a514ae07c258dc0db0141257e136895e93cb1cd452749cb8c562b024acc68309f61b7235bc4ff096225ec55189ca881f0b9c59b4253977e1f52126c24d04a50f262c68618872b0b7c58d40538116135c301826f00a50c8e191839484b30d5c4bd41fd8b22256209ac17b0a4d041e1e4840a819f0f2420740ab857e07f415c408b820e2244298853300fa02c4045853b15421242045c0cf011602ac44685330a6201f4058852f110a041c448813504b2279444486130f6e26042ac83e1186e21d410a871d0919033e055888d0a66041c44880cf1866122a045c0ab111a14cc298807d016214bc30082c101160a4c43081b50d6d30de047808907ba10a24f2c08f011a01b403785b30bea17ec34d85d484b314bc4428107112202ac446808f011a01b40378577111209642d989e4820f02ac55a40cf8e3a12bc440408b811a022c044806d0582041c067886903c60b2c163886515fe21c261ac60105be0ae24c9c4b315cd0f1e4c087d70f8902ae4c988890416122c1e3848d0bfa01b4035806f0a5e14cc5298885081601f443a8579013202ac04b84d910c212a443e887916de13e444049938416122c4c9808f011a01b4037869f0a5e14ec29f89e4953704bc26c49938416185c29d848a826b19bc61a88910bfa04d4446820b0c8614e430b4135986a22443378135112a19e4444852f132504d63378c3711121a4c4388c35112217f454d8665026a0fc261bcc35112219bc2fe85b31542190a61acc3511121a2c4404c35956a2c2c438868f110130ce1eb807d016212345d680f49863000c4ab4c2f816e12325e8c42d17a210ba616c365185605041854c2b85ae0a42614c5ad05ce1862612c6790c9d308e55788c8983b0aec60182b898331a3458b4bc785260a3c0a68bc697d309bc1478be186620ccc0184bd584e214cc149828f0a9e15440a68449178f08a40184bbb84f609f43da4b7f85e60bd401f4b7784860e2403c85d296df12d45734b678a66154a59fc44b02a200c2596c3370c892c3631286470c860ce41a04a738c8e192c2ff84910a960a520e9c59703a615b2510c8690016002400687b4942f14c429987b493e309c413985ba936f267c480867d1295267e33886891205267648088ef15c6236a4cdc86100160034004877e931f25dc15082a30386031c45347ed84aa1a5c3f6497792f22462129c25312e5008e011899e90ab008c4ce484980462f52422c023178d1d6e011875a8ff3008c50b47e780462dfa3a0c02316ed1b6e0118b6e8d7f008c42a4073804601ca038c02300e100ce011803280eb008c03a4035804600d201bc023006d1aee01187f88b5f008c36d43b180462c321adc0230d7d0d0e0118bba8683008c35d429b80460d02141c0230685085e011897680bf008c4cd40318046017a00bc0230062005c2ff8601006a00dc03e85b30eb600542dd8a530f7e1e04246848b042e02d42a284d30efe15bc3a087ab09621dec27c857915cd096e1f58a190ab1085e011801700fa1d6c01885ff108a12340a084d9109100c6011898f002d009e23c8b2c802f008c0198037002e12a43df4017804616bc3cd83b1002a1f9c14187ab0d22096c14d87b9131a1ebc001871500ea13c424284e90e8201f4586821709ba00cc01b8021004e00c400b849509f2212460387230a4e14943c0817702aa2884084877f0306060454a87bd14e61ed413a89910e9e0d6c3c645af85061eac27883b1002a)) (q (ReplayFast.packedGroup 6 0x536246848b029a11240184c3f85b209b45e34c3b98762274163889898770b4c16688ca984300946108c3a987b16ac4fe4c3b8c8a190c2788848984b1a5c6124c31830e18c2612c255176930862dc8848969715b45a5856e97ef0b5c4ea432d8b9e199a195c32d065600c259fc6470c860ce43ad4973886225ca586cb0d004a0cdc1d84b0d8d362c3210ec21d17ed06ee16181bb149d014e0298b3e96ff014c5bf4bc780a62f1a5f4c05317d12c360298b0c97ab014c5ea402380a6008a424c05310911d6e029875a8ff3014c3fc47e780a61f9a3e7c0530f9d1d0602987408d7f014c35f400b80a6002a004c05300110036029800c8763014c1d8435b80a60d6a1a1c0530685009602980248683014c1a0429b80a60a6a141c0530505085e029821680bf014c02f403f80a600fa020c0530081265e02989968063014c0184bed86260c340b68c20949b0b945264be180a613ac2738030976f13e44ab4b93816e052c2464b9185a612dc309485585b602dc42a4b8b8c42188c4964b898a6214cc3cd4b81844e0a525b2c053001a2e2250fc0530a26145450f4b118cce21a415f4af980a60ec42e04aeb80a606d45e6855108922f1a566c9a113ad2b2646981c3125d2b1e1ab82a29573014c5f0485580a62f6c1498855156b0894556c15106912a861148227052d2a66029800d1715271e26d89c709a62a460a2887894fb29f43428687126129f6499868b128128f62538a37812e037a187c175061d2066300856f103228a612081dc944712b44ab4a1980a6002c004800d0e9d26de4db89469407237c33e88ec93df014c1ee8a530a9a1544404844b044e00c24f3c7970dca12b427f895693af070c5c041e787d612d45588a99093d07260f3822f0391214606d82be835306a442849b5802203824c9c5cf0cd921e60b58878912b162c2b643fd87fa1292448c96904ad22362e4866491130364038488583b615b2440c463011521e604d813090eb0b141a687e0908b014c004884483a3074415b4191831e06440a3803d021521c612185d090db014c005800d00121eb2434c24100ff014c03f438d896a0e3212cc2c504b11bc625e86f090cb19fc1af486180a60504018438d85860e321f7c02f07dd137e01684de811312cc04448598afa264a407c683176d1fc63418b908fc31a3c5c9470b901e2d92378c2d315211b6e34687f08cab16d457543258d260c921e7c3c3079d18ce2c4885883a7171c0e941d78a6e075a22dc629159110fe16f8bec8723026c22d42f980a6002c004800d0ef5082e029800b001200343de408d80a60024006800b0d75022e0298a7c80ff002c36d407d83860d5c588406f85d21762036c2d706da0ada035ca630c25014e03f889100a621d41ee8aa10915015e310860280ab1edc12a89af0bb9014e5018053156a015444a8aa114c901560358881011a21c40298af9111a1a5455a805700aa1ebc38a8aa10c920cd457a886c80af014c57c888d156a022c02b406b91020234438805315f2223434a8ab5011601b4035806f0c42188c312889510fa21b427d89f30faa297402a80578aea16245e6886480ab220404688710d2a12e40298ab50116184c168801910c9014e046887100a61044440806b00de222402b889505f201f44468055110a05642bc807f1122188c3f0851d0faa2a9450a84a510f101f617c8057112a22044448479011a21c425c85831406220434b806d00d601bc31187e110fa1f543eb87d909f629744d7898d0c26178c1c8852a80ab0be402983d700ae01540468411011601b4035806f041616342a783930d5e188c2e9851d0de215b42048199087e01f210ac6370d5d03d613d86028113160c07a405780fe0854448405580aa015c2e08089042b188417c40f5842a0fac50c4089911203d44468583110211e40468871011221e455c886881eb015402b85c101ea18cc17cc05307ae022c55640f580a6151430b408d80a6015402b80f5011a2ad42a285c1011f1a9c30b408d81ea023c04682f90b3e1aac2fd42f980a61c2c44a80f504160f34440806d00d601bc44489e708f201fc44886a7145226d431182f9167621f4432886109f6161c25d865513ae2db24dac6a70c851c2e07a86a10c2e03d4029820b0a8a25fc50140f5940603d455083f081eb2234029805500ae03d42a58ab5111217042c1833f10d20f5c160870b051d03d64468895110219ec25c80530c0a224419f8aa107ae192c38586a91112160c4da87d514ba03d43098865058227ba503c4fb09c214924dac881136a0d7c43c4869910212e455a888908f21a442ed871d8e52184a029c0530e3903be01d82cf03e9014e029820b091502264448881112a279c56640539102022c029854d156a222423c888d0d22160c0448acd1129022602a80570116153455a85c1154215443108491050a180a029c8810aea28dc43c84ad01122234105859f0b1a222444283eb01de225402984990ef2260450a4053910201b4035806f09ee13e443e862700a503be1f5888108f219fc5034089946e15d404485910b162224432888110f212b4440869100fe224407787a114ba03d630982c105a20b54165887110c221a419f826d17b503be52f8880811328dc43c86090aea104444280f5111216c4511896d11021a4423c887907d612b404680890f5e1d7c309841d0582) (ReplayFast.packedGroup 6 0x13dc2ba85a3178231a40218be30702002c0048bcb16ca082c68986f10efd0aae1eb82aa995732ac67c414f829e054414a42ab8a920e9c2238575091213a46a78d51055616342d38d3519de0e0a69ac54919a634ea155c48907ba152422382ab16ef16c41568d4b0705133e03c8d34855b0b6468642ab8912152429d844705560e0c5bb8d2717e609c435d42ab8912152429d8acf04da343426782ab055a02846728d530f3535466a783a70912152429d84470aea162c2cf8d510706349c5f98d290bfe136a6a8c44719a613a466783dd09120d2c6a884a504a6354e274826d1a1a0aac1568abb19ca133c30280a10f593546205807908ba34f26a7c3a709d614ec3138a891a913536488891f127a2ac44a14d4b9882324a6a4c6031a872b7c26d4cef86962fcc6a1827119dd351e4c08aae8537189c34e829a94b30b4c52c4d4585b634326a1c27317e5350662082909a7f310414b4d3d870e1ab4634c24318d134ee69b83829a7334e449a8683120134e633b867511f134de3578a2e9a6b01ec1c44d3390f2136a3f6c8ef126a236c480893d12861fb44624d318c062bec13880729a5f09dc13c80749a5b24d4257891e9a571a9c59d4d29828a05b40984d2595720a521d3c3a70c5614ec26c83090c0533be3da87ad0f1a00543b5877b0ce633b254dc62b1535333666c8c9c874f0f7c1eb83a719de339c2a48ccd1a4a0e240398d27988227fe13989fe9a4b0f7c677854919a709b4669404b8076012a691c8db127a2abc4624c2391d2308c4594d218ba6023268fc3690a1a342a338c6711296251c33c89429a3b21e426a43a78c4e0f741ef84d919ce0264677836f0c4e152429d84d30a26198c046842318820a5c64983a705de16c24bbc8cf12ee22e268cc92f11a62abc45e4d0598820a52677cce71a320e1c66683d71a0932ae6558cef0d1a240a68dc0ad0141094e4a4890f123a24ec12986509a33339c29d8ccd0c4e0f5c26c8603013e01cc55d83809a2f21b43028a1e9a2b23d447988fb156223f2689c109055a043a688c07b0701343e63584a89a1b09b41494d0b8012327664e886c9a1314340068d07801216ea682c48d016201ca210c421078b0f142044d0381321232651cca311fa1a3c4984423884611042414d018c4e134a67fc009002933f633d893099f709b44c54cdb928a24dc34889488ce319c44a486731281026604c8cda99e7250c4808697126932b6656894b128619fc49a4ce380b601741a44ccd999a339c0058ce30a6615246794cf99296250c340890099c73334673808b0a92338a342c911127a247c4a188ad19ee236a338c6710d0933de06381e699eb1abc30d4ce3801e338c672c5fd19c933ce13d823f034133c61bc837b001533be3398caa99db1944675caa7155d33a62ff84d299cf05d40b684d499cb17fc0d04ce389b2336c2464ce184ee334c05c81ab0061336e0a08130999b01e4666807b19b60e2413b83870a920f7c6694cdf929a243c48e84ad1265333e6618949199e252a0ecc27703b133764a589531279336e3138cd98a26134a044c4790111335e302894299ab2b2445e4c4b86da312a669cc4119a30b5c14741d983b20682667c687126d33363158ccb84f626221d3c3a7074617da661ccc91986251a664c6710cf624d24dbc2ed17b5267e4cf89b690b3244442c891e998f2524662c6051295330e33a89329983070c4a94cb7922232dc4a14cbf85e60a3a65ec94b1977247c27f89349973251448d84ff126132de4a5891f126a24f44f38ab0996b246c49c8caf15c932ce4a28953127132c642088a4995f24e41f5890c995b32b44a28675126132b6339868b126d32ae4a2867711f932a648e84ff1265329e29b8602834f069c0d0432f8c92190c19786b0994b14dc07a4ca38d1a1a2c47c4ca1919a235c46a8ae111a5327e53e8943128e1a4449a4c9d8c0a2d9264dc16b0136039264cc4eb0919325e0878b3700851c062d08700992b09f418a4c93836a0bac14b4c918a5e12a42538463020d05760bd852702ba03fa10ec00b0439323e1b483ba991b311c14a4c8b8fce190c507875a933f267c47f8677129131160188c41188932262238c40990f13e42578498990b145c28c8a209907180c1388273006d3206300829298ff03642554c7d929e02dc24684470762212463dc1b1052d31e6335866d0c421aca63bc52f0b2215b208cc11502312d7e34982d116bd31ce28c8c7298eb188434d8c2098e7145c03f4c718a5e163c4f7472988f2184c3948324905322b44a18829126931be01a82be98db09dc03842e181aa0b8415e496789ba122a2cec59d07f6259a5fac5c317e931ae202803683fb14bc0fe46858d0a2512634c23b0bed319e0a3818c843b0024006878c83eb087412781f498cb036c2554c6386d6022c13682d706d2211415d4c618b8a171c42242238bf217c4111826698bf0d6c2fa4c5d8b861a8c3354c5b880a101c004803698b30034004800b0f7d310e13682d91885315e34a820a98ab024c0664c53867a0632592c6271649296625e858514b230920e8c26d05b2074253ac2d50076184c53a80fc84d30b5401d83550c25087e10f826898a311742044c4f8c422b3a626c1af0525312e3598664989306dc5e3855294b329643094c4784e609c43c64c4581660a42621c1d50575310619e833b0061))) (q (q (ReplayFast.packedGroup 6 0x22ac36687f084b7243c66f825b12391f762118121088e15241ee85b10912352c6638605055a24f44a18901126a24445f988db09720b1c3ef44238242111c2a48be10846327c53c868888470aa409083dd0846337c5f084470a9214ec1e687dd11da243c49d891d07d61f8c2d188c31476236451e88ff14f3310442e4a3d93ee356c3984a3b8c4e30143018a1f04ee09e403949f783862c023f1c93b121e0fac4998575128211e420b875f13422ac23eec2a907ba108c66f86270a7615d43ee85a30fc52176131822a8fc7181455d893d123e231446d89111aba29e23eec2a902420f742118489088e14ec1e685750fba16c2211c423164a119420547dd9a96337c31386051576240446d87dd058e1d8c4d347dd927a247c4a189350fba2442234c0711939048609086230c920f7c42441219a7a15d4090858b0b4611a46678cc708fa333c66385658c0a13466918aa7190511f647688c3127623645578aa712c911a669e84690a9204842c585a3199e0f7c2ba8cd3198e11f447688c3128e24ec49988ff15ea1f543ed8aa50d9a156c40781b915b622aa23ec5751a7a04842d085a308d215241ef8cd3198e333c617880508fa184c302890105a2231223ec3df0a92334c2d1858b0f6e1ebc3dd89810e2a1b3423e84d111d224f445f88fb101e229a268c53b0a9209b42ba85590ab6193c1f081b909ee12ac63281a1006511f64738af511f111a669e81210aea15242d0858b07be334c4cf8cc704a630bc3028901127a247c48888ad139a2e420e6c07f108a0af2090c1211a7a07341ee846909a20f7c2a4856508fa340c2ff84d88acb134433885490aea331c51d83df1a4e30bc402885d01be1f8c30944d18ce215242ba85650b22331c26889f7147723b4487894111b2307c49949f7985e30ec40286128acb19c42ba8389198a30bc17f8c3b100a184c3d78715106213dc6748a3d052513463db87af135e1c546418b190ca232ec650446987ba19c42ba8469147511f6620847c890f0c5c051829488d316445bb43898ce223b446189471292250447f88d915ea2d4c36d41d991da33b41c441cd8552152409081d9039a136404c82ac83b30aa429d85491a7a04841ee83df0b62121c23481d91aa2123204dc09b006511a61fa89f71a4234bc03a82bf0c0602c42b38565014213442344c0d83d21e9a4fbc3f503b601cc13c82be824334f42ba807906be04842d0858b0b46102c4fb8c0d199e337c66389e91ad52dee5bd88f0981b0f7c2a48cd30b160d7c1548b9b0bfe0ae416085a10aea267c66f8cc71ad2094e4768c0d04a535a630987af0e2a0aca677c605127930361a988fe824301e41af8d3d055215d433883dd173604842c8840b19de27dc5bbccc71ad6181465b435f82e635a2090cd3d07ba0f7c2a4853b0b6204846698a3b0a2213540b584ab0ace0d7a51dc3dd0ce215d466f8cc716ee27a63028a79126a247c64b87af09fe28ea090c2a91a7a0f742d8807917360f7c03b85d30aea27a4606851109aa0484095816b006201c42558567035532ee1ab88de981b30346548cc70c0a32ea654cca91291303666f8671198e20c43ea87db14ba1b3453c88ed1186251c4a088ff0db6236253cc6050c26231416588da93d317fc03c89e90812159c60649e98bfe29e409580d713d135ae4768ced04a535a60b584d486bf2e6c2ff84d50256068403842b386be2bd447782b311cd054e0a980309acf09b416c828e9acb24bc50a89089ac7246454a88a69ac3243445488d7195e2c4a4e6c3eb1399357e302886c9abb0fac3db8d5b9302275a4bbc8e3119e23d41a689769ab323344ab88d49aaf1a1c4364d558ab624ba6a9c8ed118624ec4a088ff179e23626a8c097006531b613c8c6c9a9f06c414741cd99de17fc16c82b703f2073401a80970559329e1388ca682df134c26c816f091906ae2ff85fd0356068253cc5fd14f21aea69ec62709a613642468515013134ee46f835711910d7e48188f506be23e269ac4d302de1362698c0990529349648f893d12ae244268fc4e9144e344e31184d9175a05be0b7809899f321e426c4cef8bfe02aa676c35911b1325e477835911b5320e477896511b52fce477835312012f0612f85f6874f002409842a9874e111c1548549091210825bbc90f1282247449987a5128d1f9e2878423132e1992344c573126a251c34a89008ae715cc47f868f126515ce343868911f1108e28784a4884309bc692439f82e221121c4c949118624ec67688d88707085c19b87e685671f1447142a987ae0aa2155c2ab056624c434088f8856719fc34188fc855724dc4a2869712050aa61558175074e132c2a4853b07ba122415483890b1a0acc28f84cf05ba3432159c1750a1a180c20584a9056627841c182fb16760eac64b438985520e9c15581750a92111c1c4851f00f6133c669838687130aa41cf83a709d212241ee82ab0a92111c286842316ee05d469e8d1f1a4e2fcc138807307110e7e15483a7055605d4265839f0a3e2b3c267439f8b160aa41d382ab02ea132c29d850d011634841218c830ae50aa61d38be1091213ac1ee82ab02ea132c2a4853b088e137428786610cc6144c30184210116108c2b98bc10c360aa41cf83a304550aa630182a902ea34c41c04bc18cc619840ba8bc10b620ab46a58afb04e201cc1c04bc182ea) (ReplayFast.packedGroup 6 0x12f46624725927a1edc3d789810e2a156432783e109ee1c9465e4ced929e1ff20d5c26d0aa60a4c2988533035525ae0bc8671066e33642ba8605127a23bc46d89650faa2a9452e855b038623142d48911129e22b4166872a846302e467741c1838208c20bccccf02f1134669a849082f3331c19b85a10b4615d40bc89471222134467682c105ae0b6c5f988ad0ca225ac3954179866e16842d1857508fa181448788ed1276230c44588170aea33b455d82c105ae0b6c5c488ff1156024457a831d06a61f543ed8aa50d9a32cc2ad839707d20f940bc84de99db09b455d85310a6614f40d58c808e4b1c9455d447d8c0a11f266cc54500f933363278cc6866f09bc19b85390c052f2627b86711292193c3eb89af19d92b064d78ae0904b09bc18945ef904a25222f5cbe109ad0a1e60285330a6218041434383899a0c52143c71b0a2a144c0398c9c83c30e0c19b81e106f20dec54d8ccc83c301f42a981af04de0e0c5608ab9050e07842f5844c83c30cdc18a812f025a33640f0845b039907862d181e1193a172c12285ef179133de289888c8edb1724335438380fa154c0db8be086730e0c3214337866e1db4274832e866f1db403e84e90c8619242f58339066e33da67ec0eb00e933de226803090b313a4324476d998e2164338807d0aea130467b8cfd09ee193c3ea87d7154a26bc681881710a624ec4a08b891966254c04885db08a210ec1e18437032e1db2681c53d0a6614c430287ad01621084273849099fb33f40758b8899fb14cc298860501d61eb267bc07d0aa633ce0db8c4499df2f842484ced9276243c4a08cbb928e31965708932988b2f8424543f787ee01d2607c2ed18892d960048b64977709d45dd4b1b801a21146074859998e319427b85a10aea2c6c42c893b121e247450a89810fae333c327485989ee33bc30288589637319427b85a10b4601f42ba8ccf04de253c4028ced1276230c4a981c311b232ec09780b1163533b64a784f714c633163098605118a0b544564c6580fa03ac2458be1036e154c5c48be1036e154c5f5c5310a662faa392cc65198906960348725034933a655788d2998b32dc2554cbb9712180a65bc5310a6600ca659c55912751e5636d8a470f29329e006812d09b5323641e8b7a946723c446f8a331191320e45c8919155e233a60fc07900ee17425efc9011466236a5e0c8c11272235c0e18cb286570cac18843b3877218541d94b9191c222dc48588cd13ee23ca5bbc67919f92c0608482fe93d30bbc14749e788ce174a4c2c329061925ee69c894b126e1a3c481446984de11a23e8c7d11a612246420894911fe1a0c4994841908219f433d88f8908324dc34a8902904b23641ab88fe80fb0f5c03e47ed858e0b2c45a47dd93ce28523bfc69f08b51aee2e586a317811ade49c8673127d0aa647d835711a901f603e862b04de0aa22b3c26f065226da234cab90619108e096831486bf0d7c070425b80f620920d5cd51183901f668f807c811b13a40b7407d811a16942d3858d0b3e152429d81ab07be096c244807c809b0134570407d8aea01f41778d3e80fb32b43578a2f071e186c16082b313e2180c14a84cb062e129425387ed07c202ec1578407116623a446f807d1191101e58c87d50fae2aa44d78b4d19410ace65682b3196d0e26268894a84b70f7c04685a50b4e16342a481ab04b60bbc6938cd318820a5c14780b7188e27c4138874f0f021dec3b587bf0f6a1dfc3d583eb06b20b2435b425b811a167c0d58d370b4a16342468c2f01720e2412d85110a1a28dc20584a88713167c2d28c2f0b1a32ac2d385750d5e32dc30d82c105670abc15987d50fae2aa455289af12ee34646118ca1107a25ec42042af91e224fc4a288c712062f3c46e42a98a76180a12dcd1d094d06ae046825b0b1a06aa12dc08d0d321f3a0d5c08d143a06aa0f5c8e111d207ac47541ab811a189c29d86030b4e167c09081aa83d7238c44d8cf7119106ae55d8afb04e21dac3a780150f6a1ef43bd8bcf0f5904866518cf2811b04842748121088e152429d81eb0b16163c2c8848904b6023453c890f128224cc23c894911da327c26e88ff06a606ac4f88293055e0e220d5c93319be24744488c1a811b096c0f5858b0242163c2448591088e152429d82a90aea023464f87dd1882334c66f89e9191902365f0858f0b16137421189f1052a180c11084cb094e12942b38563080e09140d586bb01b20232211cc9f198e181448f8943126a24444808bf309fe22445ef425b83d6162c0908489088e1524154825b14f20aa409081eb0b16096c22385490c4e349c6538bea84b7189c35986690cce145428985cf0012002c23441eb8846333c2118121088e152429d83cd0aea096c2d085a3091207ac476893b1292230c53c88ff06a62c044f88293055e23640e1898513ed0abe4f88abb0996129c06d82af03421e6a580c933121e252466f891d1952095c236895694f3349c68282710f3507ae0f58cc70c0a1f7447788c5126a244448084b905a2184c51dc7af0fc71c5457a47dd93e234120f5ccdf198e181449e891f118a24d448883eb09fe34943bc86e50ec626043dc841b0aba07ac309425b884604842238549079a15d43ee88ed128e24ec4a4894107ba16c44878489126611e412d8d4b055a27c447f8b1905261b0c18e87db0582)) (q (ReplayFast.packedGroup 6 0x22cc54788de938f307c53449a7892208c43ad8a2d0c9113be47e88d713ee2302135c1b50559066e10b85bf09de0a6c31389a7138e2a74691826b0c7e04c41158d2f03350a1e055862709a602ac31384ef050d29a62748cb28bef17dc0558a658c4e2a2a4e7c0791a21271e1be8c78934f0dfc63c413180f2004409884da930f082c1a68a2092d7189c23289c6929b0b5c15b45f78bee00944b585d100ee02ac313894c820f02ac3138cd9196613ac2d48d490c4e041c4e3496b8156189c03c894d99b2136c04c848e8bef336401280ab0c4e15d42f3860511b624f449a85f70b52231455789810f6e253c68145f7804a181449a8911097216c449e80ab0c4e179c46d8cd90aea0ea448f8d4d07d61e5c4c086e50f6e122c589861309ce22b416380b71a9624021d4ccd9004a02ac3138665164a1acc1d483a119ca34e42758be1036608ac29c8d488bdb180454b41e1964a078425345e7989619b2086c16702e2043222dc2eb1a810a1e69984a6848b0dbc1b8886c83c30dbc6728844804b00940f085f7004b1684143890f127602ac012850f123a0fac50f85cb19be13dc2d188c3048a179c46c845b13ad179e3138d310ccd091633085ed0b42243c287891d07d6287c2e58cdf09ee15d412281b90abb157422dc7970dca255a19ccd37127500960558627004a0a1c49d80ab11da168448785a31186189c19c85e711b2116c1cf891d07d628f447f85e916ca0dc460245e98b960dbc335445b850e02ac31383390bce236449d88ed0b42243c2d188c30d46116c47f891d07d628f22f3c5e7180a0dfc5b245e786fa301222dc28711da251c05586a311fe0c742f38339127633642d188c30c4e2c9469c8ce509ba2d941be88d913ee0e9e618872c867302ac1438cd900f2189c6028d3909d625ac6a44287874e25340f0c0ab0a2a144c0f080ab0672116c68541e181560ce431385e90cc20a1c0f043398c4e16cc19c494d8bee0e9a364c62701d601c22fbc0ab0c4e17ac2fb83398d360ce22fbc0ab0c4e17ac0f082870bee03ac1bc837b193917ae2db835b024e17aa2fbc0ab0c4e13b6298853319f90e9e0558627074e009634d8024874f02ac1d385a10b4615d4287894d0a2a144c3138605127a2314488886d123e0fac2e584ed17fa236c4eb82cb1302269a276c94d127a2314488891f12020fac16889ce874f16840558627074e16cc34d8a6514d2261c10b84ed09de088424185f70b963014243ca891a450e9e0558627090e301209fc163027e0e9a243c0ab090e0e7c1a585a10b46181449e88c51222247c1f58d2111b6070c16586c913ad34863138d20890f02ac351834b0b42168c66c86270aea34e45f084e70c0a24f448088ef118a244449a82d10972184c3d787b90f7625bc53786cd13ee236c24388ad10ab09b442a4487830600ec1cb8101036e09b42434d3989ae12440b680989a6f27dc46c4d318c4e0dfc1be8cf716c911d6441847510e50e7e28786271916129c67b8c050b960e7a691c3a709b5348667b8665180a172c1bf886c99cb143c671c6271511335e17b83ba9977189c659c4d701321242118c0590461322e313850f0cc932261b885150cd503460688032987f13a43118c8a97971f5455482588e9b1d343284bc9890a109a593caa117c12a664a78a9907a227c254cc94f185e32244db4147828e05241484a278d52192c1de818b0681283e311802589d200943218a0f068115960068bca894713a4513447d810e020c2964475810e020443b83eb083911be17888aa8827020c042839a86bf002454c432390921922129c02f005a15720bcc24f064502ae0bc86230156331a0ecc0bb01fd02ae0bc8623199e05e431585ff0bfa33642ba841311da094c4a080ab0b52230c0ec81c5197623fa0e2caf504aa2c9a055c1790c46104c12989410c5617fc2fe8cd90aea13042d88bc9036a154c0e282d91ace0ab461f8a59067a014c26a887901320dac05541c5921e24ec4768853102e17f46b588d912ca2c543ea846f08ea2a94659855b038a0f841f281b9086e12ac67283cb0ede00cc048800684a705e431584130c4617fc2fe8cd90aea168c2d088c308fa094c16b8a5913aa2f8426884910d7e02dc0d78c1d0f3621e415a84d509460d7a129c93b0c5623b4311894711fe094c57a87d50fb62a94366855b03722b6c455880f126511f623e8946882705e42ff85fd19b2104c2b282eb036a29642a9828f00a6122a2b2c41302f2188c31585ff0bfa33642ba856519770b5c622cc4514b30174624472597c21352209c1790c4618ac2fe8cd90aea32ec52c85a9036a154c61f87250faa1f5c5528a5d135e181449e89011286244446d85590bb60b1c2098612987f30fc6718d6694b3188c3158cd919ae18144a78bf31202231449a8a591159347616882d3112d32ee0bc85fd19b233cc2a985b704620d6a268c0b109210cde05c875a82f30cdc2688178946723ac4b288d68e4b2c6451944d199b213a42684179998e1c940bc8cd919750fbe06083ee99772aec4b5c955171105e6392817912820cdc338896b0b52243c476893b11b225943eb89af197525ae39281790aea0cdc33881d88e4b0cdc0bc86710aea25ac3028d1d0b5206d41568911016e22b4392872b05a6240466984e71a693476302817912d619c466c8575126a253c3928d03915a) (ReplayFast.packedGroup 6 0x15aa4ccc59b081226646ad44658ada11942b74d5b881200d42b7430989b604bc1848d4d0c051c6e315871a99570cc41894aa7995624f44a589431202231446d8a49154e299a6a9c5310a6601ca6a6c5310a6601d238dc27d0e3535263158a9b18df332c13a86c70a6232dc6374d418aa2089c2a6438d923e24f448888ad118a0e3446d4d3f836e0a5269cc2fd166d25f61b3866886d3307c4be414984be0da40a44d37889617021c3c037006612aa0e6c387039934d60e188b48bef17dc4784a9191ce2a4447c4aa191de2a844804d338b5a04c22fdc5fb0be208f41334793927a2404462891111b6160455783570f25313606e884488830d6c2a6442d885a10ac22084849647169c17981e2963f23845fd88b28c7b2c7c49c88bf0b0e242a173c2e7164507660ec84aa8a2318f4186450d8a1a14440058c4c9a6329442954cc191f6330445a4d2f894e342e1c884da8fdf03543f743bb806600d415d414987760ed40a4818c985b1dfc34f8c2d19d6316265fc1b5197d33ae3158cea95071a7c5414a1786ea035c50846c98a2a1b223dec5330a62285c00a876b0f7a342c3bd4d218f2223ca689c059036e017a688c58115cd342e2bd863899ff0bd467f4d098b4e0bcc5754cff84de2ae45f48291036e02cc0184cfd8aa601f42a74a4b8af2292a3c5c07f001a21145108bbb0f1533ee327894a849b11e412685e287db0fb42ac4cf78c5622a43bf869f185a266c675c51519cb0dec3344a478af62a3a1cec5dd148e0e72657c1810a4d1e4623c8ab10af21e4263cc5ab0c392a5e3518627195e30b450f8a9718f132be31386a30cd230b454b41e3836a290410682090472078a653c8b514ce232a64eca95154610322fcc5f9191b211403f89ac8bf30df463e44458bf211142f94c7d8d3e31e62e58666967b233459e88b6934f0024006800b0f0106ae29d81aa842f085c4d34c6589d2344a626c5111a1129d625f8a7484d31624134485185e231f20a6c05302991d0613c88508d1b0ccc3a042878d1a0a1a203cacf080d0ea625683a88a7b008429e432f8c4a0cba3e1c6290f8506ae29781aa934f188c4d341a5810a069253ac58914e909a625f826892bb19fc4ae4217842e30fa1c1c4cb0705312e3158ca688d301742344a07891234d23f3c6270fcd206600988188ceb19d45034c2d8c4e33da0a6c22902992be62258af8835314cc0d44bb7895a2eda3a0c26d18590e961d583a483b7076c3a04c49860232322f4c6a30bd12a2e2998a8a988b0b5c67d4c3784e23132602c625186d1cf621e873c8cab14bc32a40538452014a5fec083010a0e720e3c1c70ab52f5631e880b10912f3e6b188d48cd72514335893888c317ec23084829793115432845f7920624dc4578b7b11ba231c2fb87e0963f2c7c2c0857911812c7e486857b116d2a8646d89f711892a4646989f7117929a60da8d6694cf15ec5574a41835e2f522afc93d128624442bc893508f21e446a64039869a060c06382c5081a1ccc5548a6f0e8e03fc612839b00722314123855e939f273c33649c7951219b20d0c1af03411e563f086b794ce103229cc2dd0c3110361628a408713070c5ec429b938e24c2112c225006104c617e861c820f347c083813119b224bc5ac893d053624e434585a7117e0e2431388e90aea101c46a8a1d0f2a23ea203c5a705ba06ac55d4389820e04c466c892f16b2169c14d893d0d6e24fc47489390aea2c5446a848b05ba09b40d584e718922f82157c23f03c504c666c848b055e189c29c8107053604c430a82ef152104c65f08cd9020e169415786270bce208c118813083c32a940f08c82856723ac48d88c1121a32bc46b8a3d11f90abe66c848b0aea14e408385a705363364656840d071217fc2fe85a517c2296416082ef05ea0abc15984a7094a02ec1f084070ab21cbc534440d820e169c2d28539053615d42f3840d05820bbc17a82b2881b134c083882319b208c42d285e717c204c655080b115ca04c420682b4904714cc4114aa1836e3204550855295cb01c403a80731a452a463348665139e21c229ec03700ea2f2229cc10705ba09b466c85a7188a06ae29e85390355271e45e88d3179e23e24b5c00b19fd19ae46088d719d628ca2fbca6713ed115655582a687530fac22a429b8b3e041a122c3eb095a2b92115c01101bd07865548aa5142a2e420cdc66f0cd61a242f48c89048a002c004800d0f561a1c5b241078946041c0cd8cd90d12122c11884e717c20d6c1318c41036e08aa0cdcc9f020f02ac2ba80250bee25040cd81e10b52243c14d83a9183e25ac083429b928e24ec48e8a15154a1e8463241e1804a17dc0cd8cd90156189c2ba81e1183e0a6c2f3c4a707fb134c54884da8537230c4a08947127623b4313891d196613742738be1050e23fc4a781b719a622ac46c80c70592070c0af8aae850f0c745478b1f0c6107862fb88c3004a16c40cd8cd9015615d4143829b07fa078214dc93b0c4e24742f388d903862abc3cc8735129e22ac06382c905490a1e4a386270bce354a0cdc5f7004a24cc4a0819b0b52243c23c893b0aea0a1c48e87911429066e055802519b2189c4e385f711860094055829b11fe23b4313857517fa066c2694bfd9276236419c8a9d93062aba54bc36f06e22d92545c5bf035a154a10bc2170c7606dc2a94a6991d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ac273848304f61a2411f835b0d7509ee28981e109ce120c5f084eb011200e40098515004a09ec13e8b6484f702240098039004a144c0f084e709062f84275842504f609f62e5825d18bd09ee28a85131abd07860f08d3c847f287c0f5cd570ac9078628a80390a2607845b286271996122c1eb832a83c3022421285150a26189c302826f10da180c54d8d52833b09ec678830c811300e42878cdf002613dc04484dd09d2327c0458605127a247c48883eb073d027e1788aea8113189c0b7850f002600e43138ccb09160f341eb8a9b002a1eac3df879b0f0202243bd408b921e247449989410f2224ea009c0130a1e14bc04585c30b162c943bb81eb1ac5022e009850f0c4e022c2e685cf0bce189c29786030a1e332c13e8c4b070d022e313852f0c06004c287809f011613ac2fc412d8256136a04fc50f007229943e1408b8c4e143c2694013825a189c00983090a5e180c04586270b86199433681eb0ada1a8c15881e0811708fc313852f0c060c24009812d0072022c26984db09d62f8404f8adf1a8201e41eb83c518da121c0ce856e847f004c53241e18cda078411f85351ac508fe336838103c208fc2048570890f121c31a8070890f14d429b80708613004c09680390c4e14bc2c5860319b20c2427584e90116121c2fc85cd0ac6348c2738cf31046349c1e580708bf3189c3368ce31a85121e01c83090b1613a43138013011613ac09686b3150a121c33444ed9286231454789008117173c4c9866506de1aca009c0130b16022a212c69b141d022e297808b07ae10921ddc8d315c623e2009c0390a26145418484e91a2e00e427b830909ba13a464f852f0a26145400986270c060eec13980728777337c15a83e10776243c48e893316aa25021ddccdf0c0a0e7e4a18935123e244457e8722861334f4096c3090b1604b2195ca9b00e504b601c8627073e35a42978ccb0c0609f468084e709d21f0c2e68bef0c4e00e40068ceb06f604b4195439f8072189c2898515002614bc301827d073e287c02780171abd0e7e313852f0c0609f401c85150a26004c1bc832d00e6274427384e9099a0cae19586b28613189c045852f07ae332c301827d0069022e2978cf30aa100e60458c710071022e313808b0a1e129c1fe80390a1e12942028627194a2c1c2dd408b811600e450e8627061214bc2c68603073e0eec1eb842503c2136c1e28d6f013e15bc03b89990339109628985151add0eee13f8550873f189c01c852f0d9d0e0e1378caa8613284c01c41eb8c4e271a0f0c5cd139d033e4a1839f11f9022e3138acf007300e40458699143a189c06781e104da0b7455d8531077602c46868291036e150c118834883c309dc4c440cf8072189c1bb8275019e2c1c1c18d48819f0ddc637404f8a26145400640398072143c313807d1a5d00e601c808b0d3e189c02785a513de033c28984ec809f00e43138ccb01161a7c3378a1d04de01f430180410a622c8c36487bd01c6013a04cc009001a008201cc07d03d6189c2f381eb020e022c34f86990cde287404c88ef1286240449a88db115a247c2588038813307840f5810701161a7c31383dd019e123c03c809909b5090e4c38a1883c3287402081e116460aca0f0c08b0d3e01043378a1d16460e7c184881504860c740f041eb83d601f661780b705ea2c9c17a894f00fa1872067ca5307ba27bc27380cf090a10920f5ca1d01161a6434f84f70a1e144c0f585d194861c6a0f5c03f03d616945298bd109ce12121cfc8a911ae24c448d88eb0d6e21d2184c8a7117e246447488d50d6e1b6a121c8e3119222cc4708a011135022e313808b0a2619a4184808b0a2635c20f3c72f17f5022e3138243073e17443328667191613dc28a8c5901160e3c3c582f9001a002400580151336031c0f38b710f01022e50e8845011626b41c0439f873e0e3c2fc439f873e185a2fccc3d0486198c61486270bf219a427b851505f2266c4d38c5906be12d468845f986fe17e2331cc3d0bae090c3318ceb0f1630b467b82f9134e2804541835e8cc7283c1218a1d0c4e1a143e785ad0c320b0433186690a2a082c4cd856510da31645108a19069a1e52331c6270702198c54447cf848630f431387cf0a2a2a2433447cf85f2266c4d38c59144228041af46858c4e265433385150701090e1218c3d0c4e172c63e823b0b3e1112159c8fb113a23d447988b51402232a14dc92f0d1e23ea121c627048619943338c8b071e13dc1bc837d0f9e28745b8871b03d5090e1c78b710c4e0acc03b8243053619a428788211422189c3018c3f0cd2143c50e86850e370104591468589ee09bc0f542b380ee090c6a9829b8c4e1c6c57d8b7100820a6c1738b2285372dc43008a1d0f9e189c334850f09ee07ac58880970c2e336424741eb824207ac342829b05660c7440a81e0856723ec47c8d2111e90a6e159893883c318f40f088a7117e24bc47d825503060e720f0c63d053607843d08ae1167a23ca542c6270a262a126b8c1070c2d28061f589d703860b245004d6f8812356a0ebc8e111d6161c45940138026002c20485cf03ad35b617a87f49ad7051c0c74d6986f2264a64acc9500e108f611e82390ad9358e6ad808b132e15b201ac035006e15ba6aec905121221944864819801a002c1c346e187f620621ffc4ff07fe1b826adc56f10d2) (ReplayFast.packedGroup 6 0x1e1c293852d09ee2ce423584a501b20f84566893f18c2316c11e85f486ef02e41b8c0590ff10dbe05c82dd0eb23434148854902a2124a1b4c0b900b2016c337897b10920ec4539436785de275419ccc4707ae2022198c3dd10110cbe18b8630865734e4021830981720bd45c9810e84b7122c66c861c847f004c47242178a5e180a093c013024e085c4a489410cfe24ca10bc013024e055e5bb8cda824f049c4a384e90c46004c5d68c6509b20cbc0a0875a824f085c11f8127128505560ab81550545085e27b8013042e252c46d89350c9e1f543eb8a5d135e096c2bb85850b0624f4462891107ba2bda12dca5f12220f744a788ad097a096a10bc23f024f13a4311833f024e19242988541104627fc09b412789d2188c19f82170c920f7c1eb84d90a961d6c69381371736049c13887d084b70b34309423f847e0c244a3423f84b6004c11f83091296236c480893d17be0d5c16385770faa27043ef8aa907c22b1c05d84970952247a11fc23f04b70c244a1423f89ee004c184894b128e236c480864f0faa2aa452e82c70026252c1ab8935158e29ac05d81b9047e268c48884b90b06184a11fc935058e252c12d891f1a5a279c1ff823f0c250c2600986b1187d0ab60db854e84fb00344b54025908a01fc012427b8b222f32126c18919ad08fe1f085750ae107ae5b28c570ac9079e18e86db17fe18c20f0c1cf034d07460f38aae836314bc2c5856a833b23ec4858bfb117d066e0dc8bf482c7060c123839a82bf2a44497413f80122062096c1d518ed03d62c18585116d032e297889481331404065408b97460932027c3190da500e62c6852f1ab500964ef835e8027022c21280130072189c012866f0d1204b42f481b1009e0f6462084d309b613ac5f0826302be0262027c08b084a009409681b100721a2433786270bd208c407a85c909a62f84131833b009d04b6012813f0259057e045801302be11fa09fc5150a26022c2128039027e1a2207ac0250362022c21280390d1217a4337819b01ea057e5428106827f172c0f58a96825b1454289808b084a00e4344866f0c4e2a5c333836f03d5026604c813f1a520ee2027cd2306e20ee40b184da804b004c1ee804f17c213ac01c8013011600941ad819c809f013c68040f581161a8c0098627191232ec2758be104c611fc6914099825a348a027c01307ba013a012c5950049013e027808b0026168413984d101622f84075819c809f004c1ee85150a26022c0098039046203d4027807f001600dc04c815f004a10a4240827d006106760db855482bf170c2ca857081eb08c404580131aa60d6c38040eb80a62e02045c039011619bc61f8c9e8117004c1ee80eb02be004c313808b020e08c4313882301ea2f840db8d410aaa14c4029827a81eb189c26b80f51965022e2c7852f1046022c57d803482db163c2978d4081eb307c0b6866c81d7057c31380eb09a6004c1ee826f0c4e2f84273833103a22fe407a819d001a14f207ac01307ba189c6a680f507ed0746313837b0845057e00980390c4e13dc28783dd03a2250449981e119da253c4558d3d09ba2f8427384e9036e251c0af8b891a4e27fc47f831703061f2c318415f923a2aec6a088d90b52163c06388c31276299c0e182c902bd078601c850f03a224744998a1f00260f7427b862706f233b44a782ad04de22ac24884d101462e2455d88d903c208fc4c288fe847f060c1628c1483c32a4c37941d180260f7428a85130a1e13dc01c862703c22f8427484cd19da253c0db823f0c022fac058800913fe028402980bb107215541be81d10aea33143d780030c0a126c48f423f957635042ba85a9198a1ebc001823e855b13345f08627070508fe302891f115a2cd446d41e194a6004a0bdc17b1751022e1fd83ca811326ec2fa40138112022c33784a300721a2464f80130362041c0f084eb17c2139c131835b08c106c633784a300721a24313897c831f0fac589408b8112004c01c86270362243c499893b047e251c045818f152e25042bc8ae10f422a942698be109ce156441181b707c2349c15a8386831f022c0448627031e179a13ec1b70b6e15520c7c27d011700e40d8801301162a5c0098039036208fc0458025121e24ec48e83eb19be251c499862711fe063c47681e109d62f84273835b1a2606dc2aa8601079a281c149832b0e8e0c2446c8855055a22ac46185810076106c4b6875e861328f443a8308865723b449d83eb15521d841958855055a22ac4618581173d0cae46c8339081a0c2623788c2847f022425141b18112189c11f81b10bcd0ac62ac81d987c210540ec41b183c22f8431381b1047e09f631381e109d22f840448013007209f40128ccb160e0e1c29883d71a8109f601c86270d660da43f38668847f181411f427b93fe2b9211fc039002607845f084e9031e0224083823f19be13ac313893d123e24442be835b1a2606dc3008555140e0a4c16089cd0c2508fe302855e831f07845f08627031e06c61b38468831f07842738be109d600e4313823f091209bc55c846907061084148837b06ee326c0d8818f00862c0211fc0390112004c313823f004a17ac6798554847f00e40f084e90112004c31386b3047e09bc07587c30c063534438423f8112189c33441e1811234020d6c533035a153a044c0390a261454044842503c2)) (q (ReplayFast.packedGroup 6 0x81c178824713360e6c0c185648667164429b402583ca009218ac1370416079401c8b65001a002c00482c7004a1ed2121c4f70ad107ae01c81ea839b0d2c0e6821d002604dc0f2800d001600242b687ad0c420c540128242862b0024137831502660ccc18641cd826e082c422800d001601fc00481cd0f6a15c41a583530e9e16565dd82be839b04dc1058357039a1ebc38a803913c62d922b8c1cd0f5e1c5401c8b65026e278c10541cd80722d9409b820b0cfa1934006800b001218143d681cd058e15c40da85d5174a174a0e6c00b001a002409b864d108a01fc3da82d9039a2eec15d457180160034004803916ca13c430287ad006e01fc30985750ae2125c17c857d134d058e01c8b651abe04dc09f803916ca082c33e84f1001a002c004802100fe16543ea87db14ba1b342d582c706ae184c2ba8017036a1f941038163133516ae09b864d001a002c00487b505b2073419a8a688b2b00e45b2820b0cfa193a09fc4f709fe04fc62c456d807218145b245698d221c8209bc03916ca003400580090c0a04dc3d6456380722d94005800d001200dc03f85750aee0be429bc52f0add0e0617a8380807300e42b242019816141c56240398072269c100800b001a002401b8021085a00e42d289a6807314dc62c800b00120034100801500720be42bc85630fba08722b1c00b00120034100801500720be429b8c59002621f45db877913022ac22afc47917c9150627d8a510ce90af61b682bc8403003400580090402269c2d58021006e1502100c00d001600242af899b040234e43b542018abe266c004800b001a16ec62c803701b20be41f58c8d144208041058a3d0e9e253c1ef8cfe8abf002c00680090b76316429e821d0402082c6468a2103b6159229ec59f13f914de006800b1a0d080603f800d0016002401082010b5a27aa100c35f191a2884355800d001600242dd8b3b18b2266c10089a714aa280417c44f18012002c00685bb18b214dc4d384f1096a266c006800b00120084422838089e314dc4d3800d001600242dd8c59096a266c17a84f08a6f13c4005800d001200dc01085370a7a18542a0c3dd085514f65b884f08a6f1764278c00b001200342dd8b6500160024006880080730034004800b006e00e224bc3dd006e008424b85a10855125e1ee848b09e214f2188c497062201e43578392892f0bcc4dc8cf4862325ec4a58aa70b3e0c443c9446f891e111c246431193de14c429983dd12aa1eb2185c3110bfe0c2a222c26d15d5043e22284970445042e136827113c231ac23740d385ea0c2405b84d10216043c35380d28a6b0bd41368a0516ba059c6b54465945215ba1fac03f085d06a60fe840503aa16442978465025a1d0401a827707ea06a462642578d06238c1508aa90faa095a28fc3d70922014c2a9451b90f6004c449451589fe13e446e801311a1144e24684a3091d143e12a8479030614b43c489af149514062bc83c689c7141c57943c7878e2852268c30900fa253c61784a3888e13d224bc48300ba099a243c05909e9013e18d804e8813252c27d892a87232b1454a43318c5a180a11ec917123e138448a41db97962a32095cb7b189234ea091c8df0cee23ba03cc079035e164c297805f04e2053c4d4407980f214bc2c98d130caa0f5c056c8090061022648f867711e901e62c986170a5e164c01a8afb011214bc2c9803504e63424056807900ee048c25180d703ba15bc1988408824702b403b80790d3e1a94044852f0b2600d41398d091a260d6c018854d07b610242b781dd142e04ac31640ad811214bc2c9803504e6342468989bd01b202b41ad80310a9a0f6c1e28aed01c701ec13340d98362171401c40ad8b2614bc01a80ad0d3e1a94044827314260b7417a80e30142048c092862c8113164c29780350eee2bec24380d91ab600246b18869080208f404485b306b6111434f8593015a076c1198273092e0e442688c990c59135e18e863089a30ccc18544978142129c092851c81b3164c297877704e6342468989bd00ee0364133849709462a044dd8c5e890f164c29780350ada15bc2e38c5b01b2128c1ad8486894709cc08f8d1a890f164c2438bb8892f03642b481dd18fe05d4508412b84da035c0958a110142339c05684470061121e4f8852f106a1ddc0d7828b006a121c6ad80090802171c11e8088890f03645ce84a682b3108c0ac8079146d11fe46984fb11a111be0b984a488b7105451b4429963234ec32844259a9e00c2211cbc5094d105603c817307ff056425243fb818e12c460343ab940a0eac5ae43f7836e00c21f4cc9d11b90f962d9870087b30f941f489608773110c52942018d5629c20fcc4e3195d043613682e917ba25c405b87e50c3a07e410082b7075a0434087439f995a193a086c10d1ad50e1e29786c103fa0dac4cb436780621d6c58e42f786ce0bdc01e8381816e042a1bbc51b0026147a0abc157128226c4499436795320d9a1b7c55b12750d9e1b3826d016e123c22d8447185d0d9e59880b70312123c61780e5088e0d9a055c01301550da635187f686cf09cc22d433984920d3c5da432b81722ecc05c805912260cac457836712060ce41b788dd058a0ddc14a8cbf035e231c01d848d09ba0ec45f08145126e0da425d818310120f5c2a185490a961e3430b80a10d5e02ec07f86f30dee) (ReplayFast.packedGroup 6 0x334c46e46618026187430d80370b3e1aba320c64f0c6a1562307c60f128918d627b8a7e8a2b234c28a88ce8bcf09c42f3462791ce23ac46f88b311c2194456584f08c1f244c3c8893e806f00dc68f45eb8a562b4c54a45bf8bd60ec42df8b2c83a31a5c0e845f98a2e22322f9c943120222b449a83331221174649384fb1781003623c825509e21e840738761001904c62d381310ba117ae3128b3e8bd3259449b45e784da09cc63584648bab10cc4b945cb913612ec473455d87d615721f4c8f1115e0fa4481437791ee0d4c47240a1814201c206bc00906ee172c4ca403381ae00ca182c59f0609090612082390be5052603b81488ba709b415c8a3902ca051a1cec25f191d0c0e12a8183148e0e743d486cd06063092232c4650ad5173e1a98a6d16a62ed22e6c641066510060c182c5080115c627c857082f7149c0bd85248b8b031c1648a9515462d322ddcb23118916de5288b6a885b161c216415f82be260c68c45ab91ce237c44d88b30a1e23822cac55b033915c634b8ad88adb1a0457a456587c228f22b1c27104e601c229fc9f7147a1cc4554898116ae071c27e821307b114de26e84c88a3325d432442ad8b7e0ab2278c58717f512764328acb12b9125e233837688df1e84523446d8666060c261852a885b2fec5658af4884b166c098440197620cca1d6c5430921006e07f81010126006a1b8c499093a13e4406428995720a2423740b5816a0dc21bcc5d712060aac5fd432d950e0cb41bd837900110cb65438669065a0d7e28c800886671a5c23c800a815f02bc03843158c5601f4685421584da0b7460e807702e2077c4af4097948209b46868215183a025c6a88cb707ae154210ac52f13b2153c2248bc6828f051c0c640ef8b1a07942c38aa501de0bbc50d821511a609b40d5831503720aec15b83ad18c60a3c14881af0a923544201884d09490c562c68d54842b24bc2c38aa5155d03be18a858d125e161c55280e70bae23e412a8ce911f210440f280430a6a09b451782dd0356229407781a3051e085430143158b1a10440f280430b0e039c50e88f9062a234c29a826d145e0b740d588a500760b3c54f81b9056e197c301431583ca2a9414c8d18834f09c40d3431398e2201217cc48d01d62be215fc54f0a9a06dc085c3df006101ce297821715f6042c03942bd9466251213ec90909f6244a03ac949123a0804494407384e2343a038c07100e500d601a8243089201d2121c2eb13aa310421240358b2209cc1388601006a0f5c57b40758896122a039c07500e6002210ec5c70b8a00220fec8e911f6235420688a683d70b6c5ae41918d121884448416982d20644479824311fa07f40f58605120218841ee8903189209f410e86130fbe161447d8af71169087630289010c4623dc3108903032223cc47c84fb03fa232c2fe860f13de31c42d48cc0832308740c88902843b090c47e81fd03d6087413e816991be18940b4421d8b060874309427d907a07f44e442438bfa1814480824307ca23ca121c8cb0c0a240431288df0c42240c0fe81eb0bfa25943ea8a5d0486082c45a424395ba087625c88f8841716cc00c4209833207720fec191108107ae46587ed187617fc0da87e4839b30242368c0a83532f8461741918c4205a6302890080471884011853f157500f601e8b6101aa29340b48190825b04b40d481d503fa265c0b882bb080a31b20c7cc85027f146428b818e826f00ac01682a5105d01fe2838ae680d70bbc4ed405585ba0a42010c021066a02c44ff81b70762123201bc02109d22a6a012c4b115b100860128021180a0cd4312826f0626122c246844910c1009601085bf1809008613783350c4a13a45f64017880216644b18b29085900562078b22801b03bc5b98b6c8017060c25d852c80130024005800d00722d94010835f00d608740128017002a158c2b687ad026e082c3498055027d005e035821d001600340048037002e0be42e181b080d700e45b2806b0cfa0732035c03916ca357c0e6800900fe002c006884500722d94010835f05a204fc3d7871500d504fe010835f00722d94278800d0016002456e8497134d01ae57a86510e9e0d2c1ab85950f69005e00b821d00d604fc2b2406b80722d94010835f026e082c168857f09e2005c10e867d00d5063e01c8b6500420d7c09b820b05a215fc2788017043a19f430987af12de070c527402580420d7c01c8b65108a0034005807f00120b440c7820a802f00e45b28d5f004a00841af803916ca15fc278800d00160024310813704160b4430987b70f5e26044b7801713ee1d3c0f58a67161a09f20f5c00d0012002c012802106be00e45b2857f09e204dc10582d10c26005c3db89810d36299c00a4017804a00841af803916ca15fc278813704160b4430987af000600340058009092e269c00b8621002621f42ab884500fe1ed415f81eb0cc215945db8b1b18b107ae010835f00722d942bf84f104160b4430987b7135e07ac610827c83d715fc54741cd826e082a0c7c2c105960af43da40218042009609b81ea804301fc005800d001200dc19982f9004a28840da8315026e082c01c8b6509e215b43d68017092e1f944d3899b0afa184c3d787b90042000c4c685a3002a063c62c85651636060c12140218f761b340da83150016003400481cd026e082c010807f0412))) (q (q (ReplayFast.packedGroup 6 0x6dc28c82950857154c5458660875b09bc31285bf180a16cc3ad85bd0d6202e421083ad00ad109645888cd04f2232a20bc75b0c95101e23c85ea87eb11544ac43b99ac2246a1afca8f1596304a194c2e9137e187463c85ad0613010c0eb425785b62f6a01cc69f0efe18a42fc80388483145c1af423f8c561b1a0cfc00f04da114c0cf833083af02dc1848be682d7170c2c588350d46032c1208208801f0ca434682d706ca1bb418581d702d6003a0ebc09b02d60042011c02304ae075c21282379ada03920ebc3b905de237c1798b7f0582095c464802303ae01e447541d79136239c0c183f5116608dc01185d704aa08fc471801711c2075c2e5803b06661e1c3c786f701ce1b3407f86c5153d08fe0ed8571047d0ee6509802282e30b7413682b7135a05c44da40e182e2038212bc0230b1a1d6211bc23711d601e4011423784ae08dc478425791ce004c47284e111de1a6426e86210c8605343234237846e237c01183b904ae0bec50943b980460bbc3fa42579136239c4ee88b3046e237c2eb88e103ae172c12b88c9059200ec23c867f09ba123424580a3079a2db43af87670e2a1bf408085210c9d095e01182e3142508de11b88e104ae0ee44ee88b28773239c44d85d700461fd40f2803f002e238c0ed84e284af35b40114237846e239c4ee8256872b13fc29587850e2a219212bc4110bae075c341423791ce11e4208867f0bae137401187a10f4e1d844c6823704ae226c0c1852b09ee13fc471848b094a0f340fd83e103ae105a12bc41111ce008c212804304ae0ba41ca852b02ee2b0a12bc023084a0e2c326812b0c4d08de20888e70046172c256842511c6048e02185ec804708dc01182e3137e239c2ec88eb024623842e584790d4a1c4c4ed88f10cde1502011c8df046e008c037c59f0eb1008e11b82dd002a23ac4738257004623bc4ee804311c222cc47488e509c2134444d85cb0a1d008e11b89dd060a00dc03788f10d32188429c8023080d0b0e06d8c9084af08dc2d28758846f2774474825711d6141411b85d907ba16945bf842f085611741dc8484846f237c47383f511662324161857b0386238407285ab0b96226c26e803b03062a7c38f82370919141617785d911c2095c47588e708f214142e58a1d11e219fc4ed8541802a23bc2a088e48a0b048c47342578b3e27f455f866f13ba22cc4648abf0d56237c16188e7025623c42cf88e903861a042ec83dd16fe10ac12b83e10a0a1582340c9dd1166232455f86ab11be0b0c473812b11e223a40e188e10b02095c2828c22888b11141358a410cc314c4038461f89c213e456b8bb687eb1a3c34b83f48a0b1e644c087350fae0a9c5b4883089c70b7446443f58f1623ba091c1230b3e187a091c8eb05f623a461c81230bb2010c2f688f10cfe23844718661095a23bc271803711c9048e17d8b3680df239447488eb116615ec12a812315aa1f5c4d785e30d0611ac2d2806f07ba0fd211fc23f11e10b7e2b1829482cb0994351836d08a60b7c403816518a50b7e1b682df07690e5627b84ff16c2238a09ac50502690e1e2c883870729048e1c5812314061a043c5c30511d50be62fe854f057e06dc05c848d09e62f8431641e18bfe17f40f041cf8aea1e2c4a0876b121e161c0d3c8c315ee0f5c2ff85fd179a0be403881cf034d1e2e2ba89410bfa1e2c49d478d806a2f323c5c5790af6243c46183dd036a15423c0cd3709221dee0d78070806700cc08fc11f01411dae2fe89ee8e9f13ec56847418aea27ba320c7a10f3a2a9438a86408e5f101415a4721926a11e44a1453f8b0214fa045c697011516ae2e585aa8d071a5c58f466d892a19b22f5c4b10bd5173e34185ce88031a5c200450f8d2e143a2cec68314d915a625c856889e309dc3f741298252325213cc69709e1068613881a083d709b40f541338b3a02c613b813280e302c4038411f823e01c2094c12900e1036e06d8070815302a4038412f825e01c204ec09d00e104ce13c8070812302440384011802204ca007c00f0265037e00780de81c3003c070471b918a09a448846e3915a231453a89108db724ac49a84f9123d1b4e2048cfa8d93249c4968925120e140448a46c189c20cca35bc94b127a24ac48888ad123e12d4271418f844a22a201cc18f19ca00e2359c9351202060c45646a58d421c4a349ca5f151e23ca1c6c38d12011a164848907113e2334479867789c215c625885708cdb2f3c6ac849b12ae031c44f466b902a227445a82c91195199636d889686e30f541b84663917a13ec45d43b7914a13ec451423b877a08ec1db45cb8b962382330c8f111c2239c28088e2824b04940384645948202bc14843cb891234fc5f04273892a13e41398cb887030cfc01a8644833f180415d819f183908ee11d821e84e7004c4934225800a0f2c69c80e5816e0bd4021830915860e040b2894f0bda039413983df17b6089414945ed81a60e3a1e5c94f05d218742a480b71a890cee06a8422865b004c49384e11261096e314832c802b176430e8cd909162f8424780370026186c2cf86af166e19bc2ba801501620cec0db85ed051e29843718271020e19ac03884f70796193c1f087d50fae2a944d78d190bb615645ac401580fa010401b8013129624fc48989370cc22c2c4a28ae10f422a9400a825b118e2f842738a67036e) (ReplayFast.packedGroup 6 0xb04168828f067e21ba059c52f0146020404183470f6e1ee43b18a6f0202217c059875b0aa6153c1e685750b1e2f0a1a3c61315ba161443983e5110d0d16156859710be0b542d38605111e2fc414a886f062e0d141a38bfd0e8e29743098add0aea21cc29783668b4f166c43785a717e2223a2d3c68710fd165e156859710de0b442cd8605111e0a5418b8bfd0e8e29743098add0aea21cc5ea823a8b2f0bb414942ad8c12165c2d388730c0a223c29783130b1e02cc15683668b4f12fc251459b8d2a21fa2cbc605111e0a541a287f88a3f12e425e84af10e6147c42f4541879a2f0a00bc87f10de223c2eb85870d5e21cc32680170a3619dc43b451f953221da268c87f0976134442f43d187a2123a251c0b710bd0bf64218c13107d04161368c2a816b158c121409d813a041203ec2fd016e2f6c617807d091e02d4251409d93720272284c5a70889141626e848c8903214c40b896088831a2c43f442f8026210a205c58908350fbe1368adb18062d721d2cc81052e014c67e43898912138a1bac58b01550dce2cb80aa8677158c30141d1929e122c2478809007e01c401883f903a10cde2a68d410b810cae2c780aa865310ac5ca431587be2124186c64b066e29ca11dc3dd0856087e248816901721d6c516864a828f188c42c4077867e08ec147814700ee087a08fc889023d0276082809d0b4a0f742ec832b16fe0d6c2178a3109020fda122c26d0dc2158a115c4b10f0e1e3c1ea86cd18221424603833907dd07462218426813b231c04e830d03a222bc489822b127e160412289bf0209074618688af126e244c04e8921095a231c481818303a2252c4bd822b127e160430f8245125a0b7419581050b3e0d6c04b82bf036e150c0b48cee861b0c34072415982b225ea186c32902090bee05b84e282b30c14155409d808617b404e40d983060b3c07f409d813a1d642cf8104813b0274247880902d204142cf8440813b08ac04e80d902b21232115c079020903661eb809d118e22bc46e82c909120414182859f1296185c3558079065624fc20584230a2617dc2318314813b041425484a502e628dc24783df091a037c115809d118e22bc46e82c9060a167c06c894b0c2e24fc35585f706562ae41e58512848b248425a892111ba031c1f5838883a30c1408241ab861a0dd41b98008820b24dc0828cad03a222bc11989dd12262514463858708f200ec25d8a5f0f421d8420e83e1083e0f3455282450b1a24fc55788dd05ba06ac1448abb0a3e1732122c913128a161c52f87a1154a091449f8aaf0eb22372122c52f13b214146a082b50f0108ce5b88ab70bb1074617a8d3903a2010c0828cad126e284c30785ed124107460828b710b4a0bec357410584660e9408289dd118d041649f8037126e25142bd81d112422ce4082824512250416695810483a3251469581d1020b075c2d283dd0c3a041424741d1920624fc2bd81e5126e244c02181d111ba0cec5b08a0510122f8a1d2c233115e277449f8945118e15ec49b802100d6008c48182ab06f30b3c181423380d608ca062c0c5018225820b3c6a705de0cfc1da83bd02ce0e940c64233926e25141198599122611e42cd8043118e15d401b892d1126207c42d82ab06f21e9c4c6802103ae008c457820f042210cc2f58541124108ce01b808f13ba1d6411945cd8b9a240a2f5c903126e251400b89130b9b161c1bc83c588021e9a119c8c7120624dc4a283c50c3a00841198b7f025622bc00b8c2512260fa6200874a878b24dc4908b39004208dc1f4437b80f60f12094c37b02510fa645784b107d1101e49a891111b61b6c45686b3080d1006167803b0b0e060c25d847914de07a44c6810116da0ccc0518a3485f70bec30e425584aa231445d88b7117a22c418e84e1069a100212ac255053e236c46888d3119a13842c385cc853f09541a6829f15521d1c60c8c25126917a65ff84d6804b13e401245d382d2123c2a182948b9709bc31482168b7f295c54f45ad921a24e42ae891a8b5709b42e9823b0ae30dac0a34541897613e409e8ba683af0bd40eb450f8976143a0a6c1af186e29840518a2f029a040432e8b670df212941e6876314f514e631486ce8a4305a429d848e8a3f003c31645198e2a17a446945058b1a2d2211dc33f04760a3a279cac10f11138e22e81b70ff2123c148848587ae158a22ec29308ba0a5a214c605023a2402144c2dd0029015613680548217054402982890aa61214085428992020a2430288fe851314bc47d845d05260b045d982f305ea0b7445a88cb03860acc648848f017614ec15286170e6219bc4c08289194e240c4fe88fc851323ec16e88cb11e60bcc45a8581155e26043eb8289085112160db805d02a2014c67e84f488bb180428f8562823b0474215c3b1068a10aa08ec11d08ab1d6c05c83470922152c1eb82de823b047424543e394ea1cfc13441698a66198208ec48d016e227405c80a3180a237c41b87fb10de0f341ef83dd07ae0c8c424803111e6158c03885fd0c46188432581b7055a0a3c0c988f7120619bc2ba82c10c2a23fc0b484bf0e560b643db87af116a1d8c38a803b16da29d420d811d01760f8425488f507c6302406086b8885713cc1d8875b036e10ac14a86010ac60f5c2a9442b876206dc279875b091210aa1d6c6250b7e09bc1d683b10c76)) (q (ReplayFast.packedGroup 6 0x5c0f28adb07de06641a382ac8167004444582ad10fe00e40308063008e01940228049002e1c2c008888b0afe19ec05986ff0f6e184c25c842b170902ce01c8011111619ec0308063008e01940228049002e1c2c2bf8085010207cc5ba81c30346219c036886f01660d9c19a87430fc621aa059c06100c6011c03280450092005c385808501020044445857f03e6070c433826d16ea068c01c867b01060a3c14a82db0146217c25e8a770c2501b6136833f19a100e64498039110e01b463a888e80db00441e4406b84da01b201cc01111160ab4449887f007221bc008888b0d220184031804700ca011402480170e1615fc042808707e2147c26e814080730044445887f0d220184031804700ca011402480170e1615fc042808105a201ac0f98039016501ae008888b00c2018c0238065008a012400b870b0afe021c0738c328073004444582d110fe1a440308063008e01940228049002e1c2c2bf8085010e2dd40d1803906ce2ba43a4403990fe09b4008888b05a21a440308063008e01940228049002e1c2c2bf8087051e0b6c42f8325097a1c72008c87f007221cc0308063008e01940228049002e1c2c008888f060a221c2bd81e5010a021c04b885f00d621bc2cd84010f4e178a04bc04303ae1d9407240398022223c182888710fe00e444980970d2e287443740978022223c01c88930d320184031804700ca011402480170e160c14443857b177a1e845528aaf145e219a01cc87f00c2018c0238065008a012400b870b0022223c18288870af619fc5de879d0e2a2eac56a887a80230184031804700ca011402480170e160044443857b007221dc04b88870c5e21fc07b887b002608ca07bc441010a020c04384e109f214a204bc03910ee0044443844100c2018c0238065008a012400b870b0c5e0794041887310fe025c280861f0a3500e601c80e701ee1d84008888708820184031804700ca011402480170e1615ec31781e50102021c07f8893177a1e742ec871510e6025c3278635083903fe43f8011110e11040308063008e01940228049002e1c2c2bd862f03ca0214043864d0a36138407f809702831fa423e40ff8072039c2ec80f780c2018c0238065008a012400b870b0022221c2bd808501020b0416e81f30167070c433409790e6010c26840398022221c220806100c6011c03280450092005c385857b010a021c2f2401180222c2c43740378df61d7a008c1e50716004416082cf10be31e4184401181660184031804700ca011402480170e16079401b8bfd08260c5c18e834b10d609bc008886706ae224c01c869f0c5219a4333830f092d00461378a6100aa257c508819903be08546a8807b03560c2c3158141002100de059806100c6011c03280450092005c385808501021d1c3a180e70e2a00dc2ba89fd1126025c3ac81a310ce070c0f6409783ca025c5248866812f0b7404b403781ce1bdc0308063008e01940228049002e1c2c042808101062dd40f981a30372070c433826d05ba26b414980bb014603dc2514017802e0794136803701fe08dc44540ff806e005c2b18605111e0f5c1944037802e09b4433826f10d6217c07f866f04b6223c01b888b048a07bc437869d0d52224c4438359068b19445658bbc83df005c137886b04da219c42f80ff04b6223c01b888b048a19bc0f7808501060d341cd874714ba0c4c3094037810a00dc353869910f621bc44985cf10fd096e07f866f002e09b4433826f10d6021404383c900f2221c2f0879d068a1c5443789650d42224a07fc417110e0e84445885f0626091400b826d10ce158c0f780ff0f72096c30940ff94de020404180ff0176031c43b84050951105e1d080170bfe0f24610888e879318144454245802e07942ba858904890e861e4801703ca02140438a1b10de0d142ef85750b0e09161228872868b005c137886b04da219c1a6885f0f521b34612887e83df005c136886703de0b2442f41ef802e09b402b888b058207943fa80e480af0b2c1368866802f005c0d18c7110e6015c445858d03de221c2c383450e6e2dd21a2c085010e039c3d085de83df015c03c888a80af07bc1a2805711250d1633d887e80af14bc02b41ef8a5e07bc44980578c0a015c44741ef98e221cc2c4801703460214040864d068a221c5de87a10f3a039c38a8b7503de194416082cb03720d2c15b8866868b162c1a28605111e16cc31282f8868b181432a888f0b6610ac191425b8d2221fa059c68f10fd005e059888b0b26005c149829505820bbc18b886f17fa1d244d78416802f02cc445859303ca028c05b885f007e0e842d3801705de1874268859910e5005e4478079110e0d143d486cd0f42039c37b80850102020c43782cf01ee2ff42098317063a2984435886706ae0a74063889303e621dc00b825a8b4f02cc4458593060a00842cb888710d621bc1a282cf0f521b342098367069a298443345938b26221c220888f0b2e21bc2cdc69710fd165e19f89e88b270c142c989bd111e21fc347886e874302cc44583a1082f0d141e4c079110d0e8605b885f014602cc445808101061e8437b810101f20b0416482cf01760a3c433886f14120e841e44345810a021c2f040b381660ab6302888e81670d14059866f0b3621bc19f80b90856105a059c347068a0ab40594367862e0cfc5fe886e868f) (ReplayFast.packedGroup 6 0x15c429802d005216241aa8adc8073001442585910072209c17284448073015c42982d30106015c42986f30071020e02b885301061254002884b0a5e19f438a8af505fa08fc4194083800a212c41f82d90259018e015802f093e301c27f842f10b5015e02b82dd000a212c2c686170106215c417866f0d32018c42d4083905e18bc02b82c1000a212c016802b00f20bd417782f3109e328c41388371056018c42d85cb053e20ca031c05705de20dc160802d00560d5c5e44057800a284c425400580ae0014016802b0c2e186c2ba82c104a61e6439a82a505ba20ba02bc005005200bc429860510ae10ac11d8c2f1076209c2be84bf04a61e5c0f4841b079a087a01bc5170ed900164238037000a214c529842b010100de01b8057000a214c41d84b91682018c3af4037800a214c01b884f0d52020201ec1b505d609942d18a41041a08140418c931ace00f41578041020607da041c2eb0b4606d4132820d1482310419e85b500be15542988c8107b602a40204057806e001442985750aee15f42bf884f107620ac0da82eb007a31042da880a806f0014429805710ae00dc2ba85770afa15fc427883b13da20aa01bc837000a214c01b882f058e00b4015802f02fd00de02b8857106e0014429802d0052021401b882b0afe021c34d8083109d021e002805710ae1ac42d98087106610ac6024087800a216c4298037105615fc41b866f005e0d4c4e04037908e00dc41f805710ae06d46b38637010e209c19a8833062e09ac0518005010a20dc429866f005200ac25e80fd0dee29bc3a387b90fe2184c42d869b161d021e13582d909e202a42988aba810b20dc42982d305a2209c428882a80af0014032403984da00a401581b5007209ac3f2883b0146209c25f80fc809305a42474005809220ac016802900ae216c34f86a1109e20dc2bd8005104e0b3c041ca9f0e2e018e4d08252800b012401b883f000a010c0694057908e155c031884300ae185400a4057805a00ac017861d0eb20b04177882f106e0d5c02b82a680c719bc016802b09f6018c30e875905820bbc417883706ae0fd2031c02d005e15d451240498aae103c0984037805600bc0318843010a012442d80870106128442383d50f0e00dc33786990d3e215c42784e1138a15ec41d8a43105500de0318843005600bc043808309421df439a804910b6021401b80b3105615ec2c0884f187a20ea059c61905820b9c09b408790a60204042857f105615f441d8577109e012442d80370d3618842d98643170e06cc1d8404980c6210c016802b005e0122042c063108600b4015802f01062f5c250408389f2211a024c50700921282040c60510ad0196302885280c700b40178063009301243bc40638026216c42384ff005600bc250403780c6214c2ba802d005e167c2d2884f108e00dc41d84ad1681018e2ba802d005600bc5ec84b7104e12cc41d806187ba253a02bc731009326042b04045924e0c14494401792ca145432740118022218c00b888b05e6005c4458011166e218a00bc87f008a21cc25c80170022218c04080830c0a223c0da842b185e217c02380a302d202e4080820b0eb61be444385530ec6160c2a04047885612441ef83d710920b7a022c01110c6181444785a9036a0f74215855102d2124201ec5a9036a0a3c30083d30ac500e616c85a90889005e0088863058221fc00b886f05a60b1c42f8867007212bc25c8877007a21ca01cc039110e005c43782c710ce0b0400888630b46111201cc01710de0b1c43382d310be21fc34a801110c60194031806100920114023803900ae21dc0f58adb0696075438585770689015e01c801710de21fc34a8083010e0e5201cc01710de0b1c433826d05a6217c43f869505820044431806500c601840248083008a021c02388930a3600e443b84f90a561e1c3b083d5180e02ec62182b90e160dfc2bb84751ad62cc201cc01710de0b1c43382d310be07ac56d837d18e62d8200bc057110e181444780170d3a224c0428867059a00e442f40858022218c0da806c802f0b0400b833f010a0a3a00bc33f0bfe0044431801704c20ec4323401785820044431801710ce0b3442f833f076a0ef40428297051e040c2ff827104060e041574085802206d443140178582005c19f826d076a15c41de401780ae221c00b887f0d22020c0438085016621dc257852b0f1226bc5de40b396c2004443180b3112621fc16080e716ba17fc06a40e798c6118c4ad40d581aa10fc1da824d16ba30d414181630162118c38640b386da18844c88667049a119c24b886905c1021627b8991112613ec1a1887a80af00444318057055a1a8c19f86210b5e0da202bc01110c60b0402b885f059a219c1568265188a0cfc3548803077a0dac633405780ae219c302888f016e311202bc89310fe015c008886305ee0b0414c808518820ab413286a910060ef4267818b0312120c0b1834118d10216449887f00ae0a64008886304ca0b04302888f067e1aa42dc83b5077a289c2678189088631a40b1405780222c8443140398cf2004443182f710e6160c04280870bc61e7438a89650ace21aa00bc01110c6160c2bb8873110604cc1c340118022222c00b8877007212bc43f4039802e21dc008888b0072020c043887f0cf613fc69840178022222c05982d510be0b2c43380570582)))) (q (q (q (ReplayFast.packedGroup 6 0xac02384dd0d2a1f5427c84550716182432586490bfa17fc31086b1025e082c1eb864f0e02244c46382d115ba1ebc001849912ae0f8449f81b1106a162c2e3821d035e0afc2b780af00660772023c69507161f543c38783005613e430484c90a4e14940888177030611ac023842b02a621241d6889b13e622bc3108649184e1d6a0a9c3df0b7a1132023c6950f0e13e429381770f061324088842b065202dc1ef8047109206dc0a941b38d221c8c25c8a5a8357260453f855881930354108821300d2032407f411f860e131405940a983060b4c285872a805700ac054811f09d2188c0c0c32302db0f7c097411f815200ac215812f07be047c424866f0c9504be215848a823f00ac054842b180a23941ee83df07ae241c42483230ac617f45c5811f00620afc0db8575008e0a3c05b82c111461cac3d7871512ca194446882d706ed047e4d5802a815300ac016c42b08a900ae302892b005a02a43048013198e332408f86510fae26bc01589a906b500ae3048013198e33243028935128600ac5298910823f18143048013198e112c2758be1126a33241ad89430ca21f5c4d780eb005624441ee832b066d03ae300816901d502a601680130c0a04bc0548be1023e32f40db8cfd0bfa14c429984db0136129a054c12f09a613542fe8cfd035e122c66c80a8825f00b427b811f091a02e40b48180823f18240098cc70c0a2f8449a8cc9036e194c08f8cfd0faa24f4055816914ba2e1c1d28911058212e42be8612805b18240098cc70c0a0d2c0b6812f005a044c5f98c9705ae27540d584e717c206dc66941ab830217f467c8b4283030afc66c848a805b0d2c016862b09a611a45f0402d82da0d2c5f98c9705ae275401685fd19fa28240db88790e4900b626983fd17c22d0c016416d84de09b464b412f869604bc4e581130c56014c269412f8c12004c6638605025e0d6c5f98c9702da0604273848a830317041138cd282db11242a58cd2825f016c05c823107ae152c2b184211a0a2fca00fc43d003d047e2978cfc823716d42aa4113822618ac08d84d9199604ba08dc62b17c213341c1411384de18ac2988602814f031c53a40a58bfe047a04ac933123a32a427c80131251022e40b807581aa084403440618116029a01fc4dd185d00162eb89331362073c32787d5154a15644a9803f000a230c2d4876a800b24cc4d8864f0faa2a942eb81cf123a0fb4381864d037a305c030891d102e22ac3fe800500e900fe1f0864d0bfa0f744f784a90b5212940b988c30a3a070c22f88d9084e256c01f40079362175c0e781b90c5602544d780070bb9025647685ff0fae27d4416865711fe23641a5894c800f08bc31588ed08f2243c23b89470bae26c40e78817032e083c32787d50fa61f645548aa5030e263400383c30ab224ec04a8c2f11560294272811b01aa1c440e581c906c1029645588170c620c84189817a812b2f841ee816c800f061c31588ed098211dc23889471362205c00384dd086e18c43b7832100a1001e31588ed098211dc2388817086e30bc3b7873b115601440738007025a02f405281810226025436b41a581a2129a0ccc1fd123102260448904831703fc06a418980d20352008c0110901029e00880a6818b00441154005800a0044062417f802200142ea40ed800a0044076404f8022013a0bdc00502f5058e002801107b1051e00280110a7d022e0028011011505060088326826f00140d24119800a004408c4133800a0044383412d800a00441ae4125802200145a2411b800a2ea2003c005000d040e00286bc81ff001435a40f7800a004436f40698022001403440e7800a004408d405180220142070c0110da9035600886d081a7004426f40b3800a00444fc40a987ae049415f408991e6076c44f40878b3e02161ad82be810716040e18abd14d60fac044408183862312032c2bb01c20ada02bc8d311961a5c34788d7060a236a017c563016e0f42002c05710a60014040402d836e0e242a940298ac61912002c029106e0014425802d171e00bc42780638d5219542c5828308c2192c13183b0805f211c02b8853000a212c0168b8f107612e401488370d22160c5a0875f067e10ac38a814712fe210c56a885a805b211c002884b0b66213c638805710a61a4441d84b90b06297c6068b408057160c52f402980ae214c040805710a600bc41782c7026e018c02b8853005e20bc1638005109600b4014802b0e621bfc2978065109e2e941f281a3107616245df406580c6015c429802f105e0b1c01680290b0a2a7a031c06310ae20ac032882700ae214c017882f058e0014425802d005200ac1528733062606d453780fd0146011a032c05710a62144040406380ae019201cc7a1151d00be017885b00ae214c002884b0c0a313c42b402f908e015c4298063107e0014425802f097212f441d8b79104d00be02b8853007220ac168867d000a212c014802b005e209c06c8a6f0f7214bc04386130e8220ea017c05710a6018c41f803910560b4433e8005109600b4014802f16f214bc41d858915ba0214041406380ae214c01c882b0cfa00a40158847095e018c27f877d07aa1bf43ea80d913e61814413883310ae09d419a8256810f0014425852f00ae214c168802d005200bc2c48add04d202163db81a30dfe1d8c54f840b109e0f342c585508107) (ReplayFast.packedGroup 6 0x11c3028935005600bc48884b9006e184c3db8763016e13044a18721012613dc36d848f079a2df2049c0470c0a24d40178911007e06ca00cc037008e18140178911126a12e401580191202024c4a180cd016e09ac46282d10e5103364808935097222b435982d30c261ee44c68333098615a2049c0470c0a00ac01780370032240414c8911126a12e440d80ed118a0b4430987b70f5e1ee43dd86ff0ec6000c537898d0d9a04b40a4849502ca22b4359803b01b204040518093019a2e7c20f845703b210ec27b8241003607e411686e70dd203840348b8d03e903361e683c1003e12443a884dd0dd605740664165816e0b6c2714149922224d425c84c1123e1b6c6928c87027f170c1f081b0825b011c302802f122224d425c803700560064480860901da231416886130f5e1c542608cc70812193a00dc935115a1acc01d81f9003503b62d180ad85b2111200cc60904da181449a82d713aa02041ef801904d611740d180ad027e331c4a788ad1a061c6c3d781b90e2a0adc1a58a0c815b181413682d713aa020400c83df0922137422e81a304d6231448889350982250c076840903660b5405640ed80d606e438d80ac81030fdc66940198c0a05a405b80a3126a244421c83df00321c84040845301761b8c0da8d670aa6014c24540818c0a250c3048169071609b414c84c1198e020459083308103181405b88ad0146244425c881b118a1b8c681803b0f6e1ebc4d787630e2a2d1c5978503141a1d4c0ad812d01d9006602e8605016e22b40b480a304da0b5c4ea835b0d7e00640d183e3118900de02386090cde327c6678689006e09b416b806b13aa0d6c09f80b702d205240b282bf0b16077c0d7808119c104fe13682d713aa0d6c035826b020a30dc0a98c410922195422186bb03bd00de30480470d12327c302802f122224d425c802b098204fc01b8533035e09c4682805b0103017435f403791b61a246678c9f0cde244401b891f0db605ac0a9849109ea195449e803d010215720b5c91f11b61a246678c9f1222016c02c8d4b118a123c1eb85631a0a303c2a588ad02d6280449e40378316123c02d83d70ac634144ea854b0a92150c230860304be0e8c05280370011062e247815387be0f5c62080310ac634fa09fc605008e236c3048689199e327c306802f122224d425c881b0056028c05b80b902d222b41ad801902d6231449e803b1402070c48f8a2b0176030c05f8435086604fc03882b507ae0f842a989d703460d8a09fc193020603dc253822d027d012602485528273154c5d7855481930f7c1eb8031012204e40c540ad929e22b2017c0c9015a181402383dd0056130449a81cb0aea151c2d0858f0b52074468180b7005e054a0e8c8c5127a250c3db87af135e260438a84ed14ce156c36988db037201aa0e5c3dd091e05a44f741a1836a2312064c0ad008e0f7430480c9091d054e14a80530925032605c835b193d02b60238609015a0f740248701193d02b63028047171e24f407a88c50afe0f7401580ad00ba03240d781d1123e2ecc05b8071115a0ad425b83e1198a1ebc49a8003190d03261ee85530a422e1a056c3dd019202b42a9811d8c0205a414a40ad87ba06dc05640c98c0a011c07a88c507ba2ae462080c90b421c045c38169156a124207ac1b50b522e1a064c0470c0a2e3c4a18c4112022ae44778317005603241a8811717322d7a064c02b008e18142198435127a2c3c40d80c90f422a942ac855b07c206e406982b5012214cc0d040c99286291c49e404782a604bc1ef884902ee19bc016812f07be21240bb842b030218842ff83d7180a072c023811d0d52090c06488e7121203d416b85190f5d0476016842b030218840238937023a00b421581810bfa30140e5804703aa082c4738909117a0b4451d8adc83ab00b409783df109205dc21581810c4218243584047808e054c0e5c81d085630ba0a9c42b14a5011e015804702a506f61fc82b482db131c183415382da054a0bbc42b061905b621584c10cde00b4602812f03020f341ee83df07ae18840de8c2f03961aa406480b505ae05b407a87b70f5e1d8c38a82bd0b0611e420f8ad5115e00ec46340f581920b0407a817682db243413e816d1225072e2158c2f0c6e18842fe802d180a19bc304811d0d62082c68e81cb0f6e1ebc3dc87630e2a29bc0ea81dd04fa244c4f988e083bb162456a88af00762e7c36580d883ab231c2ce88b2839717fc2fe86090c2615d415f854f017219140d782ff014a07240e58add1705072e485857f116d07263bb821d110a00220dec42b005a060431085fd025e0f74602866f0c12248459c88e3120a06f408e86b113e6082c3ea88b914ba0b4456e41bd885600b40c08621124204bc1eb866f0d52246c0b6ca6301e9011e01584f9008e0f5452e849907c20ad4215856302a600b4337812f03020f741ef816d07161aa406480f5016a2e5c160817795ba23020b6c60902a618dc31085fd085600b4602866f023a1ac4105816d05822f6c68e416d8c2615d417c40f581920b04175812f0c260f7407a415388560c5424540c98ac60cfc4c5877b051d02be21880a7841e0322023c02b09f21f54023842908560cfc1f884550c961924097866f0bfe0f741ef83d7048626dc24680a300e233843278913118e22bc05388dc808f011c0b68848808f)) (q (ReplayFast.packedGroup 6 0x14bc6898031017202844ec845d07ae29e417f40a18caa14bc6898031017212340d7804707ae158c2a586550a5e344c01880b90712051417f80a101f61ddc44484650906316c10e825f0be9006e2ba81cb0035017e0a784f4803700dc0da8019115623642ba8041003614bc57b83130f1a0f7c1eb88ff0ac6029448e81190236344c02f8421052a2ab40a188ed062e0d3464e840d09ee1cb426a870902da24a208cc0370032073c2b18216814b2bdc1eb85630aea085c0e78af707ae158c10b852f036a046c0e9805f0eee00240f080a48037006401b890f003615d449d81e30af20bac2b98019036a250408d8505023104b61f58384823300640f182eb11fe06d44a081190236108447688d9069a0b040a48b17048e081c0dc82a1025a1cb20a4c8ed05d617a447f412d830e135a08dc0b902d2017a08cc3df023500de4ee8036804b229c49288d509c2009207dc52f0a9a153c1eb81af169611941bd8208806f15d430e82c10c2e19bc00d8029006e18f43ac82f505de1abc00980fb0212046445b8907119a23cc27085cb03ce008a08cc0130b0e11e445a8897117622c40c184bb09c214b43c786cd0b9621d40114109802619bc454892711fa235c19680251236172c03980230cba0d3443a84a7160a1d1a07dc909117a161c4984037805201e401b8909117a16044974037803600a401b83d70ac615d430e82f50eb201e44fe809d0c2e1aac1ef82c10cde03ec0b48543091a108414a84dd02560c5c0848aa901ce2e4405d842312ee0ea40cc41098f8e18c207dc5750c2e19bc35589fd0eb2187417a856300f202741608087017212340a784eb028a06bc05080bb01ce1f5407d82a91416249207dc5750c3a0b043ac82f501ce1f5430b866f01f61ccc53780cd0212198c36e88b4821316040e18907010a23ca07dc5750eb2187416086170cde032c23f864e81cf1bdc55480a90196033644c88cd11962d8c45840cb854a2b1c69a40a985520a8c46a4093829e1232042c9591556293a01bc5750c3a00dc023c48f101205a404240378aea18f44ec828b091d00a62ba81ca803715d400c8947005224f44ee88c50b02006a01ac0ed164500a600c8029128d00be4fe83108057125420340298aea01e44a181fb118a161c00dc1cb12210066302802b008e00bc48880190c1618442c485830afa23144a1893d036a03b432a883515ee236c1ad803507ae02e448084350862158c3618421052a23bc18b834d00361acc1cb401b91b62404477834d10361d1c3a28aa90e122674183820f032e046200cc0470c0a00bc488802b006e024c00d80b902d200a4462801904f60d6c01a80cd1285006630280470052231400d80a3126a024c456801911b600bc48884b9006e0b3430987af0f7229bc4b787b7135e010449e80cb018602a2065c93d115a24d415280fb03721acc01e8aff1286091c52540a98c0a011c00c88db012622b4166802f122224d425c80370c261edc4c081c70c0a011c00c88db012622b405f801b005e244449a84b9006e0b3430987b71302206c2ac83e1015100a600d80a3008e18140178911126a12e401b801911b6024c45682cd0c261ee453787af12de1edc4c087630dfe206c015803b14ea044408080c3017e060c014893d13ae25e41f081c101530ad40b1819300e100a60618605126a244425c82cd0c261ebc00183fb0e2a1edc3b186090aae02a4014829d141a331a054c605122200ec0f284b9059a184c3d7896f0f6e1d8c37f871b03e62cac10d80e7026e1d7423c83be803700ac0238605126a024c456801911b600bc48884b9006e0b3430987af00060fec3dc898d14de25bc38a87b70ec61bfc40d86090036032c0fc84730152231401d8109127a04440a4812d0e3607cc595821b031105264b7815d171a055406184c50db104b60148ccc8223115c228841c815318140da82eb12021bc426e849107be0f5c210856311de0a541a68317015104260238605005e244449a84b9006e006446d8093115a0b343098d470f6d032e00d80470c0a00ac49a8093115a006446d802f122212e401b82cd0c261ebc00183fb123e1ee44c68a6f12de1edc4c087630c12130427b8459098613f420480cb127a042446281c313ae2c0c1524109915a24d448882eb12021acc158800a8197244429785390196231417585f303362672065c91f115a236c0f282ff00520a9415080bb069612ac62e83e1105100a62ab8935037206fc014401b808e18140158935012622b400c88db005e244425c8037059a184c3d7800307f6247c3dc898d14de1edc3b186ff098211740d181b50e3623140dc81c3037e18cc49e801b08b213f4204802981ce1d741df87210b86032a00dc45d036a23144568935103613040fc84730052240400d824f0dd20382014c45d036a042424883df07ae054c2a48c4100510426297893509ba149439086550b1613d42f389d481271814023801911b602dc04982c10596068422e4093805613040238605005e042436d891f016e00dc48889350972184c3d887af0e72000c6038c87012602ec1f08429056a0bb42b189d5186e054c0508491022214da049c0470c0a00bc4888935097200dc30987af00061c5401584c10212006446d860912b2331c0a48092821302dc2478c2f07be0f5c27184f50ac60bc40a7814b008606bc06881088127) (ReplayFast.packedGroup 6 0x4843378a1a803b012c00b81e50532000c00d801d11fa0bbc4988a1d002a174404e401d8036012c0178aaf0f321cd40e18017025a00dc001801d115a240416482a50176031c48f84a709ee287466e401d8036012c0178aaf154a1e84096800300020094658400180362abc3cc8735059225e40e182a502b600640008aa50f4209442ed85dd0876114412580690e1e1dc406a84510876070c00d8aaf0f321cd416482a5018e02ec0798797131a007406081f101e203a423d810f004a13dc2538904821f1394293401d832a0072017c04b025a000c00d8939114e0094497890b08f200ec25d8a5f0f421d841ea841d083e04441e1801f0ea21d5c3b483bf07f61cf200bc12d006e012c001801b0716005c090802f127a24e44538a8f0f3a1e9c38a898d021e292404e410f9272004c4928025125e1b04485402f8036000c01b801700960e2c090812d053220440e18aaf0f2e1e64372873513ee0a9401180bb004a18e41dc826f1922180a012c5a50395005e001804b006e04b414c838b1022167c0e580170c2e187401789fd008e0464337809d084618040b485d306ae02ec2468317054613741d340178096000c01b812d053207941c5859f0396204400d838d002e14c42998025013a05641ab8a6b01af0a640e18ac9114e076c48c402587160794012877f021e172409480d6821f1a7c4ca810f08be088a012c013053220441c581e500460d344c7873113022abc0688c830536009200bc04b0d9e14f4025809d06ae0e2c0ac8003053204b44088023131e2aa43ea8016825b08940254127896219b208ec8a7125e1f6c3668c2513ba22fa089c90709f2242207ec93911ae230454e84ee81eb249445d8303114503ae0c7890d097632d2068cd65122d030e28e83fe817f109446b4073816e0ec431f8072811b0c6c08a8b99072d021623c846c80b3070c042404b80961234025816913a20cea029c52115750126136814f0091012e029804b091e05a455d405380960064046800311b201644878011803224ec02988c3038624a400d848f016e22ac164836f086a10cc3cc8735054a25e411a80c3018e02fc008891d032606f403840538b5203d40da855100a60472024c4f50896012204dc05d090d00a6500802880b3006446c804b006e023402c809b0006012c2088019129e22ac461803b006e0234494893b003610cc06081a301a218042a9844b101213d2068c1a303860b241c5814f09ea112c09c85d7155e1e64079873503e60a94595821b018604da060c03b03860b2400d81f10e2e2684557409b836a0bac22e80b902d2154c22584f480b30064025894f1156137401b8947000624ec47f8059089624cc344809b036a15542d1894115c21e8c199409b8032236445588ff058a00dc4a380031276006c46182ff038600ec04d860102d2320414881a3062e07c4618871881370064001893b0c061b3c2b188ed0aca0ad202cc01911fe012c4a788ab11b2016446182ff00760064001893b03860b1426e8037011a24a440b801b126613d405c814502a2117441281a311da2efc05f814680b3012c01b808d036a13d402c814f0c0215442a985a315f1012e00c80031276006c1e683dd07be0f5c2448389121e158c160809b029e108453c8295006223b447f8221067614cc29d804b11b2030448e8c910176034451f804105fe1cc4103898113f5012e00c8533121e0b6c13588ab1186012c161891c80970064001893b00360fac25a804a81830fac1a6812d147a22ac07188c281370f5c2b185430c05023600c80031276004c0558949011a251c06084eb17c2139c49980fd09b6026c1ad805301d60cdc24283ca813706dc00d8019170e155415f81ad121e0f5c04d83c71922247207ec08d01822f8400c84e709d6000c055893b0396006c27b801900262524661864f0faa2a942ac83e1056a1f5c4d781b71266251c48783c715c224744a0850d02360d6c12e8a790d5a1182060c16f0226134a046c0130c5e13a42698c3f011a09bc6028bd30682049c28883650d6101ee24d849901820f3a039c2f118f5000e00c814300f6163c487859111860524455803b06262b3c03988d9123a0b24063814b014603f43798003012a2a520a5c4e3091a123c17f844707ae152453c41498a5e046417d41438b1a01ea049c4b5018e050c47c88f714be024c6034143881a1cc44d78a5f151e22f208cc6030ac60a044a840fb873e0272056c67f16290296335893112120eec45288f9117a00ec2df4093935e1de203dc52f0c06158c1eb855104fe0a142714037885600b40c040338422083c0bf4021817a22aa00dc01b0aea10ac01680210302188417c4029929e22aa00dc575003602b401b801b0aea00644618029121e161c2c08941127619542978d13006202e4136804707ae024c41a81af006607246b7821d00f606c46288aed0be2099c1d78104812719542978d13006202e4136854b0125006e2ba801b01c6072c05240e3816e0bc40da845c814b006401b890f003615d446185870b02250449d86550a5e344c05281af023215341eb8563181e038c356860301f619740d240e38bf6118407184828233006c00c8037014a152c4a740a5921e230c2c0893b0b0e250432a85750a5e344c01889d907ae158c0a78c2e8037006401b85750036230c014890f0b0e16044a0893b0caa))) (q (q (ReplayFast.packedGroup 6 0x2594011401f80760b2400d8aa90ec22a941b08b6d083a04441e0801f0ea21d5c0348c1707e5009617784ff0f8a1f541ea8a13003b049c33684ad113d005e3268cad16160562005c4790159000601b8017000600043128621085600b4097848d05f216340234001804a00bc4ee8037004a005c001801b000202740098629143a008c005815f01fa0074025804d017e070c4628ae1116d013633587a10f3e2aa455281871542329c26b84e101e9012e00d88a7117e242c47d83c50339007600d801d0e622e4452f87a10f4e2a942ad88a7117e100447d401d935e26042ca400b802e00dc4ee8001013a287433580030c52008c01280130bfa006c1c9865b0cba1dcc25381b90176029400582a50e622aa44d78747003a04244a1401d801619ac00e82550cca22b200ec6931169002e335889911ae0954465400193ba00dc01280170002226446688b10076235c44c864d0036234c23c84bb009a235420c83e10952129427b81730b6e28dc28240018c9a277401b8025002e000c000804d117a230445b88970c9a17fc2fe800b05de187400e848b14b213745f086630b6d002e45f88b7118222f423c8897118a17fc35788b50c2e13cc00e89670015000601b80250002193402588a7009b284c55b839280971934001801b155e26043eb896501f6008c31583b68003193401b8025002e000c2ff85fd000233d435783930c2e0074404848b091e0a2c2a9844b09ea18ac2658106803b33642a48423003a28dc246814f0a25011e22d842280030b2432689dd004a005c24a801b05de284c30e84e30146011c01d804b000224d449e87210976070c20c86cb1455012e01d84e30146284c16489dd004a005c00d8931127212ec0e18a2b0176129c27b8bc08003000c00d804b004618ac000892f0e9e2492025c35900760b2400d8a6b12ca33540e181bf0faa2d6425d8aa90ec20d8408883bf134a03da023c025122224340008b4e80830d6401140398bfe17f4684403793ba048a012c017004a34cc07240259372005c585866b000617fc2fe859f0a7a01e40ac809d010e011c05c8c99079a0f5c211801d091a030c05d80df09ba053c22780910346009445888bd116a198c07387d50db900963358037004a2334484890711e601644854037913a229444c88a700b2228a012c66b003600ec01288d319aa2efa012c03b0cd6006c07384bb0f0e04d401286f90de61bfc3b1896f03e22e7c05483c301a6032c3f940258cd6033406c8b51177d005e00185ff081e010c012806f002d009629a8b3b05d20eaa00bc02500060b8c30e85fd002e138c05c80dd031a02041ef848b0896154c0d7828d01b60ad42018c630012257c11c83b2804b0094090803909ba010401b890911f224c416e8759142603bc237892e806f000c012803909ba010400d8037031e23f448682dd145e005c2718183007612ec50986af0176028c07c89390cba06ac37c40378006009401c84dd008204842ff85fd05ba1d645178a1307121abc1448a590cba18a469b84a500460f8401b4041881e231444b88b7117a230445a82dd0666284c3c48ac1117d00e6012840f0006006c16e8a2f14261abc32e84a507c200e446288b7117a230402688be807300943ac81210036010448488f9126203bc01c4041800628bc01286af0cba12941f082dd09160f7c3ac854917d2008c2a28a1319b212344e880710242006c01b818f11fa24340c182cf007612ec0a64037803600dc44e88ad114613841434037803600dc4798379169d00de00185fd003611e401d84bb001a106447d400d89760032012c0030c4202743128023060a1d94311840f008614d415580370082225c45b80251179010600d80410ff6227447988f711f200ec25d84fb086211e432787d50fa61d8439c8b2f1742083c02887548083006c0e24037860a000c31082ab013a189401186230c5e0064409818f008a230447e89310b9e10c40c182cf06a6093c04680510c0d009633188bb116a12ec32789690109005e25389ad142212a40ba8880800704b40128041002e012c001805311322c8c01b8b0b11a619ac46581830a7a2c2c02b88cb0b3e027430e804702320f7c2a1860102d2174c210831702561d3201bc01700a6000c09680250082012c01b88db164622c446688d51132235c079809d0216233c28088d28217005c001805311aa235c025812d113200dc46d8025119a010459188b101e60274339801b0c823282079c01311a2234c270850f143a232a032c27700c9014e02582dd00a503c6456893d1222247c36d8b6e80a7012c029861c816302c406d8c1c804b009402540e980e208544da401d882a108a00bc017053204b401b804b0006009402085bb002e00740018299009604b40208b23118222dc07488b5117e225c01b8121117a11e40c184bb09e60ccc042852b09ba291445d40e980960bbc00e8017053204b401b8003003617640208b23118a22dc46088bd0d1611e430e8a1d0a4202743678b15004500760258b0b003900d62cf81cb008200d444b88c5117e22d445c88bd116e1a3c0ed81830962027430f8013117500760258017025a000c2cf853d0c3a02740ac82c1053204c408c8897116a22f430085d306ae060c18b874c802f00dc0258017003a2c2c2cf861d008e04642a1860102d2174c085848c803b00dc025801d005f) (ReplayFast.packedGroup 6 0x8c62089b7001a009616b89d50101008e00c80010aae00f4461890f123a000c2fe801b00b616d41ef82bf0156337c04a862d0aba00a40dc806b11b1008600c8001001623fc00a890f123a2504001801b0c4618840228949004224ec66f807e804316cc031401d867e05da00ac019000200544a040178002006448e800b11fe000c31286290c5625244948567001e22ac46c80c719861ff4100400d8032000446188d91156000c2ff890f140224ec32a858b0142046c682400b803200044a0800b11da000c00f80010032000c31489490c5624a41c5893309f618944a38b33086210d44cf801702ca29440064017800200640018629129218ac494893309f618944a38b330716267c40b88d90bde25643ea87d90fb62aa44c686cd001a038c05b894f05f630bc46184470582026c0dd8179084206bc064400d926622ac4028ab280170064000894100160d441a6834f06a6252400c8001002624a421980f70dde000c31089471266003400a890f003a005c3ba400d8032000446c80ed1186000c0b2800d003f16843b5400d8002006449988ab0006243c402803b001a1bd400bc187002d00360c182cf01b23154080400b80320004001800b1292004c3108929128e0c7400687050f9a005a00ec0010032004c49484f9144612b449d813f0931005e1c581911666135a00ac5a10395003600c8001102e0c1c08a81170065002e00c80011282205c499800b1252007421a843109f616743e987db0e121ce43668ba1002e0c640708211042605fc081817d02c20054010400b8032000400588c30716000c0c8893313a6003200ec019000225040058933102e24a421884fb0b3a1f4c3848739002e0c6402787270422061200bc0190002205c08f400d8002000c2ff85fd0032188c1b98947013e2bac45582c10fc1002e000838b0006064400c800b1252274c00080030c4617f41ba8d130032251c499880f035222aa005c001003224cc40b8433086213ec2ce87d30fb61ce43668ba1001622ac0068015041e01d200ac0010716000c0c88019126617fc0be839b07320b0418b8bda801b13ec2ce87d30e722e8400c8001102e0924127817f022e00fc264400b8002006449984fb0b3a1f4c39c8ba10fb61b3421884350716000c0c888170b9e060c19c824f02fe03540b080bd042603fa000c003000217f42d289ee8003000c005809d0c52008c3108013000228740068017007214f409080cf003a00ac00a8684803b233c47a891f117208f40f340158006002c04e8621000218a40068017143a004c01c853d019e0484011801b002a229404988d2802b002c04e8a1d0006188400680170026000431480390a7a0484067802b0046006c00a804b009a2b8200ac4ad0006002c04e8621000218a40068017143a004c29e80cf024217f400d858d0726196c2b58a5f07c20dc43d0400d85ba142400185ff05ba002c04e8a2f0cbe0ae405d895f03721a7c3378759143a18a401186210026000400d804303ae163427180f1017203a40c981af14c20d24114800d0ffe227c48289090226242c45b88f3120e031425881831385003600185fd00360054450891711ea22e4006891a802b006c00a84ad003a3004025401d84e616b200ac8a5125e12d4600400b802a16343ac800a802b002c3ac859f00160b7400a864d00020074656801b044a1adc59c80fb0faa1f64552898d01a21b24270801f1232242c5ac84ad1835007e3e981870faa2a9400582dd0002006c2ad81b9135a05c40328d51065e015200ec00b003a043404b401d80021934001862316721894011830500160b7400d801d02b2193c3ea8aa501a234540758353023a156c0dc89ad02e201946a880550c6e28ba00ec30505ba01b4353816703fe16aa005c00b003a03946178073071d00760058003002f17fc03e80e48017000400589170016005c00e801f1211007600b800b003a24d200fc8a5000618940118623003212d400f8aef004a141c022401f8006189401183050c4617fc00d801f0d4e059c1778597011e07fc03b401f896a23dc00f850716de23ea012c259155615b200fc8f70a0e07ec2e288b4802f234c005c0030036002c00b8899119a12c400f88db004a235c03c83c711a900962fe85ff1a121274458401f8fe613fc00183050c46189446b88d1004619fc5788431086a219410087d30e722e840534017801613fc0008017113e12c454a83d50faa007c1828d5c803f005c005801d1221005e00584ff095a007c00b801d072222b200fc4ad09fe000c00d83050c46189401183590cb21f543eb87d907aa26bc4c68a9507ce02643f5818f114610c423c867f041e04f4030852a8017000448288cf0006006c00f891f060a189448d800b0045007e0008905119e228400185ff0bfa18bc00f88f51a1220541ab88b9004a246403c891b07d23092012c8f506ae020a00ec001003e000c00b8025011217fc2fe84ff1a1200b43358079003a0acc01a80d713ca1df2016c0030bfe17f4684802d112e12740c7402d83b623f424e88b4804b17fc2fe88a5122e23e468480c7102a1eca00fc0030002005c2ff85fd05de2c2c684801f114a242448b88bd018e12d41648a01125e1634520846504020f8449183850c56010200fc0030bfa17fc6848001004a2284482891b117212ec23c801f0f0e1f5433a89150c56)) (q (ReplayFast.packedGroup 5 0x21943d287d50fae243c1ea8aa5135e0f742ed80050c56253c00388ed11561ff42ad821300f500160048019000200344a38003126626c400d800b123a252443287d7135e176c21d8b090fa608643d2890f07ba1ce40c38095102e24a43168b33000a0c0431884c9127604ec57b814106be230a006c0090002000c00c89331362002c04a891d102e006c31186250c4224a44768949086610d42188c130fa61f5c39c89af1742083c0598125015e176c29181cc80170024000800300360064005890f001e0064000800b121e00244998479001a175c00185fd0036005447f80110aa215346a0894f035e06d469b88ab100a230c248803b00e21cbc15a893b07c2106200ac009003200044a38003126626c4006800b121e175c00d80151292004c3148b3311da135c3e489af15c209e40d3893a802b26c43a78a5f12521e7431587150ada23b2008c3d707be0f3400480190002002c487893308f2000c4d885ff0036310405a89b7118622ac402855f16d9003e31089490bae003a006c0190002002c0048003001a00440098621125210cc2188001003224ec2c888c3092a175c00185ff193e00544a78c2f07be152402f401580320004487893308f2205c00d88ab100a2f9401d83bf16b62cba008c009000200644a4800d12761644461800b121e175c001801b002224a4311862b19b219c447689331012122c216847909ce23fc056808111b1004600080191292002c48780090bae006c00886710e9e24ca008c009000200644a4800b121e175c001801b001f24cc4d9815715a1003600c80010016243c00485d70006006c2ab85b10156003431089491252175c49981570e9d003600c8001125210c421980090016243c2eb80030036251c071893314fa2ccc4028ae10e9e009c3cf894909fa061c314863111da0c8418f808a8017002400080030032072c1ee81bd18e2294c195848f1276002c03881af0022012446c400b8c4225244d980048013000400180191282007c00480190002250400588ff0d520072004c0190002243c006800b11fe250400185fd002a24ec01e88c3002e016c02e85b507be1afc15f894f034606bc05588ab0182236416b819f001e02c406e862d056a100c0c686a3073a002200bc0010032002c47f80030bfe009400c8001001623fc00185ff188226dc4558941002a00f4461893b121e236406081a31a0a02e41ad885d0061005600080030bfe17f432a858b0486310468989b7006202e468281050141003600c8001001623fc4a080030bfe17f448e8017002a0084011893b0caa162c1218c411a2626dc0188bf70019008e0008019123a000c2ff8557007a) (ReplayFast.packedGroup 2 0x9003200040068947000624cc4d8800b012a205c2ff8005002618a44948b3311da10cc21881330f821e1426b863111fe0c5c190831f136e022c45587fd00ce05ea002c009003200040068947000624cc4d8800b012a247440b801b1292))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1541740 : (runProg 6 (evenMask 217) (s1541740,get4 s1541740 0) p1541740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h54 h55 h58 h90 h105 h106 h108 h112 h114 h123 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1541740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,Z993,Z1780,(R u121 Z2943 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4000 u112 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1298 90),Z2049,Z3273⟩,⟨⟨Z553,Z4100,Z553,Z553⟩,Z1428,Z2389,Z3443⟩,⟨Z752,Z1581,Z2657,Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3938,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1097 70),Z1828,(R u121 Z3132 121)⟩,⟨⟨(R Z417 u105 105),Z4022,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2196 u41 41) u59 59),Z3297⟩,⟨⟨Z610,Z4131,Z610,Z610⟩,Z1491,Z2439,Z3515⟩,⟨(R Z840 u85 85),Z1617,(R u114 Z2685 114),Z3828⟩⟩,⟨⟨⟨Z189,Z3960,Z189,Z189⟩,(R u71 Z1155 71),(R u70 Z1944 70),Z3204⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,Z1375,Z2276,Z3324⟩,⟨⟨(R u70 Z664 70),Z4162,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,(R u114 Z2574 114),Z3613⟩,⟨Z905,(R u37 (R u1 Z1647 1) 37),(R Z2803 u117 117),Z3873⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3980,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1200,(R u71 Z1994 71),Z3247⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,Z1407,Z2332,Z3386⟩,⟨Z709,Z1553,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3654⟩,⟨Z948,Z1746,(R (R Z2883 u54 54) u55 55),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z1794,Z3052⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4008,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u90 Z1307 90),(R u106 Z2161 106),Z3277⟩,⟨⟨(R Z575 u108 108),(R Z4105 u112 112),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1466,Z2395,Z3467⟩,⟨Z771,Z1586,Z2667,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1103 70),Z1848,(R u121 Z3144 121)⟩,⟨⟨(R u90 Z450 90),Z4028,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1349,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3305⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,(R u90 Z1508 90),Z2459,Z3548⟩,⟨(R u114 Z875 114),Z1622,(R u114 Z2689 114),Z3832⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3964 u112 112),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1168,(R u70 Z1950 70),(R Z3209 u122 122)⟩,⟨⟨Z487,Z4063,Z487,Z487⟩,Z1383,(R (R Z2299 u41 41) u61 61),Z3335⟩,⟨⟨(R u70 Z673 70),Z4166,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1531,(R u114 Z2583 114),Z3617⟩,⟨Z921,(R u65 Z1682 65),Z2840,Z3877⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3986,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1212,(R Z2005 u101 101),(R Z3260 u123 123)⟩,⟨⟨Z532,Z4084,Z532,Z532⟩,Z1411,(R u106 Z2361 106),Z3415⟩,⟨(R u71 Z721 71),Z1565,Z2639,Z3661⟩,⟨Z958,Z1752,Z2896,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u53 (R u21 Z1019 21) 53),Z1799,(R u58 Z3067 58)⟩,⟨⟨Z368,Z4012,Z368,Z368⟩,(R (R u90 Z1318 90) u122 122),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3281⟩,⟨⟨Z580,Z4111,Z580,Z580⟩,(R Z1478 u85 85),Z2421,Z3498⟩,⟨(R Z790 u112 112),Z1604,(R u114 Z2677 114),Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1118 7),(R u53 (R u37 Z1860 37) 53),(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z4033,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,Z1359,Z2230,(R Z3315 u112 112)⟩,⟨⟨(R Z627 u69 69),(R Z4143 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1512 90),(R u121 (R u114 Z2522 114) 121),Z3577⟩,⟨(R u90 Z882 90),Z1630,Z2698,Z3859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3972,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1176,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨Z504,Z4068,Z504,Z504⟩,Z1393,Z2318,Z3372⟩,⟨(R u70 Z679 70),Z1537,(R (R u114 Z2591 114) u122 122),Z3632⟩,⟨Z929,(R u106 Z1721 106),(R Z2855 u117 117),Z3881⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3990,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 (R u90 Z1251 90) 121),Z2019,Z3265⟩,⟨⟨Z536,Z4089,Z536,Z536⟩,(R u90 Z1415 90),(R u106 Z2372 106),Z3427⟩,⟨(R u71 Z729 71),Z1570,(R Z2645 u123 123),Z3689⟩,⟨Z975,Z1768,Z2906,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3934,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u21 (R u6 Z1060 6) 21),Z1821,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z399 65),Z4017,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R (R Z2191 u41 41) u59 59),Z3291⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,Z1483,Z2427,Z3509⟩,⟨(R u65 Z821 65),Z1611,Z2681,Z3792⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R u71 Z1142 71),Z1905,Z3194⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z4038,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R Z1371 u123 123),Z2240,Z3319⟩,⟨⟨Z633,Z4154,Z633,Z633⟩,Z1517,(R u114 Z2568 114),Z3591⟩,⟨Z898,Z1637,Z2793,Z3863⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3976,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1186,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z513,Z4074,Z513,Z513⟩,(R u90 Z1403 90),(R (R Z2327 u101 101) u105 105),Z3380⟩,⟨(R u7 Z697 7),Z1547,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3645⟩,⟨Z939,(R u106 Z1730 106),Z2878,Z3885⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3996,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1258 121),Z2028,Z3269⟩,⟨⟨Z549,(R Z4094 u112 112),Z549,Z549⟩,Z1419,Z2383,Z3436⟩,⟨Z745,Z1575,Z2653,Z3721⟩,⟨Z981,Z1774,Z2910,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3919,(R u1 Z6 1),(R u1 Z6 1)⟩,Z998,Z1783,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4003,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1301 90),(R Z2059 u112 112),Z3274⟩,⟨⟨Z564,Z4101,Z564,Z564⟩,(R u21 Z1430 21),Z2390,Z3446⟩,⟨Z758,Z1582,Z2664,Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3941,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1099 70),Z1837,(R u121 Z3137 121)⟩,⟨⟨Z421,Z4023,Z421,Z421⟩,(R (R Z1345 u25 25) u59 59),Z2214,Z3299⟩,⟨⟨Z612,(R Z4132 u112 112),Z612,Z612⟩,Z1496,Z2446,Z3522⟩,⟨Z845,Z1618,(R u114 Z2686 114),Z3829⟩⟩,⟨⟨⟨Z190,Z3961,Z190,Z190⟩,(R u71 Z1156 71),(R u70 Z1946 70),(R Z3205 u122 122)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,Z1380,(R u37 Z2278 37),Z3327⟩,⟨⟨(R u70 Z667 70),Z4163,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,(R u114 Z2577 114),Z3614⟩,⟨Z907,(R u37 (R u1 Z1653 1) 37),Z2837,Z3874⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3981,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1204,(R u71 Z2002 71),Z3257⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,Z1408,Z2333,Z3390⟩,⟨(R u71 Z714 71),Z1555,Z2626,Z3656⟩,⟨Z950,Z1748,(R Z2884 u55 55),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3923 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z1795,(R u58 Z3063 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4009,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1309 90),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3278⟩,⟨⟨(R Z577 u108 108),Z4107,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1475 u85 85),Z2399,Z3469⟩,⟨Z777,Z1587,(R u114 Z2674 114),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1105 u85 85),(R Z1849 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R u106 Z451 106),Z4029,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1353,(R (R Z2222 u105 105) u123 123),Z3308⟩,⟨⟨Z619,Z4138,Z619,Z619⟩,Z1509,Z2460,Z3572⟩,⟨(R u90 Z876 90),Z1623,Z2690,Z3849⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3967,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1170,(R u70 Z1951 70),(R Z3210 u122 122)⟩,⟨⟨Z493,Z4064,Z493,Z493⟩,Z1384,Z2305,Z3337⟩,⟨⟨(R u70 Z674 70),Z4167,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1534,(R u114 Z2586 114),Z3618⟩,⟨Z924,(R (R Z1687 u101 101) u105 105),Z2841,Z3878⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3987,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1214,Z2011,(R Z3262 u123 123)⟩,⟨⟨Z533,Z4086,Z533,Z533⟩,(R u90 Z1412 90),(R u106 Z2362 106),Z3422⟩,⟨(R u71 Z723 71),Z1566,(R Z2641 u123 123),Z3663⟩,⟨Z959,Z1754,Z2902,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u53 (R u21 Z1022 21) 53),Z1804,(R Z3077 u59 59)⟩,⟨⟨(R u1 Z370 1),Z4013,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u90 Z1319 90) u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3282⟩,⟨⟨Z583,Z4112,Z583,Z583⟩,(R Z1479 u85 85),Z2422,Z3500⟩,⟨Z792,Z1607,Z2678,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3951,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u21 (R u7 Z1122 7) 21),(R u53 (R u37 Z1866 37) 53),Z3186⟩,⟨⟨(R u90 Z459 90),Z4034,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1360,Z2231,(R Z3316 u112 112)⟩,⟨⟨(R Z628 u69 69),(R Z4144 u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1513 90),(R u121 (R u114 Z2523 114) 121),Z3578⟩,⟨(R u114 Z884 114),Z1634,(R u114 Z2790 114),Z3860⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3973,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1178,(R u7 Z1965 7),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z507,(R Z4069 u112 112),Z507,Z507⟩,Z1394,(R (R Z2323 u101 101) u105 105),Z3373⟩,⟨Z682,Z1538,(R (R u114 Z2592 114) u122 122),Z3633⟩,⟨Z931,(R u114 Z1722 114),(R Z2856 u117 117),Z3882⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3991,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 (R u90 Z1252 90) 121),Z2022,Z3266⟩,⟨⟨Z537,Z4090,Z537,Z537⟩,(R u90 Z1416 90),(R u106 Z2374 106),Z3432⟩,⟨(R u71 Z730 71),Z1571,(R Z2646 u123 123),Z3716⟩,⟨Z976,Z1769,Z2907,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3935,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),Z1823,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z405 65),Z4018,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1330,(R (R Z2193 u41 41) u59 59),Z3292⟩,⟨⟨(R Z601 u5 5),Z4128,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1484,(R Z2430 u112 112),Z3510⟩,⟨(R u65 Z826 65),Z1612,Z2682,Z3823⟩⟩,⟨⟨⟨Z161,Z3955,Z161,Z161⟩,(R u71 Z1144 71),(R u37 (R u6 Z1909 6) 37),Z3198⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R Z1372 u123 123),Z2241,Z3320⟩,⟨⟨(R u6 Z641 6),Z4155,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1518 90),(R u114 Z2570 114),Z3596⟩,⟨Z900,Z1638,Z2794,Z3864⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3977,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1187,(R u7 Z1976 7),Z3239⟩,⟨⟨Z516,Z4075,Z516,Z516⟩,(R u90 Z1404 90),(R (R Z2328 u101 101) u105 105),Z3382⟩,⟨(R u7 Z703 7),Z1549,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3647⟩,⟨Z942,(R u114 Z1731 114),(R (R Z2880 u54 54) u55 55),Z3886⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3997,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1260 121),Z2033,Z3270⟩,⟨⟨Z550,Z4096,Z550,Z550⟩,Z1420,Z2385,Z3437⟩,⟨Z746,Z1576,Z2654,Z3722⟩,⟨Z984,Z1775,Z2911,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3920,(R u1 Z7 1),(R u1 Z7 1)⟩,Z999,Z1786,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4004,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u90 Z1303 90),(R Z2061 u112 112),Z3275⟩,⟨⟨Z567,Z4103,Z567,Z567⟩,(R u21 Z1442 21),Z2392,Z3460⟩,⟨Z760,Z1583,Z2665,Z3758⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3942,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),(R Z1846 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z422,(R Z4024 u112 112),Z422,Z422⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3301⟩,⟨⟨Z613,Z4134,Z613,Z613⟩,Z1497,Z2456,Z3545⟩,⟨(R (R Z870 u26 26) u50 50),Z1619,(R u114 Z2687 114),Z3830⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3962,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1158 u85 85),(R u70 Z1947 70),(R Z3206 u122 122)⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,Z1381,(R u37 Z2285 37),Z3328⟩,⟨⟨(R u70 Z668 70),Z4164,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1525 90),(R u114 Z2579 114),Z3615⟩,⟨Z913,(R u65 Z1670 65),Z2838,Z3875⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3982,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1207,(R u71 Z2003 71),(R Z3258 u123 123)⟩,⟨⟨Z526,Z4081,Z526,Z526⟩,Z1409,Z2345,Z3405⟩,⟨(R u71 Z717 71),Z1561,Z2627,Z3658⟩,⟨Z951,Z1749,(R Z2885 u54 54),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3924 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,Z1797,(R u58 Z3065 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4010,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1312 90),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3279⟩,⟨⟨(R Z578 u108 108),Z4109,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1476 u85 85),Z2419,Z3472⟩,⟨(R Z787 u112 112),Z1595,(R u114 Z2675 114),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,(R Z1850 u108 108),(R Z3155 u117 117)⟩,⟨⟨(R u90 Z453 90),Z4030,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1354,Z2228,(R Z3313 u112 112)⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,Z1510,Z2461,Z3574⟩,⟨(R u114 Z878 114),Z1626,Z2691,Z3854⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3968,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1172,(R Z1952 u101 101),Z3211⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,Z1385,Z2306,Z3339⟩,⟨(R u70 Z676 70),Z1535,(R (R u114 Z2588 114) u122 122),Z3619⟩,⟨Z926,Z1693,Z2849,Z3879⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3988,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 (R u90 Z1246 90) 121),Z2016,(R Z3263 u123 123)⟩,⟨⟨Z534,Z4087,Z534,Z534⟩,(R u90 Z1413 90),Z2363,Z3424⟩,⟨(R u71 Z726 71),Z1567,(R Z2642 u123 123),Z3665⟩,⟨Z972,Z1760,Z2903,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1025 u5 5) 21),Z1806,Z3096⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4014,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R u90 Z1320 90) u122 122),Z2170,Z3283⟩,⟨⟨Z590,Z4123,Z590,Z590⟩,(R Z1480 u85 85),Z2424,Z3501⟩,⟨(R u21 (R u1 Z798 1) 21),Z1609,Z2679,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u21 (R u7 Z1124 7) 21),(R u53 (R u37 Z1869 37) 53),Z3187⟩,⟨⟨(R u106 Z460 106),Z4035,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1369,Z2232,Z3317⟩,⟨⟨(R Z630 u69 69),(R Z4145 u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u90 Z1514 90),(R u121 Z2528 121),Z3579⟩,⟨(R u114 (R u90 Z886 90) 114),Z1635,(R u114 Z2791 114),Z3861⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3974,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1181,(R u7 Z1967 7),(R (R Z3235 u55 55) u61 61)⟩,⟨⟨Z510,Z4071,Z510,Z510⟩,Z1395,(R (R Z2324 u101 101) u105 105),Z3375⟩,⟨(R u7 Z691 7),Z1539,(R (R u114 Z2593 114) u122 122),Z3641⟩,⟨Z933,(R u106 Z1724 106),(R Z2858 u117 117),Z3883⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3992,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1255 121),Z2023,Z3267⟩,⟨⟨Z544,Z4092,Z544,Z544⟩,(R u90 Z1417 90),(R Z2379 u112 112),Z3433⟩,⟨(R u71 Z732 71),Z1572,Z2647,Z3718⟩,⟨Z977,Z1772,Z2908,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3936,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),Z1824,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z408 65),Z4019,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1339,(R (R Z2194 u41 41) u59 59),Z3294⟩,⟨⟨(R Z602 u5 5),Z4129,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1485,(R Z2432 u112 112),Z3512⟩,⟨(R u65 Z832 65),Z1613,Z2683,Z3826⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,(R u71 Z1146 71),(R u37 (R u6 Z1912 6) 37),Z3199⟩,⟨⟨Z475,(R Z4040 u112 112),Z475,Z475⟩,(R Z1373 u123 123),Z2242,Z3321⟩,⟨⟨(R u6 Z648 6),Z4156,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1519 90),(R u114 Z2571 114),Z3602⟩,⟨Z902,Z1639,(R u114 Z2796 114),Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3978,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1193,(R u71 Z1991 71),Z3240⟩,⟨⟨Z519,Z4076,Z519,Z519⟩,(R u90 Z1405 90),Z2329,Z3384⟩,⟨(R u7 Z704 7),Z1550,(R (R Z2618 u49 49) u59 59),Z3651⟩,⟨Z945,(R u114 (R u106 Z1733 106) 114),(R (R Z2881 u54 54) u55 55),Z3895⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3998,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1261 121),Z2035,Z3271⟩,⟨⟨Z551,Z4098,Z551,Z551⟩,Z1421,Z2386,Z3439⟩,⟨Z749,Z1578,Z2655,Z3724⟩,⟨Z986,Z1777,(R u121 Z2939 121),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,Z1789,(R u58 (R (R (R Z2972 u26 26) u42 42) u50 50) 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4007,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u90 Z1306 90),(R Z2063 u112 112),Z3276⟩,⟨⟨Z574,Z4104,Z574,Z574⟩,(R (R Z1451 u25 25) u61 61),Z2394,Z3463⟩,⟨Z763,Z1584,Z2666,Z3760⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u70 Z1102 70),(R Z1847 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z4026,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R Z1347 u59 59),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3303⟩,⟨⟨Z616,Z4136,Z616,Z616⟩,(R Z1502 u26 26),Z2458,Z3546⟩,⟨(R u90 Z873 90),Z1620,(R u114 Z2688 114),Z3831⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3963 u112 112),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,(R u70 Z1949 70),(R Z3207 u122 122)⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,Z1382,(R u37 Z2291 37),Z3333⟩,⟨⟨(R u70 Z670 70),Z4165,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1526 90),(R u114 Z2580 114),Z3616⟩,⟨Z916,(R u65 Z1676 65),Z2839,Z3876⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3985,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1210,(R u71 Z2004 71),(R Z3259 u123 123)⟩,⟨⟨Z527,(R Z4082 u112 112),Z527,Z527⟩,Z1410,(R u106 Z2360 106),Z3412⟩,⟨(R u71 Z720 71),Z1564,Z2630,Z3660⟩,⟨Z956,Z1751,Z2890,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u53 (R u21 Z1013 21) 53),Z1798,(R u58 Z3066 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4011,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u90 Z1317 90) u122 122),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3280⟩,⟨⟨(R Z579 u108 108),Z4110,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1477,Z2420,Z3488⟩,⟨(R Z789 u112 112),Z1601,(R u114 Z2676 114),Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1116 7),(R Z1851 u108 108),Z3158⟩,⟨⟨(R u106 Z454 106),Z4031,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1356,Z2229,(R Z3314 u112 112)⟩,⟨⟨Z625,(R Z4141 u112 112),Z625,Z625⟩,Z1511,(R u121 (R u114 Z2516 114) 121),Z3575⟩,⟨(R u114 (R u90 Z880 90) 114),Z1628,Z2693,Z3858⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3971,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1174,Z1958,(R (R (R Z3232 u55 55) u59 59) u61 61)⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,Z1392,Z2312,Z3341⟩,⟨(R u70 Z677 70),Z1536,(R (R u114 Z2589 114) u122 122),Z3620⟩,⟨Z928,(R (R Z1718 u42 42) u50 50),Z2850,Z3880⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3989,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 (R u90 Z1249 90) 121),Z2017,Z3264⟩,⟨⟨Z535,Z4088,Z535,Z535⟩,(R u90 Z1414 90),Z2365,Z3425⟩,⟨(R u71 Z727 71),Z1569,(R Z2644 u123 123),Z3670⟩,⟨Z974,Z1763,Z2904,Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z1057,Z1820,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z396 65),Z4015,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 Z1321 90) u122 122),Z2179,Z3284⟩,⟨⟨Z596,(R Z4124 u112 112),Z596,Z596⟩,Z1481,Z2425,Z3508⟩,⟨(R u21 (R u1 Z804 1) 21),Z1610,Z2680,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3953,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1127 7),(R u37 (R Z1874 u5 5) 37),Z3188⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z4036,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R Z1370 u123 123),Z2233,Z3318⟩,⟨⟨(R Z632 u69 69),(R Z4146 u112 112),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1516,(R u121 Z2529 121),Z3589⟩,⟨(R u114 (R u90 Z889 90) 114),Z1636,(R u114 Z2792 114),Z3862⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3975,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1184,(R u37 (R u7 Z1971 7) 37),(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R u90 Z1402 90),(R Z2325 u105 105),Z3376⟩,⟨(R u7 Z694 7),Z1541,Z2594,Z3642⟩,⟨Z937,(R u114 (R u106 Z1727 106) 114),Z2859,Z3884⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3995,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1257 121),Z2025,Z3268⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,Z1418,Z2382,Z3434⟩,⟨Z739,Z1573,Z2652,Z3719⟩,⟨Z978,Z1773,Z2909,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3937,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1095 70),Z1825,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u65 Z411 65),Z4020,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1343 u25 25),(R Z2195 u59 59),Z3295⟩,⟨⟨Z607,Z4130,Z607,Z607⟩,Z1490,(R Z2433 u112 112),Z3514⟩,⟨(R u65 Z834 65),Z1614,(R u114 Z2684 114),Z3827⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,(R u71 Z1153 71),(R u6 Z1923 6),Z3200⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R Z1374 u123 123),Z2243,Z3322⟩,⟨⟨(R u70 Z661 70),Z4157,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1520 90),(R u114 Z2573 114),Z3610⟩,⟨Z903,(R u1 Z1644 1),(R u114 Z2797 114),Z3868⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3979,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1198,(R u71 Z1993 71),Z3241⟩,⟨⟨Z521,Z4077,Z521,Z521⟩,Z1406,Z2331,Z3385⟩,⟨(R u7 Z706 7),Z1552,(R (R Z2619 u55 55) u59 59),Z3652⟩,⟨Z947,(R u114 (R u106 Z1736 106) 114),(R (R Z2882 u54 54) u55 55),Z3896⟩⟩,⟨⟨⟨Z315,(R Z3999 u112 112),Z315,Z315⟩,(R u90 Z1297 90),Z2043,Z3272⟩,⟨⟨Z552,Z4099,Z552,Z552⟩,Z1426,Z2388,Z3441⟩,⟨Z751,Z1579,Z2656,Z3733⟩,⟨Z990,Z1778,(R u121 Z2941 121),Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1541740 ok1541740)
