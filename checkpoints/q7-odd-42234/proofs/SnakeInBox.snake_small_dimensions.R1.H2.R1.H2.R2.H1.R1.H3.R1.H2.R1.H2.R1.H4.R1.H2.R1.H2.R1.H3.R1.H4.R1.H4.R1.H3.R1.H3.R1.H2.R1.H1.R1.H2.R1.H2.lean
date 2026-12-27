import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2437894 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 113812943986883) (lf 57731273498665)) (node (node (lf 139273) (lf 11274616849) (lf 139273) (lf 139273)) (lf 3959840803) (lf 8707854109071898132676) (lf 139104396091621)) (node (node (lf 120407060603027) (lf 119858847760436) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 5973286937) (lf 132507057660081)) (node (node (lf 55528088969251) (lf 139652607492186) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866551) (lf 17114587343) (lf 572024230804963390))) (node (node (node (lf 1220741) (lf 14630821978) (lf 1220741) (lf 1220741)) (lf 7315365933) (lf 3837319124235667931144) (lf 132506789404901)) (node (node (lf 86321931657363) (lf 15033171985) (lf 86321931657363) (lf 86321931657363)) (lf 4353710855362368126998) (lf 16040845519) (lf 69826572574767)) (node (node (lf 14832345243) (lf 128655075131446) (lf 14832345243) (lf 14832345243)) (lf 35738221977629) (lf 122060489179290) (lf 1007699)) (node (node (lf 8412490009117514285188) (lf 131957099724906) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 292768064666533920) (lf 123709890896033) (lf 141304359002305))) (node (node (node (lf 6198790635083801870468) (lf 11274616839) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 8560262142083443769540) (lf 4501501009324950700106)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 3825655861) (lf 8265082710607389065360) (lf 140203773485287)) (node (node (lf 14966595743) (lf 12885590080) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 123709890977997) (lf 7919697976)) (node (lf 127005338427555) (lf 141300197728433) (lf 468429893160960036) (lf 3350935))) (node (node (node (lf 1679533) (lf 15033171975) (lf 1679533) (lf 1679533)) (lf 97318524526761) (lf 129207314768067) (lf 68726792478797)) (node (node (lf 119307280507017) (lf 105564391079976) (lf 119307280507017) (lf 119307280507017)) (lf 101717107974297) (lf 14967054487) (lf 4169459615997977296944)) (node (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705591) (lf 69825364451359) (lf 68727664902236)) (node (lf 101716705222823) (lf 1613893) (lf 4353927054535982596134) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 1187973) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 127007486189767) (lf 7047274569)) (node (node (lf 1187977) (lf 12214255633) (lf 1187977) (lf 1187977)) (lf 270246767524986916) (lf 7449747535) (lf 139104396091565)) (node (node (lf 120409073901723) (lf 128654940913716) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 14564270233) (lf 141303419117745)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 436900847076180048) (lf 141304358887647))) (node (node (node (lf 188423) (lf 15301910628) (lf 188423) (lf 188423)) (lf 15906218155) (lf 119310502125765) (lf 132506789404841)) (node (node (lf 702645114753925252) (lf 15435874321) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015777091751) (lf 101553901283135817486237712) (lf 69826438291535)) (node (node (lf 12684861589) (lf 105565599039546) (lf 12684861589) (lf 12684861589)) (lf 95507501207548606221221916) (lf 51133398294605) (lf 549504032302579762)) (node (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 8302034753247350751392) (lf 141304224686305))) (node (node (node (lf 368657) (lf 12214255623) (lf 368657) (lf 368657)) (lf 12819243183) (lf 8560262142083443769480) (lf 131407411765419)) (node (node (lf 6715326495144419672198) (lf 10201235480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953542185) (lf 6107603027) (lf 140203773485231)) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 139103053766813) (lf 8523849851)) (node (lf 8486285992611741450374) (lf 7121298999747529801888) (lf 15638241477) (lf 3195149))) (node (node (node (lf 647185) (lf 15435874311) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 5436448837) (lf 68727060930605)) (node (node (lf 119309428007061) (lf 123156577386536) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703145) (lf 14899937430) (lf 132507192107217)) (node (node (lf 7084274890716363292816) (lf 15301640276) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216672799) (lf 140202833862875) (lf 17249050861)) (node (lf 128105521160359) (lf 97926681079912863791333380) (lf 131407277777095) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 12080685108) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 15503777987) (lf 62129454227529)) (node (node (lf 10134659219) (lf 12885426193) (lf 10134659219) (lf 10134659219)) (lf 12416622757) (lf 14027448519) (lf 9298240007368015970476)) (node (node (lf 981886983952629915) (lf 102266795671606) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 122610379350219) (lf 9445818464107209818288)) (node (node (lf 125905424130211) (lf 128658162139236) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751483038) (lf 123710025212121) (lf 140754603065566))) (node (node (node (lf 1237127) (lf 15704563818) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 114912455614601) (lf 128108474212521)) (node (node (lf 1237015) (lf 16107044881) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 132505178595533) (lf 140203907735787)) (node (node (lf 1302559) (lf 123157785346106) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 68725718605853) (lf 16913301684)) (node (lf 88859811084653856798556166) (lf 141300197744825) (lf 9445746396616225063072) (lf 1157564759124345056))) (node (node (node (lf 1286289) (lf 12885426183) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 120410416455883) (lf 129758144315562)) (node (node (lf 3246771085906328846344) (lf 126454038577176) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 3825639465) (lf 48933972369429) (lf 9372026984762366017710)) (node (node (lf 1318945) (lf 139650862661696) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 1008927827197264028) (lf 8523833451)) (node (lf 26940786663461) (lf 9445602264933327044768) (lf 15906676901) (lf 3211535))) (node (node (node (lf 1695889) (lf 16107044871) (lf 1695889) (lf 1695889)) (lf 132504104607917) (lf 14832738507) (lf 139104396091627)) (node (node (lf 7969822186296669536392) (lf 131952670539816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845495992488) (lf 1777753) (lf 132507192074417)) (node (node (lf 2617548835) (lf 16912449620) (lf 2617548835) (lf 2617548835)) (lf 140200686117051) (lf 15101321375) (lf 141304224522429)) (node (lf 128104984289445) (lf 125907840344261) (lf 1071984270166769830) (lf 3211601)))) (node (node (node (node (lf 172037) (lf 12885991488) (lf 172037) (lf 172037)) (lf 837765199746654370) (lf 44535120453701) (lf 7584161865)) (node (node (lf 1220629) (lf 688145) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 14966972619) (lf 62129856929895)) (node (node (lf 6241361941) (lf 119858981978166) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 122060556427466) (lf 974947)) (node (node (lf 99517413531813) (lf 128658296356966) (lf 99517413531813) (lf 99517413531813)) (lf 35738356228129) (lf 141302345490593) (lf 1153061708313116862))) (node (node (node (lf 79790579942186610048679940) (lf 17046741118) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 114912455598217) (lf 1049465172316979368)) (node (node (lf 10268893331) (lf 17046683665) (lf 10268893331) (lf 10268893331)) (lf 104465886920854) (lf 123709085556937) (lf 132507192058063)) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 68725987057693) (lf 8523800679)) (node (lf 100617059377319) (lf 106115557171377) (lf 7181459523) (lf 1157563658807279808))) (node (node (node (lf 1417349) (lf 688135) (lf 1417349) (lf 1417349)) (lf 8781505959783715651750) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 88520954929301) (lf 139648178307096) (lf 88520954929301) (lf 88520954929301)) (lf 4362543129) (lf 414379549934632980) (lf 9372022478413690945710)) (node (node (lf 123705863954589) (lf 125357748158536) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956091) (lf 1826911) (lf 8255266875)) (node (lf 97318121824421) (lf 13356277955) (lf 1892455) (lf 3326223))) (node (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 8855301943827497320592) (lf 15906513101) (lf 130307900350669)) (node (node (lf 87421711769747) (lf 102266661453876) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 5973385241) (lf 132507057856721)) (node (node (lf 11476967587) (lf 126458467762266) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 17114587355) (lf 1153060608667254972)) (node (lf 6789194545579406164104) (lf 1026932878448541828) (lf 1908841) (lf 3318163))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 13490512067) (lf 7584161895)) (node (node (lf 270353) (lf 11275477032) (lf 270353) (lf 270353)) (lf 3959840787) (lf 1695823) (lf 132507057823949)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 12691792317210304249880) (lf 141303419314385)) (node (node (lf 55528894275619) (lf 125359358771296) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 17114587295) (lf 572024230268092478))) (node (node (node (lf 1351813) (lf 15033171973) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 3837319128084159971336) (lf 128108608659657)) (node (node (lf 99516071190675) (lf 15033573472) (lf 99516071190675) (lf 99516071190675)) (lf 4353683833214512447510) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 10805813397) (lf 131953610063926) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 1810525) (lf 1007667)) (node (node (lf 8412526037914533249156) (lf 138554169589866) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 292768064398032928) (lf 141302345474209) (lf 141304358904033))) (node (node (node (lf 7379382255801213173892) (lf 11275395112) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 7969930299079227113608) (lf 131407546245323)) (node (node (lf 10671546515) (lf 102264782405656) (lf 10671546515) (lf 10671546515)) (lf 4362543159) (lf 8855378520966094717072) (lf 131407411994831)) (node (node (lf 10671579287) (lf 119859653066816) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 139103322218715) (lf 7919566904)) (node (lf 127005875298467) (lf 141300197728417) (lf 486445941139210276) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 15033491552) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751783085) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 119309428007063) (lf 109962437656616) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719529) (lf 14564253847) (lf 508967238012370992)) (node (node (lf 123705863938201) (lf 139651399532616) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705583) (lf 12913153249393756454942) (lf 68727664902204)) (node (lf 97318121824393) (lf 55531042021443) (lf 4353900032388126785574) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 10201636888) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 15503794375) (lf 7047274537)) (node (node (lf 1319057) (lf 12215001142) (lf 1319057) (lf 1319057)) (lf 270246767524986900) (lf 6375989319) (lf 9298240007368016167116)) (node (node (lf 120409073868947) (lf 131953475846196) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 123709622395033) (lf 9445818464107210014928)) (node (node (lf 88255274378863047984037892) (lf 138553498501216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7084410014100092207262) (lf 436900847076180000) (lf 141304358887615))) (node (node (node (lf 319495) (lf 15435874309) (lf 319495) (lf 319495)) (lf 11879686309) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 810731505810817156) (lf 15436226662) (lf 810731505810817156) (lf 810731505810817156)) (lf 105015777091735) (lf 101553901350691461298487312) (lf 69826438291503)) (node (node (lf 14832345237) (lf 109963645616186) (lf 14832345237) (lf 14832345237)) (lf 95509714830349899919622172) (lf 68725718605909) (lf 2072805)) (node (node (lf 56628540153895) (lf 139654889193596) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744829) (lf 9445746397716005191840) (lf 141304224686273))) (node (node (node (lf 630801) (lf 12214919222) (lf 630801) (lf 630801)) (lf 16040468655) (lf 8560262142083443753096) (lf 130857723322570)) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 5704933443) (lf 140203773452495)) (node (node (lf 14966579351) (lf 128655746220096) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697964) (lf 139103322218701) (lf 8389615723)) (node (lf 8486322024707362447494) (lf 9445602264933595545776) (lf 15638241445) (lf 3244301))) (node (node (node (lf 9961593105864873607174) (lf 15436144742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 6241755205) (lf 68726792429645)) (node (node (lf 6789122479188201341064) (lf 125355600674856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 14497136790) (lf 132507192107185)) (node (node (lf 8264866511433774596240) (lf 15435874388) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405495) (lf 123710025195679) (lf 17249050845)) (node (lf 128104447402121) (lf 112713432342723) (lf 131407143297191) (lf 3342661)))) (node (node (node (node (lf 1597603) (lf 12214255621) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 15503843527) (lf 62129454227497)) (node (node (lf 10403094675) (lf 12886089792) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 981886983952621714) (lf 105565330604086) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026805) (lf 122610379350171) (lf 9445818464106941382832)) (node (node (lf 99517413499043) (lf 131956697071716) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588483047582) (lf 123710025212065) (lf 140754603065534))) (node (node (node (lf 1368199) (lf 16107217008) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 128107668906183) (lf 132506789159081)) (node (node (lf 30238247673875) (lf 16107315312) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168982) (lf 123709085573321) (lf 132507192090831)) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 53332555767885) (lf 1040503)) (node (lf 96218610196643) (lf 106115691323553) (lf 6913040483) (lf 1157564759124345024))) (node (node (node (lf 1417361) (lf 12886007872) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 129206509478091) (lf 130857655943338)) (node (node (lf 3246879176145877778452) (lf 128653061865496) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3825639449) (lf 51133264076821) (lf 8855513644349823500462)) (node (node (lf 53328528777241) (lf 13422461000) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808193998979228) (lf 1135030266232520860) (lf 8523833435)) (node (lf 2066251531580122365960) (lf 9445602263833815416992) (lf 130307497435301) (lf 3244303))) (node (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (lf 132504104607913) (lf 15906480331) (lf 132507057873101)) (node (node (lf 7969822190145161576584) (lf 138549740404776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845495992472) (lf 6510288981) (lf 141303419363537)) (node (node (lf 3422871587) (lf 17046683732) (lf 3422871587) (lf 3422871587)) (lf 106115691372719) (lf 140202833862863) (lf 16980484317)) (node (lf 128105521160357) (lf 918844288368394372) (lf 127558852591782) (lf 3178841)))) (node (node (node (node (lf 303109) (lf 13422862408) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 48933703852103) (lf 7584161833)) (node (node (lf 46731190542357) (lf 1187924) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 16040714443) (lf 69826572574827)) (node (node (lf 10805813403) (lf 123157516910646) (lf 10805813403) (lf 10805813403)) (lf 68723570860077) (lf 999920078253801626) (lf 974931)) (node (node (lf 125905692598437) (lf 131956831289446) (lf 125905692598437) (lf 125905692598437)) (lf 35738222010401) (lf 141302345474265) (lf 140203706269886))) (node (node (node (lf 79791760533807327459983364) (lf 1187975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 128107668906181) (lf 1080992019110232232)) (node (node (lf 100615985504407) (lf 17046839422) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 10805829787) (lf 138550948364346) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 68725718556749) (lf 8523800631)) (node (lf 127005338443943) (lf 106115557171361) (lf 1876069) (lf 3162371))) (node (node (node (lf 1679493) (lf 1106004) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 120410416439491) (lf 68726792478821)) (node (node (lf 101715094462613) (lf 98967321215016) (lf 101715094462613) (lf 101715094462613)) (lf 3825541145) (lf 396363501956268052) (lf 1974385)) (node (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956087) (lf 69825498701915) (lf 8255135803)) (node (lf 101716168335525) (lf 13624713411) (lf 61029942616103) (lf 3277089))) (node (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 14832738501) (lf 130307900350637)) (node (node (lf 102815008792731) (lf 105565196386356) (lf 102815008792731) (lf 102815008792731)) (lf 4501284810151336230954) (lf 6510288969) (lf 132507057856689)) (node (node (lf 11476983971) (lf 128657491050586) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 14967070879) (lf 2089087)) (node (lf 8560118009301034123428) (lf 1026932878649892996) (lf 62129454243941) (lf 3342687))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 127007083520195) (lf 62129454243913)) (node (node (lf 401425) (lf 12080021521) (lf 401425) (lf 401425)) (lf 1482805) (lf 5436465223) (lf 132507057823917)) (node (node (lf 102815008776339) (lf 125356405981236) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 15101272265) (lf 141303419314353)) (node (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 1843297) (lf 572022031244836926))) (node (node (node (lf 1613957) (lf 15033475168) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 3837319128084159954952) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 15301640209) (lf 99516339626131) (lf 99516339626131)) (lf 4353710855362368028694) (lf 1712209) (lf 69826438324303)) (node (node (lf 12684894365) (lf 138550679928886) (lf 12684894365) (lf 12684894365)) (lf 68723570810925) (lf 53332555817045) (lf 811059)) (node (node (lf 8412526040113556504708) (lf 139653681234026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421881) (lf 141302345441441) (lf 141304358904001))) (node (node (node (lf 7379454313395251101828) (lf 12080021511) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702699) (lf 8560226109437932765320) (lf 131407546245291)) (node (node (lf 12282159251) (lf 105563317338136) (lf 12282159251) (lf 12282159251)) (lf 3825655849) (lf 8855446076609906966672) (lf 131407411994799)) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 123709890977949) (lf 64878166081592)) (node (lf 127005875364007) (lf 141300197695649) (lf 15906709733) (lf 3326217))) (node (node (node (lf 253969) (lf 15301640199) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 1053955576194228418) (lf 68727060930661)) (node (node (lf 88520954912905) (lf 11274977320) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719513) (lf 14966907031) (lf 508966138500743216)) (node (node (lf 123708011454621) (lf 14630469716) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705567) (lf 15101321435) (lf 68727664771132)) (node (lf 128104984289447) (lf 55531042054213) (lf 4353927054535982366758) (lf 3277117)))) (node (node (node (node (lf 1597575) (lf 11274616837) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 13893165251) (lf 57731273269289)) (node (node (lf 1450129) (lf 12482723857) (lf 1450129) (lf 1450129)) (lf 252230719546621972) (lf 7449862223) (lf 9298240007368016167084)) (node (node (lf 837756402579759250) (lf 138550545711156) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 123159866572952) (lf 9445818464107210014896)) (node (node (lf 95119098552483) (lf 139653010145376) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751548590) (lf 436900846807679008) (lf 141304358756543))) (node (node (node (lf 581639) (lf 15436128358) (lf 581639) (lf 581639)) (lf 12685025453) (lf 119311039013063) (lf 132506789388489)) (node (node (lf 810733704834072708) (lf 15704342545) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107859607) (lf 114912858317001) (lf 110620845065368920025317422)) (node (node (lf 14832607389) (lf 12482936890) (lf 14832607389) (lf 14832607389)) (lf 106115557187765) (lf 51133398294557) (lf 2072757)) (node (lf 56628540137507) (lf 106115691389105) (lf 9445746397716005126304) (lf 141304224555201))) (node (node (node (lf 630813) (lf 12482723847) (lf 630813) (lf 630813)) (lf 11745452199) (lf 1663051) (lf 130857723322538)) (node (node (lf 31338296188949) (lf 123155503644696) (lf 31338296188949) (lf 31338296188949)) (lf 4362543157) (lf 6107586627) (lf 140203773452463)) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697948) (lf 139103322218653) (lf 8389615707)) (node (lf 8486322024707295297670) (lf 9445602264933595545760) (lf 128108474179749) (lf 3260685))) (node (node (node (lf 1302673) (lf 15704342535) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 14027432139) (lf 68726792429613)) (node (node (lf 7969714099905612644488) (lf 126455112319016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 122060287819926) (lf 141303419363561)) (node (node (lf 8265006124671624773776) (lf 15704342612) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 15101321423) (lf 17249050813)) (node (lf 101716705222821) (lf 125907571876035) (lf 130857454854342) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 12214902838) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 8486430125394151096454) (lf 7047258185)) (node (node (lf 10403111059) (lf 13422362641) (lf 10403111059) (lf 10403111059)) (lf 12685058213) (lf 16040730831) (lf 9298240007367613317292)) (node (node (lf 1286173) (lf 109963377180726) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 121510733373595) (lf 9445818463007429755056)) (node (node (lf 125905692565667) (lf 138553766936676) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 141302345490641) (lf 140754602934462))) (node (node (node (lf 1630343) (lf 16912523388) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 128106595147913) (lf 1080992019110461640)) (node (node (lf 87421443301523) (lf 16912449553) (lf 87421443301523) (lf 87421443301523)) (lf 101167352037526) (lf 132505178595529) (lf 132507192090799)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 68725987057749) (lf 974951)) (node (lf 100616656707747) (lf 141300197744817) (lf 7181475939) (lf 1157564759124213952))) (node (node (node (lf 1679505) (lf 13422362631) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 120410282221763) (lf 1941613)) (node (node (lf 3246879172297385738248) (lf 131951596797976) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35737953443865) (lf 48933972254741) (lf 9372026984762365821102)) (node (node (lf 53330676293657) (lf 119860189937736) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 1135028616763637916) (lf 8523833403)) (node (lf 3837174991453258285064) (lf 1597507) (lf 15369543845) (lf 3260687))) (node (node (node (lf 1433735) (lf 16912449543) (lf 1433735) (lf 1433735)) (lf 7084346957107568115856) (lf 14027432133) (lf 132507057873069)) (node (node (lf 7969822190145161560200) (lf 139649252048936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 833265998702641304) (lf 53332287332377) (lf 132507191877809)) (node (node (lf 6644097059) (lf 123159932829786) (lf 6644097059) (lf 6644097059)) (lf 106115691372703) (lf 140202833862815) (lf 16980484285)) (node (lf 128105521225897) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3277145)))) (node (node (node (node (lf 565253) (lf 688133) (lf 565253) (lf 565253)) (lf 1053944579064430763) (lf 48933703852101) (lf 62129453998121)) (node (node (lf 46732801155093) (lf 14630469649) (lf 46732801155093) (lf 46732801155093)) (lf 34638441930791) (lf 14966972615) (lf 69826572574823)) (node (node (lf 10537361557) (lf 125356540198966) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 122060556427418) (lf 974899)) (node (node (lf 125906229469349) (lf 138553901154406) (lf 125906229469349) (lf 125906229469349)) (lf 2398355985748246003744) (lf 123709890961569) (lf 141304359002353))) (node (node (node (lf 79791760605864921497911300) (lf 10200743943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 128106595131529) (lf 1080992018976014504)) (node (node (lf 10671562903) (lf 92369177608216) (lf 10671562903) (lf 10671562903)) (lf 35737953558581) (lf 132506252353741) (lf 140203907735759)) (node (node (lf 10805829783) (lf 139650460008506) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 68725718556701) (lf 7986798647)) (node (lf 127005875314855) (lf 141300197728441) (lf 486445941139456068) (lf 3187075))) (node (node (node (lf 1417373) (lf 14630469639) (lf 1417373) (lf 1417373)) (lf 62126769446953) (lf 129206509461699) (lf 59930565189709)) (node (node (lf 119307280507029) (lf 100066832859176) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719541) (lf 414377900465750036) (lf 508967238281003088)) (node (node (lf 123705863954585) (lf 128656283091016) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 69825498701903) (lf 2072701)) (node (lf 92919941079177) (lf 13624729795) (lf 61029808365607) (lf 3178789))) (node (node (node (lf 1695919) (lf 10200743953) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 15906480325) (lf 139104127639757)) (node (node (lf 120407194837147) (lf 109963242962996) (lf 120407194837147) (lf 120407194837147)) (lf 4501284810151336230938) (lf 53332287234073) (lf 141303419347153)) (node (node (lf 93469629776035) (lf 131956025983066) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309487) (lf 140202699612367) (lf 572024230805094494)) (node (lf 8560081976655523119240) (lf 1630279) (lf 7047274597) (lf 3285391))))) (node (node (node (node (node (lf 1597573) (lf 1106053) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 13893181639) (lf 62129454243881)) (node (node (lf 663569) (lf 12080783412) (lf 663569) (lf 663569)) (lf 33538930286613) (lf 6376005711) (lf 139104396091597)) (node (node (lf 120407194820755) (lf 126455917625396) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 15101272217) (lf 132506789224625)) (node (node (lf 55528894308389) (lf 128657893703776) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 53332690051105) (lf 4686022498755334094910))) (node (node (node (lf 73735) (lf 15301640197) (lf 73735) (lf 73735)) (lf 12684992683) (lf 114912455614661) (lf 132506789404873)) (node (node (lf 99516339658901) (lf 15302008932) (lf 99516339658901) (lf 99516339658901)) (lf 4353710854812276670486) (lf 62128917192777) (lf 69826438324271)) (node (node (lf 14832378013) (lf 139650191573046) (lf 14832378013) (lf 14832378013)) (lf 68723570810909) (lf 68725987057755) (lf 679987)) (node (node (lf 8412526040113757855876) (lf 138554572243056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421873) (lf 9445746397716005191888) (lf 141304358772929))) (node (node (node (lf 237585) (lf 12080701492) (lf 237585) (lf 237585)) (lf 11879702695) (lf 8560262138234951729288) (lf 130307900137643)) (node (node (lf 12282224791) (lf 109961363914776) (lf 12282224791) (lf 12282224791)) (lf 3825655833) (lf 8855446076609906933904) (lf 140203773485263)) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 139103053766861) (lf 6980042808)) (node (lf 6715398561535624495238) (lf 141300197630113) (lf 130307766132933) (lf 3178765))) (node (node (node (lf 385041) (lf 15301927012) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 1053962173398221003) (lf 68727060930637)) (node (node (lf 119307280490633) (lf 119858042454056) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 14899937478) (lf 141303419363565)) (node (node (lf 123708011454617) (lf 15033172052) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672815) (lf 123710025195727) (lf 68726725247036)) (node (lf 101716168335497) (lf 55531042086981) (lf 4353927053985891008550) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 11275378728) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 127007486173379) (lf 7584161893)) (node (node (lf 1712273) (lf 12483436602) (lf 1712273) (lf 1712273)) (lf 12685090997) (lf 14027448523) (lf 8855504637150434525356)) (node (node (lf 981871590655615122) (lf 139650057355316) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155389082) (lf 1794139) (lf 8892402629997261095088)) (node (node (lf 99517145063587) (lf 126459138850916) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588751548574) (lf 436899747296051232) (lf 140203773386943))) (node (node (node (lf 1122439) (lf 15704342533) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 128107132035271) (lf 132506789388457)) (node (node (lf 810733705035423876) (lf 15704662122) (lf 810733705035423876) (lf 810733705035423876)) (lf 105015642742935) (lf 123709085573325) (lf 132507192090855)) (node (node (lf 8117414157133615939732) (lf 119859250413626) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187757) (lf 68725718605901) (lf 1876149)) (node (lf 88858040197222780681601030) (lf 106115691389089) (lf 9445746397715736690848) (lf 141303419248833))) (node (node (node (lf 9887797121271134814212) (lf 12483354682) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 113813212455107) (lf 1071986469458493610)) (node (node (lf 48930482233365) (lf 125354526933016) (lf 48930482233365) (lf 48930482233365)) (lf 31339638497305) (lf 6107586579) (lf 9372026984762366017742)) (node (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401632412) (lf 1135030266232520908) (lf 8389615675)) (node (lf 1384489) (lf 9445602264933595480224) (lf 15906676933) (lf 3162383))) (node (node (node (lf 1433745) (lf 15704580202) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 13758980293) (lf 132507057873125)) (node (node (lf 7969822190145161576596) (lf 128654135607336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 14899789974) (lf 132507192074449)) (node (node (lf 8265006124671624741008) (lf 16107044948) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405471) (lf 17114603743) (lf 141304224653533)) (node (lf 97318121808009) (lf 125907840311491) (lf 130857454854310) (lf 3178833)))) (node (node (node (node (lf 73733) (lf 12483338298) (lf 73733) (lf 73733)) (lf 129205167022243) (lf 1646665) (lf 7047258153)) (node (node (lf 84672462880915) (lf 13422960712) (lf 84672462880915) (lf 84672462880915)) (lf 12148056213) (lf 13893198023) (lf 1957999)) (node (node (lf 4093878293) (lf 12214501430) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 122610245001371) (lf 1007735)) (node (node (lf 125906229436579) (lf 139653278580836) (lf 125906229436579) (lf 125906229436579)) (lf 1581121) (lf 123710025113761) (lf 1153061708313116862))) (node (node (node (lf 1122313) (lf 17046683653) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 128107132035269) (lf 1080992019110461608)) (node (node (lf 100615582834835) (lf 16912621692) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 132506252353743) (lf 140203907735783)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 68725987057741) (lf 974903)) (node (lf 127004935774371) (lf 141300197744801) (lf 7181492323) (lf 1157564758318907584))) (node (node (node (lf 1286277) (lf 13422878792) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 129206375243971) (lf 62129722712165)) (node (node (lf 3246879176145877778440) (lf 138548666662936) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4362543145) (lf 414379549934633028) (lf 9372026984762097385646)) (node (node (lf 87045020344130017658339344) (lf 123158724870216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244535) (lf 1135030266232406172) (lf 8255266907)) (node (lf 3837174995301750308872) (lf 4765294659) (lf 1062977070777794724) (lf 3293455))) (node (node (node (lf 1695879) (lf 16912539772) (lf 1695879) (lf 1695879)) (lf 8855234388183685070992) (lf 14832771277) (lf 139104127639781)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (lf 864792845361676440) (lf 5973385289) (lf 141303419347177)) (node (node (lf 11208532131) (lf 125358956118106) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 14967070927) (lf 16980353213)) (node (lf 128104984289417) (lf 1026930679425286276) (lf 130857387475110) (lf 3277149)))) (node (node (node (node (lf 1122437) (lf 1089620) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 3837319128084159971396) (lf 7047028777)) (node (node (lf 46732801187861) (lf 14630920282) (lf 46732801187861) (lf 46732801187861)) (lf 4353710855362368127014) (lf 16040714439) (lf 69826572574799)) (node (node (lf 12684861595) (lf 126456051843126) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 120960977551514) (lf 1007715)) (node (node (lf 6641602578041397330052) (lf 139653412798566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 292768064666533936) (lf 141302345474257) (lf 141304359002337))) (node (node (node (lf 110512261243017) (lf 10201653272) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 128107668971721) (lf 1925227)) (node (node (lf 12282175639) (lf 98966247473176) (lf 12282175639) (lf 12282175639)) (lf 31339772813353) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 12819112095) (lf 109964048269376) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 105180088500219139439820828) (lf 7919698008)) (node (lf 100617059360931) (lf 106115557105825) (lf 486445941139456036) (lf 3219847))) (node (node (node (lf 1679517) (lf 14630838362) (lf 1679517) (lf 1679517)) (lf 91882494582086001678942224) (lf 129207314800843) (lf 59930565189677)) (node (node (lf 101715631349911) (lf 102265856147496) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974313) (lf 414379549934518292) (lf 508967238281003056)) (node (node (lf 123708011454623) (lf 131954818023496) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956063) (lf 69825364451407) (lf 68726792364093)) (node (lf 128104447402149) (lf 111063963566275) (lf 4353927054535982596166) (lf 3162407))) (node (node (node (lf 927837191354318982) (lf 10201735192) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 15906611405) (lf 139104127639725)) (node (node (lf 102814874558611) (lf 12080283700) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 6510288921) (lf 141303419347121)) (node (node (lf 1351717) (lf 138553095848026) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 140202699612319) (lf 572024230805094462)) (node (lf 8560118005452542083208) (lf 12027628456416746422278) (lf 57731273498697) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p2437894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfa539c58100fd29c6199830894df09cc1e84a6d862a1d92535c57708be1482534c6b70f25299e20884ee94cb06f415a4a6386e227a2530c55b0f01297e2ac84e894bb0b741594a5b8a0a296625f85ae94af15ec2774a5584e60f4a529c4610a4129461398200949f1adc3c84a4d868a018a525c2df05692926174819d03f5291e2bc84ee948b149c3b24a438b6617023f0c8010fc1290635b85f4947f102c2f94a3d85ba28da51dc6b70e2528e63d385050ade16ba51bc34307a528d61f285c0946716cc2df4a318eae132439449d7893e275a517c6cd093e01fa516c2170ca528a635c807e942f1abc32949d98e661dfa4ebc25700fd272e4ec89870e961d444c5898d13ae285c4e58790942f27644c3875712ea1d444c688631146285c1c189d70e96262c4e58792940f11cc28f49d793b2261c3a5898b0ea226344eb878f10c6228c3ab8975142e09441838333128a1afc4c486cd140e26124ebc9d713b2261c3a8898d0eae25d44518863145228b44ff4a2993ae27644c3875712ea28a4516c49b0a31281e4ec89870e96262c19c8a07120528a64ec89870ea226343a5898b0f2a1e844a28a290f3a26244eb875712ea14744ec89870e96262c19c8903059a1d444c6875712ea228c431810900fe1b34515c9c7130928a64ec89870eae25d44518863060e0c24128810900fd2886103830a93ff0e141c1807e93af27644c3874b13161d5c4ba8547114620942a480630676218c4ff83070612081c08489d693ff27644c3875712ea228c3a8898d10c60dc41c283810706251403f891b142e1d2c4c5872b13fe260a50ec6bd140b1e743c849ff8e96262c3a8898d0e2e27fc3ce89f3131127fe3a8898d0f221af44c4874b13161c5c50e49d793ae01fa4ecca21131628144c689ff13b2192410a8217041e228c4318825144e01fc24b845d093213bc00a879b0f2202e41b884530122025417f816f0ed604bc0314a27870a160c3cd4a059442262c4ec89ff042a085c10788a310c620943a98a0512ea118422f8459002a01fc031810b0a922892510c9d913fe085410b820f1146218c41287490e9a26344ba846108be116400a807f00c628840858385025a0c22512c3091447053428e4a2193b227fc10a82171146218c41287490e9a26344ba8461142e005450dc10b0a39284e1b78308941b06ac14f49d993fe085410788a310c6209450689d9131a1d243a9898b12ea0424081807f13de018c3258547094214624ecca0d13fe085410788a310c620944ec898b0e9a25d40848103142e280c031851913fb11fc32549d993fe283418289d914261e4a4ecc9d913fe27f432289cb0ef127664ff8a0d060a228c4318a1b1406051c4ec4a1b9146209409089ef0c9528364fe88a310c6283429089750ea61d344c68a1b1315287e16189c694370c241c28a030f22284e3b4864a941b27f44ff8215041e1c5c50689750ea61d344c6898b1426192c33b86711306262450d838106e2246c4a28a1d8e5a240c15e89be943727f41844a138f1e0c22506c8a310c6209428f8a17131a1d244c58a0d0a92018a4fec9ff042a228c4318303142626344fe898b0e9a25d42908a178afe15f403f49fd942626344ff82ff0e2e0ccc19c89451206285c4c4872b13fa260a50cc2cd0e81285e3ce87c78d621e4a000c00103121f1a509c9ff0606083c45188250e921d4c4c58975067a018c506c5470a3d282e2a3806293ff27fc18688631146282c4c68a131406194c32689ff104a28344c5874d12ea117c03f8a1587060c3a509ca0b131a27fc1c2830e941b0cf44f74a0b93fe228c41287491316282c1868a058e92262c19e8a04941719444f7833d061927fe4518863104a282c08f89ff02122824501898d0e9228144c589ef0ca128263268653046a11cc03149ff9416047c451882512ea28243a689fe9417228c43188251426042408183071416193432989ef08be262c03f87491419284e38b89750ea61d344c6898b060e282c1c083710c9a246c4a286710cee0b0c4c489bf1305284628484ea941f094c0be4a0d87062632505c1451146218c412825700fe1b1c24d898d0ca21d243a9898b12ea040c4f74a0992ea1d344c58753131a0ccc19c89451206193435886c113122614503c717059a180c3a04a05914620943a48753131625d419d845900c5280e36486c700fd28063e887bf809e1efc3e449ff93de262a4fec2cd137d1eee3dd800093f7118432849f980021f1e02787bb10061f1a4fbc60f0b7d27d6114830693e70b0c4df49f189e21cfa4f7c67f0cfa018a4f6c45f13d715f428c49e9865a0c224f3c6030e7d279639d83610efd278e33289e186461d8a4efc40b09cd272e396890312ce1e844e582cd1289277620089db88b60f7a4ebc7510eae26344ba857d13ae126c2908519060a27663b5879493af1e443cd876b060a14724eac7d100d5274607b89d093a70b0c3a049d18132025a4e7c3db0c95273617380f293971e7c3ce8989138e261439589830c1e26fc3a3873709e213dc27c891b12ae233420589c9817e13aa4e3c603138b1cd43a049c3881627060de85f2937f183c3a049bd920e180c48549bb859a244a4dcc913136f0b5c46e49b592d6180c4b749b39362244c16688f693630b0416188fa935f26bc4c78603132526be2fe860f133526b6086800300c5) (q (ReplayFast.packedGroup 6 0x2f5e27989e697a705542c54bd184f61ca25e7c18705112f2612e839e977f2b4444545918a46226c45d8565113e13245e488870b222efc4498bcf11160b045e8887f0e66122427b889717a61d025eac6710db12f4e04780890bf2112420584e511562c4c3058882979f148c5e7887f17a313e45a94bcf811602245e6c0bf05ca03ca5e2c08b01120aec1698bc4977f1ccc2b2889f113613242c88523059a2efa5e5c69b0c9622ba5e4c72d17752f1e27c8744977f2efc047808b01121d043a185f909ee225c224844b09ca0f84076809909b92f1643f8bc3817e03ca5e0c4f916912efe3a184f910fd2ef60288809017e03140544a3d811a022c51e4bbb80aa01442ab85650aa92ee6045808905760b645dbc0f310fd2ed638987150d6e1a0445585fd114d2ece047808d0d6219c43884bb184ba1b7a5d7c3e509ad2eb632d85be97571a6c3be4ba98b6a2e9e32b85be96bf023404482bb058e2d7a5d2c60f0e8d2e8e0e185f69743070c2f94b9f899213625cec52509b12e6e23285209733023404485f90c2e080c4414b978d46177a5cac53509b12e4e13f82a097231cd42fe873e971f023404481bd03f12e3635185e097170b6c3a34b8985761d0a5c3c74b17052e161ab82a09707196c3b1465d8b6a19741f385bc970316d432b860f0b792dfe2058444940328040354b7d8ab2162a5bdc08f011a015402986b714761a4c3874b7984f60a825bbc7510d460d6c4ec4b41811a022c16682c11682224a5b7c31307412da639a87448f7b13c43de872d0e56221c4538b6911260b345b788ab16eb1cd42fe874496e706a42f04b71859a09f4189828896df1cb444382cd0e56229c5b785f90c1e22cc5a68a3b811e02343ce8a3a96df1cb444382cd0e8d2db629284d696d718ac2f64b698f7a13c439588a70e5a221c046808916b617e430b85fd110622ac599888b16cf0b0453c4b4d891222ea3dec7bd11352cf6046808b05760b041e4836b11151ef63de88a3115e22dc3a584f1011e0234044807100de14d45a6872f110e2cfc4498b3d11761ccc5ad87430bf20aec16082d11116220c1018b330ba222ac36c86030e1e22ca59ec8af116e1ef44518535169a1cbc4438b3d0e9601c4037806d00aa014c028876506220c644478371060e0c2410d800f0026043c23285790a312d96188876496c70c643b24b6186e20f3a5afc20116bb06f44454b5b8e8e1cfc16682c105a21ccc39a88931116220c45d88ab16b30ddc5abc1bd16592d5632d876096a7027426c4b4d916e22bc453865b0f7a228c29a874b0ec11ef645b84f1115e1ef42828507112e21fc44d8b4d114e16d45a8c65b169f18543eb4b4d8e5e221c169874316971d1c399861911761e8c4594b4985b21d0a3decb3d011e022c2d68559115e22dc3a58b490ade141445d88970e6617e4047808d0c3222cc57587128f771ef43dd4b49967a023c04585ad09e215bc5a3cac711752cf645b805500a2148c44d85570b362cf4282889696832d044454b458c1e22ca59ec8af0e96023c0468b3d0bf218644598715168719543b04b3d915e1d2c59e876096830ddc1e84b3d915e023c04686550cb222cc59e8714967f0c8c3b24b3d89e222bc3ff88a70c421cbc31788ab110e220c39a82d10e892cee04e828a8fff16d432d87d68ff319643b047d787ca16f2356c06b0d5a1f5c3fc87fe96731c7404e8187059e0a3259bc65b0b790d361ed846f07f10d2e1a6805d06952cd63a48764954f12f45534b3385c62cc60de8200949b0d1c5264b2f8d7607042f74b2d85c60ac2595c1650a9a16aa577c41315dd2ca623f80630a9a1a4a593c47b07e52c9600984110bda17cc35d81c6964711ec1fc4b218d761c4a58fc05300aa023c3498714963b13a421684ee963704f40a483ce941715245054b19881a0f7a3ccc3790d7e1e6258bc6bd096a1c4a58ac3770f292c4e177816701e52c4628585ae961f10242f64b0d8c3e2c2e16b8746961315b42d34b0785ae1d02514c6bb14512c1631385ee960709cc1e54b01880e13aa57fc1b303fd2bf60da82b495f71cd457cc6090e7d2bde3aa878095eb17e439f4af38ada2bc620384ec95df1ae42f64aed8bf21d02575c6970ef92ba6304874095cf13c43a34ae58e6e1d02571c61f0e8d2b860d4829e95bf20bc32d882695bb13c43a14adb8c2e1d0256cc1a90bdd2b5e30d874095ab0d6c14f4ad3897e1abc3854ad18e760d6c3c04acf86b21e02566c6711597150c3bc4ac985a61d0a563c7330e7d2b1639a874289131ccc3a14487890e1222561c2e914dd2b062058448957f0ba452a4abd85d209cc1e44abb8c321d1a3fdc2c714f11f663fd87c180d61f043ec4ab986aa1e02521c82b1486209a354c7390d512ade085830e956b1a0c0314ab38c161d02558c251060d2abe39987808d531aa43be4aad8e661d02555c3230741290e00e801b14852aa63438714954f1a0c38a4a818d0e2a02552c37714b92a8e34e8aa18b66177a54fc5b30bc52a761b582b2953706f42f74a9987020c2254bc581152b1b2c3c84a93881617b2548c1bd14952a3e129807e951b149c2c54a8b87fa177a544c56f0f291226244877c950f15643be4a858a0a13a2541c56509d12a06344806294ff102c27645e78d46179a53ec27f053d29ee2ac878094f31cdc3a14a77829a0e4a53ac781091a) (ReplayFast.packedGroup 6 0xf224ffc6d313fe2ac2346c68515691a2e34580610d1931f616682c112820dac48b4c7b8b661ce434e85e098f306f41584bb18c262ec24f2c9e50efe31de1ac891298eb070c15c438f881217ca1c6c38f00f20e32639c49f0e1d31c61bf89d698df094410d4c6d8a9615340314c6b877a0eac158434980be01841a44c69829a0e42633c73517cd31961ba8c6381760aca630c73d0b6e1ca262fc937062a252a62ec4790981316e2d987d698b316dc2f04c5784fe31561ab829e98a71cf45064a8f80662a3a628c6bf07061e4a627c73d0e51313613486bf0e252ebe2648bae989709f413d8910989301fc4ff85830f29311e0a484ee988b16cc2da89989887061c2df47cf90061f3a620c3db08c930fe3cd879106e21ee261ec38105712d563a58b5498631d243b04c238cb21d2c60ac5230ec12f960aa83a097ab1d544f24a3787ca107a3ffc749167d1dc60288055186222ec3998771146e2f5439f85570bf230c445d87330b22023c046808b0112226c3ff85af0a0a141c44b887f0c12187c5e088ab11062ccc44947ff913630c445d87330ffe22cc2c8859b0f5e13a444980bf18792f562c884f109d202fc43f84f9113528de61888bb0e661644047808b00a2015451b8bd50e8613c42d7855697ab28dc4458591011e022c0288055058e155c43f85070b5d28de445859100a201545f28a371136155c2cd84e70816225c27b8a78946f222c5f28c3111761ffc459805100aa28dc1ad8bd497cb1ffc459805100aa0b0c5eac5570f5e224a51bca370162222c2c884e909e229e251bcc31117622dc2c8806f00da148c51b889307261ed42cd84e90e66222c1618a6d111e1d243b28b3f0622221c60a82a5115602340458089035206ac44182ed03f20a5c07a4a378ffe22cc02880550f5e155a3b8c7710a86228c44d84f3186222ec3ff88b3011a022c5ea888b09120aec16182c11126221c3d58a3697ab1ffc4598591184613a45ea876b011e02343b987bd0d5e1c425eacc3111761dc42a188a311361ccc3ff88b30ed62f945ea4c3d978221fa611c89b186222ec39987ff116602fc43f8c230f562f044494c238ee2150c451889b09e6308a618c7ff11661dc42c88c310a861e745da8a4f1146226c455873517c530c661887ff11661644047808b0f4616bc3c884f10a0a1adc44b8afb115530c602880550aad2f66008809517352f5e43f8b8f817e222a51ec7510efd1ffe3b887ff0a86228c44d8a3d11562d1e39a8bd6947b1ffc5c784f1147a142444b86190e5a2d6c4434a3d8ffe1dac2c88b8f0ffe21fc2788a3d0f7a305c5a647ff91362e3c278859100a2015445b85570b361414283889710fe2f6445586191862221c39788a70ffe22bc60b8b46986318641698746985f004420880c909dd305e360879097b318645c784f117971cd439f4bb78cca1f5a5c7c59117962edc27480bf10fe2e3c455873511362f1627c873e971f2edc2c884e9017e21fc06284e71796202441d840b0822225c00a85010e8e0aec5e282db110e220c0c78b8e976f2f2c2c8888b0e6e2edc45584e70816225c39f84f711352ede4458bb70e6e2f645e5859109ce305c45d87410b22023c045805100aa0b0c2ab88930f4e16ba60bcc17111530a617783c8982f1a741fe8737011a0224404883b0e7e1d0415d82c5058e0b0444d888310fe221c27b80b9112e100c00a818f03f206a42f24bb78e6e2f2c04580890e820aec1638bb697b32f2c3b885910a86228c5ec889a982b01b441d8c13819202541844bd989e62f8c3a387330e6e13a445d888b182602fc60b4bcb8c322f6c44b47718b22023c045805100aa227c60a85510aaa16bc3d48c290f5a1dc43b788b31176224c3a98733185e1dfc03880550d3a2f2c4558c3108c5293e3ce8a4e97ab023c046806f00e22f645ea8714987717ec39c8aa297971a5c5e54c39836e17ba61bc5010e7d30d6280874697c30d541ac8be098671a744ec4bdb811e02242fc860317b61122617c355185d30c620884e6985f01b40288359111e0c24087809509d130b630c8c2b89ee1cfa614c79f0b5d309e3d485ae984b156c3be4c1580a2015460a85550b36302e2788505112e141c43f8a3d1846302c3a34c23947a2d32610c3590efd307e3168714983b16d42df47d38fa601aa60dc6190e7d2be657c88aa98330d543c34a3d85b20b1c1698893111628f44434c1790fe0b644494c1580a201542a84c138e6e30244454bb5811e02342fc8bb498231a5c3884c0f8d461df2606c3610f012d7e16d8b5f1105302e2fc86090c3222ac51d88b298131e8458a4c078022042c5cd47f98e961fe2602c4f30e85300e16089c6980305fc2df4bff8e9a1d925fec74f16c52fee1618a7894db1d3c5364bf9915e1ac438841d5830e07525fbc6650ec12fd636b864a97e71a642db85de97e3129c27d858897df09ec1444bed89f61d0a5f5c4ff16912fa64558be78bfa1d025ddc18714652d761f084428b23015402885910ade15e42a845919776226c2c88b5d11452f962fc8be389e61cfa5f0c309111d2d7645d873316b92f66047808d0e261dbc3874b5d811a0224279873f0e8617e415d872b114e18542fe8617112e22ac441840b04022f645ae4bdf8c1e1cfa5d5c75117552f7632a85bc97b7102c4554bd9811e022439f87430bf20b1c224850910fd))) (q (q (ReplayFast.packedGroup 6 0x23fc16083c912ce26d439b85f91136207c66b870f097610e266bc89b103e1a340b08cf688730f243878439033633cc0314439840610e42eb4cad8f4a33ac4b74805995a175a3e8ccd712d91f260ec85ee864f14043a143258e920c9c352806b0fa220143e48cfd0649340639788ff19ff0b043a14cfd8cc619840274cfb857633e61778cf7919233d627f874299e705844ff4cf187da0f7a677c5ef0bda32e4655c409080a32aa675c6db078e17e44da86191526254a674c72b12d1339e03f813b0611338e0a3830899c312f42d64cdb8ce619d40314cd5841e0c1a665ccd312a51f3e3e7806a993f0aec3a24a0387960bbc50145398452086a1e3cc83122e1cdc1e389531996320c48b87370a72327a646c5730f2d14e629c8c83122e1cdc1e38953065a0f346698ce112cd14e664189170e6e0f1c4a98c8d12de1ebc66a453782a2163a193c539064e1d92192c7630ec20c9c1928537009d09061218241053d323664189170e6e0f1c4a98c8d19970bbc17488c911fe1404564411982320a2a646cc83122e1cdc1e38953191a339a655cce300fd323664189170e6e32343328cab12d132366468cdb12e61b6c3ae87b119d2320c6658cea99db139c2748413017a01fa675c74910b632c46094ce990b6226c40f86970d3a25ac2f685ef082610440dd81b700fe00542b8815f020a030c0a74c8d9906245c39b83c712a63234673c9710f5a3352671ccdf061133860b38c371191323666d89730eba1b6c3d88ce119c6096c67386251919339e36d8c83122e1cdc1e38cab0c69339609585a899c7336c3ae86db0f62320c48b873710b6304c1e18ab50e813386641885b1136207c34b869d0d3625ac4b6862519ba304c13381e50bee104c208807f18fe0c2410b8cdf820a005266ec32d0e61304e1e485990b4a059c60984e899b7320c48b8737078e254c3d38cd499b31d2c66bc6590ec533564b38cd389f61cfa668c52712c9333e38684790e25333639788fe9997096c36f4c939136207c6494cc982ca0f3a663c7490ec5280e50183ce878f320c48b83c70e6e331615d87409003149c3fc47e990021fa2661c215060d33061608744997f024c08e80ac997b05e40d24cbb807e03aa65cc17b060d32de3a685270ec132d613d8cad040532c61888762995f1b043cd43c79906245c1e3872f11fe29ce1608ae4878f0f1c4b5840b1906245c39b8a73195d328e1e583d1066205040b54a7394e6226c42d83c712d618ac64189170e6e102c40f8cb104ce328a659c6970bd932c6205862b07960f44654832d06620cbc09e80c902d6003c28281a509ce07ec2b681bb00fd29ce1e3896b0816320c48b8a730e6e32be4f884ea94e729cc13383c712d618ac2058c83122e1cdc651cca310b6226c284803f017a112403f849309cd29ce1e3896b1906245c42d889b14e625cc39d8ca3195318ac2058509007e080422481bb09d6139c05e849300fd29ce1e3896b1906245c42d889b0e6e328c315840b0a1200fc10081bb14e61e2427343c79906245c39e8cab078d32563188509007e058464a844a994f226c40f831106660cc4197828912e2018c0bf874907e21d8c64dc6550bad324e188833306620cbc4b880630e9212ec3b186550e29280e64b8308878f0f1c4648c83122e1cf45014a73944e29cc3cd4aa3842e0c1a4ffc309192e0f221e3c96913fe207c284803f01e6056c1e38ca712e232a464189170e7a216c44d8aa312e61e542c089bf18920b0413388ff065a0f2a1e3c509007e03cc64185d910b60f1c1e18c930c6608041018177039a09341834c938a1200fc6498c83122e1cf44b78c9b0f6226fc160872d11fd326e079815b01e2320c48b873d137e0b0447f89e90146326c27449ff9906245c39e8cab13fd32b60bf828899571cbc64f4ca992de09cc31983cb04060804196832f02ee0692653c03f0a12216c44d881f06660f2c1e6826704da058403f8063080e12b422183eb164611f43bc4aa39906245c3a48aa293ff320c48b873d13fe328a609c13d0786304a4ffc9690b66216c40f8509007e02e44ff896f04e618cc101820102fe05dc00a8403088e0f842e04aa38d3a1cf43bf89bf053a31ea4ffc96913fe320c48b873d154625c4652c72d193d2a8e4b985090e7a2a8a4ffcc83122e1cf442d889b13fe1e4c3ca85811892092c35f83cb12de0cb447f82c1137d27fe64189170e7a27fc651c8c914070b1c3a049ff8f4a25bc64189170e7a176442d889b017a142405c89bf058223fc19689e91936139c3cd8407140627fa64dc579193605840874ca18af21e6a64fc8ff193b0b043a04c9b8f4a25bc641891710b6226c2c0807f04ce2ad44df4aa38d3a1d243be855909ce0ff45514c99897e05946404c978276046c0b54c9587e2018a649c03f02ce142c0794c9182360c22647c6650ec532364b486650dbd320e17182b1036a06e454e8c8309e2216c44d881f017e031c06288c900fe005427f840d12ce15b42734c8b881a139a644c45d07bd321e3d784bf0e25321644d881f07a20f243d5831106620cbc4b8876300c6195425d870e99070b8c15881bd12d61cd40da81b9153a216c44d881f179617e44da85fd0c1225a44a9872f11fe2b2446480b7007e319400a807f08020fb425a844499031a3438a4c7f861e0c1c08f8a08956b0aec16088ff065a) (ReplayFast.packedGroup 6 0x32061aa87810ab6320a574c4a109261c4a558c70d092a1c524ffc9d90f0a28f43a9855912da259422f85430a311f464b5896f071e0dc44b9836b122e27fc4b887d1156225a23e8c38f06e225cc1b589170fa232024ffc38f06e227fc4b94a03871e2ba450186291136216c1b7836d15de01fa574c38f14060dc442d889b06da0dbc03f836b122e0d5457486250e5e1f4447f827b1945329639d869715c217ba651c97308261cec57085f295d325bc4b48ae912ce0e3c1b5891710b6226c1b6836f00fe0dc44b98a0312d21cec649c60f10b6226c4df873f058e13c4464856d19d92ba64b7860f071e280c1b5891706e225cc39d885b11360db41b7807f06aa2ba46654b8388be1b0c3254ae98e7610243158cb3147a25b43618a9294070e3c1b5891706e225cc39d885b11360db41b7807f06aa25ac50189690fa232045c18ae912a52e0e3d589710e921ebc4b3873b1705320639d89b50e81280e1c7896b06d6245c1b889730e76216c44d836d06de01fc1aa85fd14061eac3d7897112ce1d246408cca9907259422f8a6b060a194a640c967170712d45c14c49807e11225c1c9d90f021a5c35185590ab625b4203896508be128a501c96b071e0dc44b9836b122e280c4b88ab18bfa1cec6524a03871e0dc44b9896f13ff1a74402c35508731d244ec43c78e921dfa1c7c3c7071e254c21c82730c3225ba21cc38f12a60f1c64189170e6e18544b487d108720bbc19388c8887310e41c78953195a25ac1e3861912de226c42d8a29100a0f440af8141027a056c28684e8900b0e3c4a983c71906245c30a89690e6e18643e8896f0f5e2fb44b3438f871e27fc1338273065a23fc641891704f60cbc44d881f0662018c1888c8108720f1c2fc8ab112d20fc450182c11706127c36a867910092e0e1f885f303c607645c14ab193fe09cc4b7860f078d27fe1c789ff078e17e45018973156225a43078c9312dd2ac6640838f065e226c40f833100c60f1c2fc83f11562102c1f885f303b6079c5c1c5d708f21112558cab1071e0cbc44d881f0662018c64083c70bf212e455ac40b0a0a1102558c9ff07a232041c7833110b6226c2058ca902d6328c09e84ee940727fc640843910b6226c36586cd18910e3e44d885b078e17e421c8c8113fe280c558827312de183c4b4826d04ce0e3a558c2670d9601fc67187949407226c42d8439190227fc1e78ab51706329c5588a02956b1b3455a4ca790b6226c5148b1b0282304e20584ee940727fc44d8a029707226c42d8439190227fc1e683cb04ce2ad41e385f904e625bc307896904da0e3e42d889b103e0e3a55ac6cb00fe05043ca49ff990210e41e385f91136207c4ff831106660cc4197897100c62e0c4b483f1156a304c37986e70bae102c2f981dd08892ad64ff83c70872320418883c1066625c4641891707862ad45c18969065a23fc13d85f90f4e329c4b94c1392de25c418887b10d8233644b64b838c1e25bc3d286af12e625b43a48b8293ff320c48b873718261ebc4b38cfb1136216c6408439145209cc1e4815b13fd326628284e6982732041e3896f0c1e25a421c85f910b6226c40f8c990f4e2ac4609826704da0e3e66b8309060e32ac36a821b036e0e3a655c6450d86085c2eb807f07da337a558c3c7190210e42fc8ab106120c1c65586d5096610241c781e7196b14142244cab990210e442d889b103e1b0c10b807f1956051c0a184ee9827320c42d8c1299330f1c4b7860f12d232d444d885b078e10e4640896f0c1e25a46668c9904ce259c3d086cb0d8225c403f896d06120424400896499af06440ec8cab0be533364b38c83122e0f1c4b7860f12d21f4439b8cf899330f2464c8cb58e561ec264cc6cb0d9a339a642c03f01e932061e385f91136207c4b58c8519320cc41978063136a17f413984bb190225a264ccc851906245c4b5873d078e17e444d881f136a17f4139896907960f3c3e882ef119232646754c859906245c4b58439078e17e444d881f136a17f437389690fa23214188832d06620cbc47f806304f60fc44024c85878e26d43d78c83122e25ac39e85fd12d210e43798273190932562508c94990b320c48b87d112ce0f1c2fc889b103e33e46424c95893e13ba642c3c913fe00fc64a819b040510e61e385f91136207c21c8c8512a632b44b586190c2a25bc4b482730e1a1c4c3468331079e05945778c5c995b18241e34c85878e17e46568273190932b6656832f1136207c198806308720f1c2fc8ccf190b2a4c6424cad878e17e442d889b103e32b41398cef190932b621c83c70bf2320c48b885b1136207c39b8cef07960aec1e785f912d626d42fe8c870e1a25a466b896688730f1c21c827312de32b430c8952995b207c42d83c70bf232b421c83c119e532b621c8273190b26d41e34439878e320c48b87370872254c30c861512de25a43d7896709f634023e8c2c1199910e66418917078e17e444d881f195a25cc21c832d06660cc41de83c3065e23fc4b88ab500c61d246428cf712e625c43a483110bf225bc30789690fa20fc418886790bae17bc0ee8cb499ef17e444d881f12d626d42fe84bb12d21a343874cf589fe2b2221cc439078e207c42d85f919e7226c677c5ef037633ba675ccf512cd10e664189170e6e0f1c4da87af12ce33ec6418917078e25ac2fe89690e5e)) (q (ReplayFast.packedGroup 6 0x132427a4b53817e03ba27ac4f516a5352e1688ada9a93349c3a04d47915221a45004d458c3e25626a1c2d10e81350605f84e89a7f05fc5b84d3d85ca34ee05f82b29a7306ac5c64acf959e251269bc25d05920e7a69ac61f158d34ce24884c09a630d941b18a008b1b021c041858c9a5f16d4394489f913e0034004800b0fbd34b63aa875b130134ae30b8be29a5334a416b82cd11b534a647082d111f5349e69382c505a223da693c8db05822372692c2d10e8521be189886e99d71d543a9892e98ef31dc6754d238b02160c0064d21892612742244d1f86ae0c541cf4d1d842e31fa68dcd1b11ba0b6c4604d1b858e0b1445e4d199242196c48e4d1791d213ec4714d158e7e1ccc39b89269a27051c0874d11932e185c47a4d0f828205aa686c25104aa05f2685c1c10bed342610b8cdb0c99341e66d864a9a0b01f424c865310c60862681c6270bd934063a7874b126d33f624e849907bd33ee01a803109d533e63a6874b12f52e362db8739171933de1ac8361122531de3c08c0d18ed33b66768cf3934a196c4cb4cef828e0432676c9a519be265a59bcc45166d33ae4948ad11221339e423880319bf16d42de4cbf997e268432d8992981b1cec6064cd78dda1bdc3254ccd8e9e1d2449e4ccb999613ec28088cc9997255c27f88c6808b02240224cbf8cb219944c84cbd930613fc4674cad9306149c4bb4cab818a0aca63dc74d0e9e24ba5e7c2230c9929c63ef852710ad21ee02f810c90ef00d401985f690e7192c4318694833f05e40cf486f84fa0b245e7486b88c20f7a431c64b0452194a0cfc225033d217e30187468bcf1ce42f340159066005242dc81f10b5214e40c8852909720544254835906a218a42bc82510bd213e41c8856908f20c442748439036211a41fc811108520ee405883e904320b441d48039052200a3fec80f0ff91f9e40b87e68fbf20843ef486786d629c203fc80900fd1f5640487d4805f007c0174807804632aa022c01f0089010600f80408087007c02140178102005a01cc081007100f6040803c802f009c00b4039804e00e201ec027007901fe403807e801b003403f400b801601fa004c00900fd0056439801490b7216c00a485390a60052425c84b0029218e43b801490bf218c00a485790f60052427c86f0029211e42b80149087211c00a483f907e005241dc86b0029200e43380148ffb210c00a47e7909e00523efc85f00291f5641d801480eb01d400a407380e6005201ac035002900ce0198014805f00bc00a407780ee0052018c03100291f163f387c480d71ff403547cd8ffa1f323e5c8030fbd01ae3ea806a809f1f2c02747cd8f9a013a518c5b51461316e2ff8c5a964b00345924bc785a62f1a617c00d185d2c7e0468b1e8bcf16dc2f34c718bf631ea632c03518e12eee1728c64976b18045dd4b418f3a2ed23ccc7a50f312cae3d68b2a945f0aec5a043ff806a28ba12fc08504bd055e04181568317006c0c541b1805606c20d7c02b035d0fa601683fe807700741f44017802e00ea01cc017007112ae04384aa8953021c254403d802e00f2655c225197931760478c5c97671e745d94b27804a2c9a591c0251645131e04784c6882b00d420a43f7804a0fda022c02f0089130604784c0898b023c26244c3811e130a055c021015502a601080a8815b00840564277811a09da13ac08d04e905a6045816882df022c0b74041805e0102021c02f008505ae045816a93af00d44eb40c9806203220e5c0330395071e01981c687e700941f940af804202ba13cc08d04f1069e01181a682db022c0b641cd806607320e4c03303910fe601283f887eb00941fa43fb804a0fea0d2c0230349068601181a08347008c0d1419f8046067a64bc08b192d32960108cbe988311bc620434d804a0d3264ec18f0332086a649c15505960e82640c12d0aae31f60308352945300fc0794a0388be14624ffc45f0ca11f462568442875f0d543bf438f871e216c44d836d06de01fc50183af0fa209cc51486290e2612442f647d192de0ebc1c7836b122e0dc44b9873b10b6226c1b6836f00fe0d543e8896718fa1cb447f827b058227fc39d83551901320e20985f698fb0e3c1b8897306aa25c43a489d9071e0dc44b983af06d6245c39d835518fa23fc13d82c119032bb46524c7d875e0e3c1b8897306d6245c39d885b11360db41b7807f0e5e324c4b447d192de0ebc1c7836b122e0dc44b9873b10b6226c1b6836f00fe1f444b88c8106aa226c40f877f147a1d4c4b689650d8631f2640c73b1136207c34b869b12da31f44b28753190131f622f864b0ca627bc18285490a3d1f461c7837112e60d543a489d9071e0dc44b9874906d6245c39d885b11360db41b7807f0d2e1a6c64143af8fa225ac501838f06d6245c1b889730e76216c44d836d06de01fc64e8967096e31f465583af0e8613c42b685ae995731f442d889b071e0db41b7807f04e60dac48b837112e61cec65587411136207c2fc85fd15621a344b44c7d871e0dac48b8c7d058e23fc464832d02ce2afa655c331194705941e94c9d92d60e3c1b5891706e225cc39d8ca312e21cac396896911fe17f464e4ca988be192a651c38f06d6245c1b889730e760d543a48ca30efd329e0b083d2994725ac1c7836b122e0dc44b9873b10b6226c1b6836f00fe1a5c3518c8392da) (ReplayFast.packedGroup 6 0x38a600380050006148c28c8a70935b01fc363805b00b21b2c00380051062000c410849b09422054404805706e2205c4d6827f0eb23184713c007000a000c29087df0992216a712c1f9101d388e12582769c43001c00280030a46150c5cf87de9c3f1e7c3c84e1d8a1213a270dc1bb1c33099c12c4e178d9a01fa70ac1b906e60ada120c36704822762709c2150c9930863aa8c209c2313dc40d4e0f8c2e3072706c4e50b5d382e3578d5a9c1320b46ad840b0dd21112703c37714d130760c38c1c9c0b059c1e84df9803e008c6fc4e03904a380625f844a9bff05340a3830a9bfb15cc50e4dfb82a20e826fcc2730405297e291876484bb097400a42d58e76297a12ec25d05a937de02c801f004607fc101824704f137d60d5873d0bc1278e3a489e28dbf1a7436f4df38f2637c62c1858106f201fa6f7c021003e35a26f6c323051537ae41483d7104137a6338864a9bcf126c2904de587ce0f8c4fc4de3828614726f0c0eb1bbf05040b64ddd831230726edc67b0cf2018a3f6c05f00ba1a4a3e0c309044e0c3a392c323059217ee0c385bf0e4a0a22245c381060d10664e5893087d3228c005800910ad060e28e8521025a11c40314001830600021ebc5b30bf61ce434e85df0e921a7439c877d09161064016877f1bb604e42fd85b30cca1b8c3e087ed0b7a122c1eb83e888331a742fd85b30cca1b7420c85bc9bb708fc6384dd986320a2a6ebc5811bab1b2c3cd4dd38f4e2a226e8c1430191373e318803f088d3736005800d0061372e0b380f48d5317e4556455f8abe1aa26e4c50112a5371e35785ee9b8b263c6078990961312dc5844dc3810e020421288949b2312f42d846e584e20f3a334c2710e2114ee0b383cc82331fdc61b853d023214ec2788ac90e8622f469486691a4d14ee4728af70ab20c6413e8bfd0a763644693453b8516134c3a1411986b223841b088dd0a761b942ac836111ba23c408c8d9185a6350445e4d318c1e23aa08cc1190ab20d8446e8d41117a203627c8ac882332104406888102311b96278874305a622f4334c50b0ccd14ee47888e510822204406853a8ccf01146db453f8cca1b9206ac09d01a9046618c87550b0a2ff43b186690cce046429f855f1a61360e0b38d830b5514f661b8d9112de2ff4168827d06320a2c2698d248a771d543be869f0eaa2ff4334853d0a7634c25a9c2e516a537061688dbf8c3e2ab23ecc42b07b20fd22b1c7d90ac52ea60c38ba89b671df45d5869d133130de3aa827d1b6623cc4788c3711c234a41ac83130efe1a5c34d88ef137e23ac33b864d1b7b081417d4c379b661fdc6de88f111c618640228d491b6e30dc45e4dbd9b6623cc3fb88f11b7a1564282872b11d6139c1fe840b187623b26dec8f10eaa1fdc39588eb0c1e35243be8505101e220c34b869d11da102c2fb81c50386139c6ddc5710ada3582371c087010a1b8a6dcc08b011e1dc42d64db583ae061c45245919b6a022c04785910b6136de0b38507179936ce6c88db2972f16dc5cb4db58116023c2d74db3934e0b443a086170e56264a6d8c5430aca16aa294c52909ad36be1898bc89b5b14144ef4dab94da14d447f4669863619a43b14da98d2e10e26d3c90317c623fa16ac2d502aa0e8a6c5c3751b1536964818c0511fd368e2848d409b430f6c23783f49b3f34a43a04d9d8992135a167c27d059e2cea6cdc35915ed3666325876f0a3134de1898d369b2f125c23247db8fb614626cac0b105411f6e0a3851e82af055c03587da9b2707142fb4d9185a22b5a6c7cd4111a134ae0df82b0823309f408c43178c462a4a08cc317023133a604380830b1d1fde3fb8ce905f233344878d2b11fd362e1b98d889a5734ac46d8d291a4e0b6c6c588bf12061e042ac80bf09d2142447e861f17c5363623684c09b170d5469e88be97cb0c545f24d89910e0024006800b107d34ae602890299a314d46684b258a562ff23fbcd2b12e634ac59289668a7f14fc3e687f6964b34ac59288e49b0f002c3fe40d790fa02c406b4b25903e226c1688743155a13fc27d85f90c16186c464895312d62c944b74d8584e21c526c1c52317f935a605f80f09a5733a46b48d2b131935a66748d2b11d20b4447488a3104a2ab43a185f90c16187c30d84f9130a255c4c488cd164b35b45778d77152602f405c8b250d76002c0184d2b8a6a2ff22aec55d1ad133a66748d2a9b03242c34e89069aff242434d890a9afb0f942104d5b8c4e2a4a674cce91ab535c635189869aa3262434d898699d333a46b88d509af705ec10c4d519aa223ca52fc2a10f0202c452f4d7199d235c43aa8d7a9ae335c46bd4c938626324a6bdcd5111e935e64a88357124d35d6189828a9ae330146a88d270e5635c46ba87809aef02fc6b64d7591d60b4c45e84f30ab202fc274850911c635ce30a873e9ae30b4c45e82bb06aa34ea6b7cd6b038613bc2bb8d609adb142420584ea9ad7070c2098d6083af020404281d69ad3121c2c445b98d3a2522265c4cb0b721ca26b3c20d0c99359604f828a99d333a44b84d6382820f3a6b0c00d001200ca674c8e505a233a26afc499188134ae47f88db120624346958d5d8e5624126adc98b11d2352c39589829ab31abc2f64d578d362f526aac9850d3a26226a9c3d909dd35461688c0499d31d0430b8ce89a9f1a745ea4d4d8a4a)))) (q (q (ReplayFast.packedGroup 6 0x2ffa6f5c4c90a5613626b2c27b057a2b8218fc383060d087e18f8289043e0e7a689c6b10f711f7e31485ee80af207c02d881900ae209440a87370fbd326e10a830e9037139422147df857a30122a8c9c71041015e02c8057050a016c2a883530fbe20e42b7881b1016359464d88150e6e344a6cac6cb1c2d326e02d8819102a0164003800500060d541ab87e7060e326c3cd4d658a0e008400f815d017a03b2689c81504f6016c40c82bd000600140038551106a206c4058d950646141c010801f1a251f7e02d8819000600140038551106a0c8c40d880b0a0e205413d82bd0042007c39d835b054202c468945518aa220e40018007000a35942b287df0ea6156402d881915a220526b2c05b103220542a8883906b61cec13d82bd1b2a35926e5c4f70e85359640d880b1a5f141c274480984f60af46ca472184ae0e4a2a8c81b1016141c2b7879f0f221e542a882571a5e202406f80bd0e4216ba404c5071012008400f80ed09da05744eb4d2f902a1cdc40d880b0a0e09ec02d8819057a008400f8d9501e1154602d8819102a015c003800500060d541ab87950f261f9c2b985750ad2154250ac2151429344e6fd80ec86430c846b24cff8f461e425b7c2bd06ae2dba64dc25100fe1b1c10d4c378d3628f25f6c81500b62fec40c4add804a007c3198e0095931e0453a85629037016c40c88150e6e2f0440f47e58e9a2cfa390c49500fd1546689807f06d30944187405b95921c8441c8021000e0014001802300b6204419682990e5e0aec17488290ffa0c9e30b8aac80b7205439088390e76009400f8007000a000c01182c100b61ff41b48829064e17e430d861f0c16175c4198843105a0c5c3748add08950c9e40a8721064e20e21b4c617064f0b0455641378e760da415081370f01016e40a82c10e4220e439d805b0aa2206c1938bed10490c9e390883900b62054160873b15ba154440d82c10e76001c00280030fca0c9c41d4b7f860e093410d45518e76001c00280030aa2005467f8b7f0c5618c46f54b7f804a007c00380050006008c2258447094a102c41083d70d3a180c4148c9b0db91f961778dca8aa30b040038005000618cc6fc82ef0aa220ea3e6c025003e12fc282844a8aa3009400f874319ea13c4701405b902a0b0413d8ac90e4220e439d8007000a000c41a833316fe20ec3e688330f56207c02d85510a861f922a8c4f90ef21cac4148745004a007c0038005000617e430a85fd1c12210a02dc81f000e001400187df0ea61324395882900b61de43388d2f1061016e40f809d09f2015c02d8e210aa11f9667a88248f9b000c0028007106a0b0439d8c3686570cac3e687e496ff2054160872110721cec003800500060bbc5bf8015186f26fc395882896ff2b24199801f000a008c1398df9160607e4314836d03992c0e3d58b029593205439088390e76008400f8007000a000c40b827f06c22dfc41a872d107e2b24160880b1bb237c44128167186e203c1778d9501d530de0018005000e20d439588291592202c41c872d107e0b046ec8df1104a059c3d6873b039e185c61b8745004a008400f8007000a000c27884f71be603b261bc007000a000c41f8c37107137ce42184bf1c1a110a6f8c73b180937660018007000a216a564c007000a000c41a8839000a000c003872d107e207c27c873b15912dfe40b8b7f102a1c846ec8811107237c415d82c71016141c6e54df18e761d0c39d874109e2008400f872f103e20a427c86171016203c0b382ef01e9376641c827f06320b046ec828b17fa001c002800309a6216a6ecc73b0e85372e010801f1b952dfe40b8007000a000c4128b7f107e000c0038005104a2ff429a885a99ff13c467f4b7f8e4220e440b8755102a1cec0108023103e14d45b2829905763012390cb7f1be21c82538c2c118091c860018005000e37cc5bf8721102a1e4c3d387a5002a15e439b88250006001400388350fbe29c43a68e2f1bb238b441f4dd98042008c14c872f05763762717c003000a001c5b288349be71c845bf87a11be52dfe3908815000a000c0038b7f107e1e443d388250e6e38b61608c0510b537664df882896ff0084011879b0f220eac1d882988e432054390837b16fe1e9c6ec4b7f8e6e20941bd807b000e001402d80030b061e543d28015098a2dfc5f1881e86531f343f2832896ff009400f8007000a000c2fc86030c3220b45bf88429c4f0b0439b87449bb315d43ca4ba98c262ea24d6c09d1bb11c8640a87210d7e1b344d680070006001441080150e5e300c41f49ad902a1c8435f86cd049609544d64e2589f220ea4d6c829000e000c00288210e7a26b400a4c4f8e7a0b1456b49ad803e008c4df82bb058a3892390c81500b2001403f86bd0942126c36586c704361c844d68007000a000c41088311c4e313a714c333060d313e00380050006313c3958834989f16dc3a58c4e9c4f001c002800304fe38b41b887e6935b20c40038005000600544d687a70f4220d471487f8935b015c00189ac98c30dc43ca49ad8f2a389c1b8810c8e4301fc3638831000e001400186bd002a20a432b86cb1042016440a821b093612844d6872118c21e52716c007000a000c7164c61800e001400187a1106a1d2c6308e2d84fe09ec3f388111c570cb41834721800e001400187210f2a1e9c3d088350ec2) (q (ReplayFast.packedGroup 6 0x14d43fc4bf9811e023432a865b17f12d86046808b16c136e62b78db89c8f18243a24e4587a20dc41a84e43811a02240de82e704012786045808900de01b403880f305da27846c44e418cf20fbc325849f07bd38fe1b58e3f023a27a271fc72f00ba0dac16e829905620c1c184817b023606840ec83c89c7b09cc3864e3b868e207a71cc2b515ba0aca71bc739147938d610b86509c670cd419b80629a2b183c68a4a0f8c8608cc50789f88faf195c3eb4def8af6041c28e4ab588fe04b403145f5897e189c445840b0a0a2ad47198e351bde0fe41a6847d0bea38dc6b085710b5204f42764e378d7215b425145f58d7617d4123870e9c6b38cc44586270816141425f8ab51bde2c8a719c88b0c4e102c28284bf1bde112418b8aef0be61aec6b0857109da02f40618041036e00ba6f7c0130bda139c2f986bb1a11376e3148dd9837617ba6e6c7a1152e35bc6b085831b770dec3ca4d6f8f4235ae3668d6986f21e4a6b0c88b00160024006884a9a3b1eac5a2c2730e29161e3b2858707412d0625f87af0b6120ee43f800b001a002441d429f84f60af414f418396822d12001c003030534260018dba9a0f000c6e64cfb8006376a66dc0031ad531fe0018d6098db000c6b74b2980063422540c0031a3901d60018074949b000c6834073800601ca018c003006101de00180768067000c0194a0b800633ea01ac003006921de00188768d1b000c3464a09800631b24fcc00318fd27be0018cda938b000c594483980062a02416c003149920a60018a0a80c7000c03148258006282240fc00313dd20462378462901f047c086480b8c36183c3fe819d10050f8e11282188477048c1e74181824e05aa03fc2bb1559015e15d874680030f9c1f18000804b06140c089f880470b8c1b58c7880430ddc00fc2e3056d001e06382b2800b0ddc6e9400380ae001c002800300460094408801f05c220ec27c885a803f008c27880570042007c40f84f900fd00960118025057613c402b8021003e0b4c03fcd691015009601184f100ae0094010801f000e00140018dd909ee13e427988431016209405f80ed00fe20b420584ed0b2e110a03fc07f1052001c00280030046376427c880b00ae13c46f782e70ffa185c4e2402380fe20a402b8007000a000c011823b101e202c17388389c631b14709480f80ae08ec011807f1052001c0028003101e204416f88389c5f1b043c94e2d8f3a1e4a710c6e90b5929063148a9a901f01fc414823b0046015c00380050006203c42982e310731ff4419c6170e8d203e407839704760a1406581cf05ed203e4078007000a000c02b8e21105a06f4011807f10521d1c3a185f90c1e185439988331086102c52088389c4b10542774e2180fe2e444144e17817e350427785090829383618883089c13031c15c4e0787ae00525f6c3cd07921c143d8423b804601fc4148007000a000c11d8ba5002908ee0028003000e38244218e070476008c7068bed00ad381e7038025003e12d420384449c2312dc38540d382aa034a706c4891071382603f882900461212703c0231c0717e43a3455187021e4a242c6150e8d0aa63ce87948477008c03f882900ae1d1c5c88617105a31e440740598a6a1ffa011c2bb00fe20a402b8059003e008c5c8882d090a08ec40781bd03f207fc12485f90c5209e4154873e8477121403f882900ae001c00280030c2e0b5c39f88530e6608ea242c05700fe20a45c8882d0576001c002800318f20acc3fe82db09090aa602b87350e6620b441c837718f101fe02b8007000a000c397883f055201fc15d82d30566121605f880a80ff001c0028003090a005440f805700fe13dc27c8843101635dc2a8407f80fe1d0a700c5191b2b128432541358d8e15f43cd4133826604d43c0407f8552015c39a8733105a20e403f82b9018e36542fb84e50f3501fe39a882d05521ccc41c8dd700ae071403f85831bef031c3cd88318bd613ba154c05705521cd4399882d10720e1c1c4807f1b2a104c2c088198bee205e15784ee8553001c0028003090a0054397883f1062205c40c82cd05522b5c3fe42a980b2380402b801f004637dc15481fc9c03092413c48178046009441885d70caa001c00280030e5620d4397883f00ae0ddc1b58817199a2b1618c87629063001c0028003090a207c397883f00ae17e4418885306ee0dac41c8817023218c4708873e906317e4003800500061cbc50c883e89571e6c3768794890b12ac003800500061cbc41f82cd05a2214c242880e895712ac0038005000620c456288209bf70b946fcc0bf153937ce05f8507150512ae40f8007000a000c2554831800e0014001872b106a1cbc41f8025004618842eb86550cde20c43a58df313c220626f9c0571be61ccc41c87a51c0d37ce0028003000e1cbc41f84850ffa0b4440f80571be61aec35c807f177638943a14df380060014003881f0e8613dc18b884297db0e1c1c4807e95bb094c0e4481583520ae23e6c74f0ec512ae27b84f31086209431687cc847f1e9411f448580ae0b8c3178df8847f0ddc3c9423b86ee20e20b9c23f047505c60b98171051108ee11d839e80b71214255405780ae13c45f64057902a1cdc02b805b10320b0c40a405780ae2044003800500061cbc3a18741103e20a427984f70c1e185c412884310662b744074df18a56) (ReplayFast.packedGroup 6 0x2cf202ac051114e023404486251665014e39b82c50e8101465df818300ae13f443f89c30e6e222c05f805100aa22ec392808b011203cc3de876900de014c15982b50f160e046bd864c95cb05e40d0472580a213f443f807f0e4a1b6c3dc8ae505ca222c39b89c295cb014403f87250db61ee427e887f15ca270c39b8df91115270e0c1807f1386228a572c07100de01b45728d890e4a22dc332888f158b1d3c5624ae580a201fc39286db0f72060c5df873f09fa21fc02a88bb0e6e222c457c0bf15491c964598055117601443d2889303061c945ae47d5842e1932392c72500aa22ec02887a51126060c39a88ab177e18a4572472580aa22ec02887a51126060c27e887f0e4a1cdc39a888b1156390c5df8ae48e4b015445d80510f4a224c5ae818380a213f443f8055117616ec2fc85fd0c1e185c45588b31106390c5bd87a50d62222c44987370fa9014602a88bb00a217e43078183163d014627e887f00aa22ec046808b115e22dc5b080510e4a2d7c1758b048e4b2efc449872515cb2c2c441472589fa21fc1768bbf0e4a0b0c44584fd10fe2e444558a2f837a278605f82b48e4b2efc3a34051916e2d8402a88bb00de01b40388d89145e01444498725110613f443f874716ba13c438b8737171e2782028c055117601c4037806d1b1228bc27e887f00a20b945724051811a022c02980511c8a0f4a457c055117601c4037806d0e5a3624517807f114622bc459889b09e62e925dec1b505612b96572888a9767003c0564b9386ae2e4a51dcb5b1b1122be02a88bb011e0234037806d00e22ecc4578bbd115628ec35b86290e22220c32a872d183a36225dec07f11462ef45e54b1f963e22ca5b0c055117619945fc88b296bf0cb45b04b1f80aa22ec2dd808f011a1c4c3588b1e960b0f4c44783110f9913f627e88ab00fe228c27f8b9089fb01fc45184fd112e2c143158627110622cc16d8ac0960b13f444b8055117601fc4518b5f15261adc5824e6180260fe25f4c27b05452e663d0838a89fb18545f485bb082e2e64730863d00aa22ec27e8b59111513f603f88a309fa1fea730c61516be30d25ccc61500aa22ec5cc87a517d3224c5f0c2d918692e6602a88bb0d6e01fc45184fd011e0234389862911060b6c046808f00aa22ec35b87110caa18545cc8b4f11352e6638c874497130ddc5964b0591662b0627f8ba48ee31adc582405580e201bc03680551b121ccc03f88a319ea21fc3b889c397c6226a3b8c0550ee2224c2dd80530bf2185c44182ef15822e6202ac89b00fe228c27987330e5a22dc29a805500a2155c3b88893011a022c4e1832d171201fc45187330e9201bc036807106aa10e43c086970ab2156c44f851d060a30c45aa86550c9a22ba4e1c07f0e5a22dc45184f30e662f8444589c30e7d2f8603f88a30e9214d43b888930ef60234045806f00da0a6c1ca8be105762d941e44be180fe228c5edc4f309112e265c483c897af13cc5634bbf80fe228c5dec4f311351dc63b889c317792b0656081a4938717e430b85fd0c2a220c45589c3112d2ef63998b5c977316cc2f04b5d8e821cfc2788bb895f30b5c56d4ac1811a022410181770401221e101820102ee06923b8c7710d2e221c459888b0e761f5616187d4947b0f7420a47d58e8217f430a88ab1ab6225a3b8c8871166222c161873b06b601bc036807113b210e43c28a3d18421d4c45b8559115e223c44f87710ce2146428e846102161f5410b864d0d5e2fa2443c88b0e7627ca03fc07f11351376191827b051501fe03f8887011e022c037806d00e213243b8889f0a0e398203fc4dd1582224c73388bb110e01fc28588970b231ccc046808900de01b4038873f0e8617e430486150c3e0aec45588a711062ccc101888b033a0b046c4407f89ba2b044498e671176221c5eb88b701160224037806d00e216443d788b30ee2398c44f852b09b2026407a82ef00fe186c44144dd9582224c5eb88b71cce22ec443808f011601bc036807109e216443d788b30ee213dc2d48e63112e227c5ed852b099201fc047808b011203d4079809909ca2d7426e4ac1910e2ef4285889709e2399c45d873315822be25dece6711761ccc5eb88b7072e1d24443808f0116022402980510ee216a42ac8bbd15a21e0444580bf05c203b41a98ca517c12ef62ac808b011203d40798bbd177d39a6045808900a203d4079809101592b0673388bb0e66221c04780890a0e2ee46e58741112e17e45604e679cce221a152c2c30549399e283808f01161dc42b785a89b731a5c4ec4b4d82f60c3a5a5c6a106ce10e2443c87f09f2221c4538b4b05b2224c5a688bb0e661cfc5c885f916be22aa5a6c7a71b712d2e27c8b4d09f21dc4047808b0b5214142428896910f21fc44384f90ee2023c0458b4b0a0a2d342d44b4b912e21fc4438e6709f22d2c27c8742969b15bc5a64e6789f236e45a64c0b8e9e0c543b1488790fe0b4c397888697af302c3cf87a917ad399623085189817302c2c84c1b8e66306a4e0c6251381398e047808b1cc315942d44bd791762f5c39588a69cbf186461a4bd78e6622cc30789f10f5a224c3078aad17730b0c5dc82d917ad397616987409cb70ae40f482b29cb3042c1864e57819a162a72ac52b0ec1394e32a8c5a9ca319942de4e4f8c221f5a726c5351861392e085851e9c93))) (q (q (ReplayFast.packedGroup 6 0x1e443d282a11b4a3622750c90309e213fc27d84e9117e139c47e80bd080e3622150c355070e0e0c47b88f90e6e26c413f82a10e8602c46d5c4f109d136964868e9d1b561e443d288f713621e8c6d24dab8f221e9447d87a312060e046d588f89d3f17e42f68a9b0812236c30f88fc9d3b1cdc39a88f7120e3a6e20988189d2f26c43a04e8b8d7a1e4266fc5f90bfa39e44834c1987fa1c925b4c6330e292b3601f844295970994388459386f60de46c443bb80a20eec5668acb120e1ccc5b485590b261de43388839121205943518c190799164e0288a090b26327e13883d2959b1d443a98909159a24025b4c3bb16d2014441c877302ca16b438083d296d301441dd8779141209c41e98cdf079616742d08e9513ae139a1ddc0510e56241456589070bfa1ccc3ba882d097a327c0b383a9077e0eec45f87110d2e2da474588f696d323fc27c872b120a17f41638b68993f014441684bd0eea1ddc39589051596241c2fe85ad0b6213c464f871109423a5c15d8b689d2f0f4466f82571b11327e028882d097a1ddc2d6826b1d312b2e028872b120a1ccc56586bb0d7236240af8c9f04e209cc37586f51412236c3bc85ad0b62185c1dc8e8509e2349c3a24c9f95961aec35c8d8902be337c64f88fd0c4e12fc38a87750ee60f3c0a685ac99bf01440af83d307a21ddc416814d19c1327e39589050c2a23fc27b8733193d2b2e395890511fe2b2c31388fd19be195433889090b6a2d3a66fc73311fe2b2c31388fd09ee1cac48283e519be3a5431485f90e221de41d383bf077216b474b85b09d3315b42b88d889d2f13dc3a28d2709c20aca74ac0510ee619a45044cdf80a21be425e882d0ef2148c2a18d9d12012b2e74986550bda1cac48288ff15de356c20888fd07ca18545658cdf12113a4e028870d0e1609c425e8a09105a1de2565c0510ce2192c385846d08c620b45654e91818601ca747c149012d36362478d8c854f0d8413f82a69d1b02d40394e8b98fe0ac2744c7f711f13a1e1eb890a9d0b052c0a682b29d07088c13a459780a2165c0b289ef0e213a060dc8b2c9cff06dc0ff4e7d8186041c04b4e7b838a17ba73cc14d0bde17b473bc49d00ad39d629a8b549ce72a6c47b4a0f80a2118422c81030216018c50780749ce314ac6184e6f8ab22eaa736c7490ef939ae3fc89089cd323e413f88f69ccf11c42324e639266061c46f4e4f8a421464090810c9c8b01742ab4e43927219944994e41812a043271bc0510f2a2e3c3c84e1580a200246834cd199a2259c29589749bbb02e405680f49bb70fdc2404dd19b96148428c812108ee155a6e5c48f08da13126bdc34d0a421464090847b0aad35ce05e84e8859706e415840d3813a0b2c069412382da05bc091803f01e1351e028821513f13416094835298ff06a45dc4c1d870e2f4a607c37b070a253c189893a981b16045fcc6c70f212f4e36487929797095c3694bbf8b022ede20384e6974b0144005800d001220d25cbc447089211d41fc4b8f8292275a5bdc52509e92d7e01f820296b700fc1004b3784aa0152587c0c709d10156028805495ab01442c18d23001600246b0803300620ae2547ccbf0ec114f60e7853c82331dec08c49e5850a2792538c739135928f63998dca8da318fc59b46cf8cbe3772308c739172d154e367807d0da1153e2a7805f0aa514f63bd853c804b18445db401b80360092000c01b00010466142811893cb1dec3fb49ad8ea2303a45dc4ff17a522de2278e40916713dc6b948ab84fa26b20abc08302ad20ae4158d46914f1d544f248a38e661df244dc73b15a9225e39b8a7091271284682488b8b6a393a441c6a31c6d21fe35d8dda8abf1d4c2af48778eaa3032392c6c10bed16461718e1489fb09346bd43ff892e28f21f1c17907c5023e04a8dd0811b01440058009001a2082044c665181501fe028800b001200344294071961e01b2037c0510d960ffc02b85f280db0144004800d001621da02bc051151d01560058c7e80a301c4036806f00a2229c3928d8900aa1cac45b889b059a022202ac89b1126015c441807f114613cc2c8889700e201bc03687251b12015415d82d310fe142473440558e8629e439a888b00aa22aa02bc07100de01b43928d89112601fc451808f011a2d7c27e88b700ae195444d84f316b6349430d8733116622ec3d2871489fb2d7c449807100de01b43928d8905a201fc45184fd1166186c44d8b6189e61d1a27ec08f011a13f43d5871496bf01c4037806d0e4a36241688591112e0144453862d0c4622cc455873515ad2d7616e837705612cf61b08a7c963f0af45f74b058ab22fc251dc3231be11ef62ad85270b11164602888a700fe228c047808d0f7a1cac45b805709f6195451d86190c1222cc45587150e1e1adc45d85910f6928ee02888a700fe228c27d807100de01b43978a3a93870e04158488f817e0b8415a44fd80a2229c32a868109f91ef62fc8051114e01fc451806f00da01c427d87470e4a3624168873f11061cd431288aa8e4b014439788a689fb015c45b418380220432045c5090895015e02888a711361cbc02b808980fe228c02888a709e601c4037806d0e5e362429a8b5b0e8629e42fc871b0e6a222c27a88ab10fe390c6bb88830c3e225a02bc07100de01b46c482cd112601fc451889b0a6a2ff43b3888f0622) (ReplayFast.packedGroup 6 0x2e3e02882b50be62e3c2f74ee18e5e26ba53cc4f113ce252436d875d1dc6267c7728ee10f7229e2772c4f10a0a141c4ad88d10c320b643a34ee389e2279c3998c1b0e86256c16c850911a129e627889e712922fec48f8a790f2a0e241c3808c9dc329e427889e712922fec48f86db0eba160c2bc856f011a25e44c287b90a4e30747704a7989e2279c36d875d14f2141c4b589850f7214d46068ee18ff2266253cc58109e2279c4a486db0eba234416c87470c32256c28287b914f21e5276fc49b1dbb148452385191db7048472049e78e6a279a53cc35509e229e43a389c70c32234448f894912b60e04282893517ca261276cc91f12362d1c4914ed78122032276ac383060e09443cd4ce3829a338a769c5f90c3e186c3058961134e267435b8a929da309540e34ecf8022003c1fc806103493b3676589ab0e9a2602765c7490ea625fa764c9a70e9226a2763c6510c96094410c4ec580a2002c004800d0fcd3b0e12782189d83125c1ee84629d7f004c22e821a9d7b014422c80630a8a03f428e4a3f8c5628fa75dc0c505713ae60c88d0c9d6f1b343cd4eb58b5616b428284c297af17f45eb4e4182863902759c65912113aae0a68eaa9d3f18842f74a3789ee185451b4d4f82060c32073c0e71a9e3a6645f84f911fd39ce2fe89069a9f0a84487873301ce353c3a084f11d6639cc47e84fb0c32182430f89031216241c46d887f1d3139ce75982a1121e1ccc0738d4f0e8217e42788e73120e26f430585fd11b6241401f88ff09e6240c25f844b0b9e3a6412b82490e1d3a666c48e991d3d39ce0288a9313be35b412b814d1ce53ace150890f0e66039c6a7874109e23acc47e8bb701ce0a8448787331a9e1d0475988fd0bf213c42508d211cf200fc483860b11b53ace2fc86190c12242c57789069a9f353c03e84f119be23f420384e71d323abe4818ead89e623fa754c35514f52c0605f8b009b1715b45db4d4f9b1613c46a7814d1d3f05242744d4f8576362402b89e104920aec150890f11ee349c4d8836d11f2353c5ad8e9e966b0c442918b349d471a8c4844b5b8c662d6a6a7c2bb12163a8c74f862b1a9e241a751c201007e3a7e47e8cdf89ee23fa073c2a1121e1ccc1aa873f19be1a5c073890b0c1e3aa2739c0b91a0d039e66f82570542243c399873f0bf21d0c1aa80e71b122bbc3598e97120d039e15d85f9029a05240a284e909de39cc45f850911fa182430a861f120e241446d84110bd60ad447b89b104e608040fd80e703223ab2739c2d9058e23ec1ba88f699bf3abc150890f0e661cfc2fc87431ce6241c4de86090c163a8c47e88db19be12d474f8d8b917e0b6416388fb1b1623da74fc2bb0a1200fc74f89b111ee350405f814d024603ca74fce3d04e60edc10080f30292015a739c0511d5e240c150890f0e661cfc2fc8743152639cc73c85ef0bda23f474f82530826104460d861511ee349c6c4890b120a0b1c0db8149028a1cac45f883f121a025c050868d19be129426084770a3a1ef44804eaf8542243c399873f0bf21d0c757890b1d663ad44838e7315de39e42f78e9f00ae23dc0a482c709d2141c45f4eb58542243c399873f0e863acc757890b0bf22e44304860b120a23f446d84bf0a0a337c2e7844b007e22fc16c88fb04e6321a759c0511d5e242c12b8e991d66241c30488fd0a0a139c5c784e89d67095c74c82bb0d7236240a484e909de141c2f588bf056a3ac616388f69d5f17e436d8619137a23f4549850504ae3a644ef4ead812e20fa755c1450a393aa6482872b1d4f10e44864e9f8bf217bc1ba8e9f00ad39ce4d88e731a513a8e150890f06aa2e44482866f1d2f220c4844da58f5e38f266fc0510542243c399874305761cfc2fc870b0e1e0ed447d89b11a520b6447b826f117e2a6c4838b910c12241447e872b007e1ed4285844b07e2175403181ff02c60abc07942a18542160474e88f705421cdc2c989b10f1e3694486872b120a337c3a04da59d3a23dc39b859313621d046d2890b054205346c4838311f209242c988fb0f1a1e3c2fc870d0caa302a6d2c2a11d3a23dc39b859313621e3c4e38741120e17e473c42a185421cac4828da5120e1cd42fe8ea31d3a23dc2c98e969d47369448382a1143a242c47f8ea30f221e7c5a389029d470a8439589051b4a241c24f8b910fbb13c427347cb8f961f726d2c2a11b4a23ec3d0837b06f21e443658d889b4b0a843958905149e242c3078da51d3a23dc750c73713a53a761c483871b113696150872b120a293c485860f11fe1b2c3c88e9d0f3e2f8c48142a19b4a0e241bb83871b120a843658e9f1d3a23ec39f8ea10e810a866d2837711f60a844858907137a1cd44e3873f1d430b642788d41117d369647b8ea30f221cdc150890b1d4e241c75088fb13622fec6d287409d431e443d3837b06f23624750873f0bf218642f6840911f93a9e39b8603138e1cfc4d887a706f23a82751c7370542242c12b878b1d460dec6c484950d96241c4de873f1d421cdc4e3873f058e13c445f8ea582ce16ba751c7370542242c47d89b1138e2fec3a089071b4b13c430c89df11f90a8615082570d6e1af43c589071b120dec09f838911f623dc4d88da512061cd45fd874109e218242d784bf11f936962c28ea114f10a863c887a30f4a0a847508da5071223dc4d88a789b4b)) (q (ReplayFast.packedGroup 6 0x13e477b8f24900309e415982df05760ae455281e30e6a20042ac8ee111a2252447689850b0215e402a8b3712f209340aa84ff0e6a1e4c77d899d1daa2a341834efb89fe1e747924ee1838a37562c08054900309e415982df05760ae455281e3100207146ea805497cb071466d84ee90031cd4468898510022f9276acf5912692f963ca879b0f721af459b480189fe23b4210c2a91e4909e60f18735018a3c8c4688279130a13fc5f288011dc2252416c81551df60b7c4768ed51e7e1084792cf6113353b562ac857912f2162c2938ed4951b0ce4546899c9df703141588f250b0215e470a824d061e3bec2454f258f2a3cfc2108f249dc3031416e89e9065a0ac464b830719720f2412682230062341c10d8d231eb5200639a8f2317ca09e44c281e311a2031477082bb05b20b6c158894911da1cb47a9899d1a0e16047af88011335113e22784a308ea0f7a7afc7a508421e5a770cbe504f23c8c06281e30e6a3d7c4a482dd05623b843d284210f2e160470a824707960f447b1c34102d53b86791873503c609e4468898509fe3b843a348018f362cdc24f849b1eb63b744cc880112f13d8630d87469ebf1cd47918be504f2261406283971ec23d7c4bc85791e4a1e527afcf2304f21cb439a89351ebe26127b0c735084232844bc89350f261e747afc99d1eb30c545224be58e6a3c8c13c898503c623441aa838106ee1cd44a482d9126a2f9476ac72d1339322e5f2899c84f303142b782790f461e44210c6bf0d7a341a02dc42100b6109213cc7351e46266c0f182790a0a322c797899d1ba629e2645c95b133623441bb89490c322f8213cc279177e1cd4791899b0ade38541c38f2f133a3b544a4879b0d92266432c8c8a9dab0b743d382b1166e1e5a645c7170ec6302c1888ed5126909e639a8f231336078c468895b0a0218647ac8735133615bc06282791ebe23b416f82b1036a322c01842798e6a266c30c81e311a20ddc5f08948845708040ff822b04f13d7e0f1873511a218647aec50117153d6e363879a9eb338541c38f53171623b27a9c2df05953c8e5868f530bee104c2728f229eaf1c5c7aaccd10ec93d4e06282af038a375c6834f518bde07140384f4f845609da7a6c62b0be13c8e7918e1483c702fc0f14f4b89ee1d1a7a2c1c5070e0ac2586c6cb0d9a38520f1cb0d03c63d1417082b5056607140e183890066015c2078de09e931ee43c84f47808a03ca6f0cd2309dd2c3639a8f4505c234ec1c48387011a16041bb8949017e223c0f18d4109de13c4284840d12b600cc0da8b0d11d9078e7a28de105c2003c05b80a3154a0ad4159838900ae3d1c71c8581012e350427785070922127c7a481eb03ba078c14c811f0e5a1e443dc834f1dda1c3a7a3cf45016e0b8415a82b3070e0e247a380569e9303c4075811b02da16943c84f4799b616042774f459bc20b8439a8733133e34ec44780bf038a06f40e18b6d0066028c6bb8097008a05140758c6d072233f60b0811096db1ccc39a899f038a02fc38d841109d613bc4b984f10a0e05344c6805718da33f45b689809bc30b8439a87330e363d144cf8d3b111e02fc0e281c306fe015c6368cdb130225cc6f0884f09d613bc278850719fa26345b6c3e116d9378644782e11a760dfc0e28cdb06d606f405f80a31aee13ac2778097008a141c07f8de09e8b0b841c08d3a9e87243c7a0c72f132d3cfe1c0879a9d7b15ac75e4f3d8d6a3cee134870e998317f46604f39848e09da79bc61f0e893cd61728a9c9e6718a468e4f318a16223c05f8d3b17762bcc02b47cb8e822f8c16082d3130624746f988ce83a31c1437b823683630d0419f80628317147428c810308b2018a0b9c32302e60e7c144821f03a206c43e5818a8bbb1d241ad873b0bba1dfa66ac33b19a93cbe3cf8a889e5b1cd439b891e9e573cac46282c311813cae16c82c712253ca646982d912953c9e3ac8757125d3c9639687b89e470e1c75b4f218c361b72109c21300153c7e36687929e3b070c0da863a8e071c0c2d54f1b86620cbc0314f198c4601c278bc33d0676018a78ac36b05612d263998b488d5b1ccc4ec8a750d593c4e1828ec29e231acc35a80089e1f192c32882510d66361a522c50f18f62912786cf0d11d6182c4c74f0d8bfa185c4764e3b932a185c479405180a238ea55ac0511569000e02880029a1301446844d0780a2341a67dc05119f5336e0288cda98db01446364b2980a22ca2540c051150129360288a4c80170144005400980a20022006c0510019348e0288d228d1b01443464c6580a23192504c051141127e602889f893df01444f749c580a2271241cc051107120b6028882c90530144414404180a20102021c0510085275e02889d680c70144031482580a2209240fc051103d0ca6110832895671cd45594f0b80a20c1c184820f0206018a0c4c5fd031228cc11082889e13189c35c8f07881217c2782c05100aa0024006800b006a17c2781c5b30bfa16f25e1c2e717853c0616689c6975b16d45d64eff8462069277ec05103f228fc0214efb823e043a77cc2e71a753bde3d18a889deb1e4c59b82b89de726a41ad894c9de316ac2d78477098538ce0288e329ddf04b41a74eed846a08cc14c4eeb8a6a1d92774cdf111cd3b9e028881f0c993b8e27384ef0a120322710c6e71c41361e028800d1b0d) (ReplayFast.packedGroup 6 0xfa63998197121e1cd44cf840b12c630d45ab88f505a2187c5c58be505ca0fa261ac41306ea0dcc7ad4b8b8e661cd44cf840b12c6187c0cb890f05a2071466d8bbb07d330d446c40ab8e6626a44b980ab17160fa25d8c963111717e461a43e98e661cd44cf83e9017e031c46c8bb111ea06f41718b57147e0dcc5c789631a0e18942098997111617da5d8c61b17610fa63998735133e3b5447a861b1762236417282b507d234ea5d8c1970e66243c1688c8c97171ccc0cb890f0e6a267c0628ed511ea0b4430d8b8b191a23625c5c0c51daa3b8404b8011001e35dc1728f35177601145c580eb18da33f2055c73312e626a40cb890f0e6a267c5d8898d09e602ac0628ed511ea0b447b040ab8e6625cc39a899f032e02ac6bb89630c321ccc2798197121e1cd44cf8d2311ea3b9616887469a470b945174be1882217da5d8c73313521cd44cf819717622f840554bb192e6243c0628bb11daa236447a82d31a453b860e283731d753b561718a649da70dac1844bb1818a2ec25f2c2b50562031c1b98efb082638525b6c1bd05c618a45b64be1817e2ec66bb82e51b6e29940224b8b856a03144274b6d971e2d5a445c0c71bee222c4d243e996da3c8a12ec2490e21078e6848be4832f1cd439981e304ba23644cf8be1032e13945488ed4832f1ccc12e819717c21cd44cf81e311b21c6c7708b8b109e031475d84eb14ba071468484f112a226344b983e90012051c2bd8097130202645ce43e98ab215dc1f48980971709743998735133e3b8413c88f503c623647698be11716052c399873504ba267c770827911ea3b942b6800d038a0ac42fb85f305ba1a5c6d58df70c4625444d489a5132e195c5d84ee597c21ccc12e8b8b02961cd44cf81e311b23b8413c88f505b6263427f8f6b001a07142f986231dc93dae3998735133e12846ad831713522b044cb4b8b8e661cd412e899f032e3b8413c88f517c215640f188d9057213ac52e81c512a234244c68b8b0bda1284006857b13023d661f48972971723642788b8a9dc31ccc0f1825d17c2053477080570e6a267c0de8197174e17b439988d90ada263427f8b8b11e93b86399825d17c2065c5d387350bee267a5d3c14d0942095c148c009001a213a0cbcbe10e661cd412e899f0386065c548827909ca3bf42fb41978e661cd412e899f03862f8447a8ba7032e104c27282b9056a0534005824f052205f20cbc1c3174217dc2508efd18ea052c70a8dab1a1a065c31e4ba78e66097439a899f1dc2070c5f0871908162e842fb86230c4e12844cb89a91dfa31d40a58e151bee34344d2817f174d3bf6250814d04ae002a770c5f90c3e2e84205896297c31ccc39a825d133e078c7708f590826102c4b18f6b1dfa23d430f825d0e661cd44cf8f590816258c0f188d91dc2104c7af8be112a13bf60e182df1522063c0a48e1504923bf27b5c73303c6097446c8ee10e6a267c7ac84131ebe254416c840b12c61404208884f018a2a447b4cae311e93d6677087330e6a09744cf81e311b23d644a882d909de139c15784f11ecb380c2f94f5984ba1ccc39a899f1dc20dd47ac89a91eca186c0f188d905b632344b94f67818a13ba7b2c25d0e661cd44cf8ee105ba0dd47ac89a906d63d7c1b981e311ea06f454880c5171e17dc3128df7093626947b28077031e3bf40be826d04393d96399899707be0f845c04f5f86ea015c16e83731c2a0ad27aec4131eb7002c6454f599df613ba791c1c3109d3bee1578dab0bed3b86399873504ba267c0f188d904f223d416d8ee10e5e139c2788ee584f234443a34ee184f23b5647a840b1da7258c30f8f5c9d8f3d844d44df78d8a1b0c70a4dab8d721aec70a4b8b8bf22e2a522c7130e1608bc13a425d8e6a09741c480c70b062a9415c8a451bee2522522c25d0712031c15982df05760ae42c181e30e6a29143cd883111a223b44cd896b1a47186c646c4f90e8d20c62c180c71061291612e83890b060aa406382b305be1cd464688ed11e61adc5138ca10f2e237c47387a3062a29144744c8d84ba0e2406385831dee36ac12e83890b061cd47638c8d1a462612763c25d0712160c06382b305be0ae403c8f3f0d6e07241478cb8991b09741c485830e6a32346918934991b1cd412e83890b060aa47698c8d1d8d3b4e65086b70d6226744cc83150e5e2e1c4c74ec78712160c4bc8d238d6e1e6a646c25d1eb20e242c182a9018e0acc15d8ed30e8d227e35b87a50f2d20062308ec684f30b7c63c425d84ba20041c3838104f22a940f1856f113e22ec2778c8b8822104c00480349177070c00586cb1905227e2b7873511a2252449a808d12d60b6427c84ef06aa275c24887350ade387c4ce84e90e6a0c541cf87471dca096c2fc899b0f461c4a12ec801070e0e041aa8279154a078c39a825d11a225244c28935011a0b646458581154a25244c288d105b213fc50e899b09de101c55d895a87d3149445d425d90020e1c13c825d0f161e34036841309dd097613c8aa510020e1c1aa81e3191a292c44f879113ae1b2c35b8de107d2002403f8d870016097441d489f84f22004552838703c615642c085791a460fa4004807f001620ec44f88bb0a4a216a646c0570b022f92546c1c500aa1b2c646480184f20acc16f82bb0572078c4008a8d038a01542b98be4951b1cd446888ed12d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac43cd8791070e0e243d1808d130a149c4f689789c5b1cd40aa8197120e13d447682d10156186c7918949000a38b2791c1970e6a241c69b899d064613d4476861b08420b4438e828b0e8e134c4b54d3782aa065c39a890709ea23b40558c0912923c8c4cd8f4506aa0e0469b89349e8b1cd40aa80ab09ea23b4791899b0c36065c48382d11e5e38b64c28e2d0e8d3c8e15483871e45108639a8421130a05540cb890709ea23b416880ab1e8a26747978c0906aa0e041c38949126a3c8c6d7899a9e8b1cd42108985032e1cd448380ab0e2e00147a24f25817e141c2768a890f220e244eb442182aa065c39a890709ea23b416880ab1c5a1084792894906ee1d1c30d8f5913353c9639a8197120e1c5c59f44218e6a02ac0aa8e2d032e241c27a88ed05a22674792838708413c9639a8155015626747168197120e13d447682d11e463c927acc7a50f293c8e1548a1d07120232716c4f109fe363a0aac1970e6a241c27a88ed05a202ac38b85590ade160c2c08579130a02344bc8e2d133a149c0aa88d11e463d1659f89489e4702fc29389071e6a3d6a0aac4ff0b1616243a38155094a17e430d894913361afc3d2826b0e253c1e05f82e5056d38b639a8197120e02ac2c08583011a0e1c27a88ed0fae266c2b789850c3625ac1688b608faf1afc71644f58e6a13d43eb896a973b06e45c44b95870e0e2400649e183720ada410c5731c3d1f5e05581bd07d21f5c45d83870d9a31d42fb84e51d6d1f5e0de83e91a460e1c64585f7070e322c704878f09dd13d6055819709ea1cd448387d7057606f477088fd09ee1f7c55d890a8faf06f41f48a651e8a382445d8c8b0bed13d605584f505760b3416987d7037a2d644f088c48faf13d416982cd01561cd44a488d106ee3be227ac0ab0e6a1f5c27a80bf11a213e45ce8821133a3c1c5ca89849e0f1cd405587d709ea02fc46884f9173a20844ce809d0e3a00146f68948972b027427c871b17292e7604e871b0ade15e44c28b9d12f135d613381f890431cd405f88d1013a02c4055871d181225244108d751269208639a80ab1812252427c83811e5e034c4c244f58e6a1f5c05584f512b613dc41080111e0e34fc20a8f590b02267450e8f229a7f3d9c2c18d3e9eb31cd43eb80ab09ea20847ac89850a6a004420a8581093e3cfc7adcbfd12693d66008856f1ece13a420a8507093e234470f8f3f133a22ac49a48218e6a1f5c27a80ab0e3a20841c4858309d20acc77c82e311a214344a4809d1e5e37b44ce4f239576266a410c7350fae02ac38e882101562cec6f7c38716f706e415c4b3b801a10346f044f58e6a1f5c055871d16f613d4410c821036a008415c82b512920e04173893511a20c4c59d44f58e6a1f5c0558f071e46160c2748505130a0e2439a87d70e363be446884f50a4614946f789789e4700242038d3e9e0f0e1c0dc8eba96f71cd4055871b080613ac52385090a0a25e44688b7b13091f5e77087d69df71b2c7834ee1837a28fa59cc0bb056d1f7e35b87de8faf2ce43eb4ec7882200d2704c0c716191f5e0de80ab0e320fa46918387191627043928d3f0be617dc2fc86290d9600344218803108e1f5c00a4d3f9ece16040044d2387d20ae475d8b0d17c200c259cc1bd01560fa445d83871df21b342f785f90e8e274627c84f7118d0fa61c48e0881571ccc39a899f015625441f489d1017e031c46c8b39038a336c02a84e70aee15b42ac89811eb2263259cc9d10e661cd44cf80bf07d202ac0cb8b3912c6102c51f84e70bee0bdc5d382b0967327443998735133e02fc46c80c7032e243c0558951059a140459c8d230826385415882f710fe2aec4d44d238e661cd44cf8197121e02ac4a882cd1ec92ce616682ab1c062e3a4e8c73307d213a439a899f09d6104459c82b9029a104c0cb890f015625441668d2313a2213a691c00b06fa093c49e8d3f02f927461aa871d0e2e00241be893d06260a2c4e882fc96731ccc39a899f07d213ac205896309d2065c48780ab12a20b340e281bd0386342447a898d0c3e138e27d874687d3065c399890f015625441668735133e13c41f4840b12c63da43998735133e0fa42718197121e02ac4a882cd0e3a06f453282b905ce2364571893d06262cec4b94ae3882631941be837f00d90fa627881970e66243c0558951059a1cd44cf83e9016202fc46c8ae311ea06f47b24ae389e20b343998ae309e21ccc282897301a626321f4c1970e66243c39a899f09de0fa44cb8ec712c6142446c89731a462ce447a4d238c56348a763c73307d2265c2788197121e02ac4a882cd09092e9e77e8ba69a4706f45d085f1174e0ae21f4c73309e2065c48780ab12a20b3439a899f138223d41f48d7715c72b8c4b143e98e661cd44cf89c111ea13bc2788197121e02ac4a882cd07d23b1a5d8c6250be50fa63108aef0be617b40de8b3705ee3a12055cd230e661cd44cf8bb1037a23d405583e90bf2189c4b18ee109e2140427580bf11b13b860cb87331dca243a691c1970e661cd44cf8bb10386071405583e915de01545dd80c711b213bc684857b131a2604487871b16f625ca5d8cbb101552f9657384ea97630fa43998735133e2e2c67e8bb105221aec2fb4bb18e661cd44cf83e917ca0b9446c82bb0d723c245d885f099fb17dc35c86bb00152e2e06383750571) (q (ReplayFast.packedGroup 6 0x246c27189230e32102c48a84f70c3213a42838b048e373cb427189230e66249c38d89250e6a37543cd47358e32034c48d8d2f09c6248c79680250816245427b861916091c6e39989270e363cb238cc41f1e5a00942098d610e66249c0a48719124a1c6e7978dcd01a6246a38cc41f1e5a00942098d61017a050c205891509ee138c491871b0e2e2cec5fb891d09b2230404e8734804b139c27189230e66249c796875f1b9a249438c87171582247433280251832291c72a8918804b142401289149833138c4918733124e3cb43af8dcd124a2b0448e86650e2e023c3b08b3b8a4614ac28e8918958313c427189231e5a1d7c2778ac1167630645d8c1b717612cee20f8f2d0e66249c6e6892515822cec1bd84e312462c2c6eac6c11242374c724891a9833237468d8f6096770324586800f161717b42fb8625038d2b0679684f109c6248c3998927017a142458689150bda1864312872f0e8f349c3a3475f89c6248c069891b09ce141428388c11e56397c48a40d38e6e02ac796875f122a2c2c3158a9301563cb439b875f122a102c20f8733124e1b2c6b0858316762c2c48984e3124628fc0db884b1bc202f44608f2b01a62b0448e40d38e661cdc0558927083e3cb42058de10162245c279872f01a623da59dc0c309dd2c2e39b80ab122e13cc27189231226237430d8b0a8ebf02ac39b875f123a13ec27189230c32244c59d8746960b3cac3a3475f81561cdc489875f059a375447b80ab0e6e138c49186190e32394439689249577066414c475f89f61cdc05584e31576248a38ec4e709d2104c253c0bd1c29107e39b80ab09c6248c39989271e5a1b3438e81bb1d3a247427a8915160a246c27d84a71baa183c5c0841f1832248238ec7330e6e02ac4938f2d0d9a138c4918b051236387c4898dcd124a1c74332891d062e1d7c48a471d81561cdc39989271e5a1b3438e8ca112322c1448d8e1f122637347a2ccb71249387e39b80ab11ba0b5c582891b0e6e02ac27189230c361d1c5cac4f3122d2c1639b80ab0e3a1ccc4938f2d0d9a15bc3cd475f81561cdc39989271e5a1b3438e8ca11232149c2718923160a1e6a38ec7330e6e02ac4938f2d0d9a138c491835504a60de41c1891312222e543c6871d11ba0b5c30d8f23122a3d144928e1f0ebd3d1639b80ab09c6248c18a8bc89e47102c2fb471d84a61ccc39b80ab124e3cb4366871d01561cdc39989271e5a1b341298e9d123a093c79187370156138c491860f0e3216f45c086550c9a2482791c7370156375274ec6250bdd2e5639b80ab0e66249c1bc82531e5a1b342f785f7172a246c716c56f0f212f2616b8bc8972b1cdc0558f2d081624541fe85f91226138c49184a709f62e5416b88dd0c4a247420f8dd587ca245a5cac73701563cb4205891509f6380a38ec91509eb102c7a644e38e6e02ac39989271e5a138c48987a50d6e1e4439b80ab0e66249c79686b709c6244c3d285830b0235a46b044e38e661cdc05589271e5a1adc27a84e30e3a15bc2c185810af234dc48d8057123209343eb89251c5a32da38ec71d0e6e02ac7968733124e138c35b8b95038e094c3cd4b9581563cb474e8dd509c62e540e0800b08261f743a34e9d81561cdc38e8f2d0e66249c527892509c613d435b8079144e071c488817b181638b632a864d1a311c7639b80ab1e5a1ccc4938dd509c62e5435b8629036e38b438e8ec70bd938b627180ab1e5a06ec3148aef00a9375627180ab0e6e13d448e8f2d0e66249c2fc86170c2a237448a81bb081617d46ac891b1242245c69b8a4f1cea249269bc5831ba9138e39987370156249c79686b709c634dc48d8cff8ade33fa271c0ab1e5a1ccc39b89270d6e2e5427a891d09c6246c2b787a3149e305c4928b551241138e0558f2d0bee02ac39b891d1e5a102c48a861509c534de69b89190af2293c4928daf8a6a245a69bc525122d2e5639987370156249c79686b705ae237431485ef01561cdc16b88dd1e5a06dc0dd8629059a23dc1cb8f2b0e66249c35b85ed19163b1c2c18a27017a028c527891109d2025c49283150a0e041c7ab44f58e6e02ac27a8b3b859a1cd245dc56f149d1d7e271891a8e6b1cbc47b44f581561ccc39b89271e5a1adc18b84f5122a3d2c48b471d81862b9c27444f581563cb43998737124e1adc18b89150c3e237439788f70e6e02ac39989271e5a1adc3108aef10fe358451389110b06293c49283150bda10442f781b710961c7414580990f36030c0a28096832f0e242ba879a81ef051c1878ce3044e086a055c0f709ea02ac0cb873705f91136474861b13110bf617e8581089a1e343c48ad50c83071415c8d2309ca342a226c2fd0b02160c2268793070e01b2226c2fd0b021b343c78ad485fb190422687910d6e0bf2320c00f1ece19041c38389191519067b3879b0bd63aea226c44d0f36382463a8ec709dd11361c383890f1622ec645806d00ee2cec210c2af0bed0bf654b8b150f2a2e54694835507020e1c1c48e9d1d8a22ec004807f0ffa36bc00a40f78e6a38b44cd8d37133a108405580f71dee26140aac53512d503de0aa84210a461cd40558d37133a38b44cd864112f2147407b8197120e3c8c4cc844d0ebe1c7438b835507020bf449a46418a5625aa226c7190e2e14642268f450f361a5c3204f4587022b1449a4f238a46) (ReplayFast.packedGroup 6 0x2f0c15581f90e5a05fc6498db31f353ff63b587109fe3060c5918fb51f5a0d341f08ff11ff63df62ac83550bf23df27fdc183069a2c8c0088ff994f614827fbc6570ec13fc67c8801114f6148c2fc8521029a1e343c7857d00ae00342fb8249188a1c4432b87610b7a265253dc121028a04320c1c5c903051ede3a48a7a83071edc0c1834d0ca20c1428f47b78b921eda501c009004a3fc243dca0300111ede0c187b710f53fd648e82c7119d21ee1a68f831fe621ec449851890f70d3443d4ff384ae192a0c1c5c903053fc653d884e9fb3286c7ec85189fdf002424c8e4a82e705c40b94fed804a3f5c3a04feb804a35227f4c93d1356243c7f18ac49fcf24ec4d58119121935fe6bf890e9fcb11bc1ed83f28a7b24ec4d588f3121a009429e4fe3934a19644d44fe193561ce44ce4fdf9296220c4a44fdd92e6243c40688d89fb701f41c54fd998820f6c03b4ea39d46241a7ebc9270582243a7eac2d30e8700943a14fd38aee282e006800914153f462738fcf9c2a031420680349f9b24e4562890a9f87268c351899c874b10dc23a84c08307060c1a68519074a3e0c3db8fc31f8f15dc0064af5804a2bd27e1c34d07ee10ec28f810b14153e1e0048014908f211c4018b810029339e42388030cb6339a1d2c183069a3eb41aa825704a60db41c1824906fa14641d2872d01ce17dc4dd8f8d15d926ee4d889ba9ef725cc6c8cbe313190e967da8fad07c20e947bd8f8f1b213dee31386331f0d0e967c785590bee3e347e1418383060e927b9c75906aa3f321d2c34d1f063dec7b983a490f70e9428f43ad9c9a24c21d2c00d001221ec1fc41839f6a3eb41a687b700f2095c12982490a3e3edc21d843d075a060c1b98e630bee18dc7e3872d0ef23bfc1d281f89f8f0ec47e34e638f561c420c1c079069a1edc28f83ad0a32060c1c687591f6e10ec2ac824904ae3ed47d6835507c2398c7e647598eb21d543a889368eb324f43ac89a49f9b00943c08fbf932e26945c089a89cc73f242fc87110c4e18cc3d48c4509d60aac720805d023e068414c80e7004a1fdc4998e630b81060e03c83790f1a1de43968349023e060c1fc43ad869a147c28c83ad0af23efc1b98f9104a6095c7d6835507c236466c88f569f9705fc0fc4fc981263e026c8c5590bee3e343c089971352364468a4fbf869a14642bc80790492094c12b838d069a147c7db843d08763eb41f085f70c6e3efc3984f919a0224ec3ac89a2875b01e47db843d0876092412b8fb51f5a1c443198f9106e60eb47e3c3b709d63e8604a8fc7011d3e461aa878d004a3e447d04fc79f0203d27e1c7811f853f1665f87629f87265c4b989631356267c6798c5a9f8333140fc4fbf8bf2009462282df149607e40bf84e70b821cfc2b280bf19793ef6012897117c6262a7ddc95d09ee25b27dcc0251b3d3ede1fb83fb002221ea7dac43708ea0fea7d9cbe313053ec623a87109f5f017c030834e9f5b10ac1ec83f69f1b3e34493873d133d3e8e0c982369efb00947d14f75804a3e9232bccbf0cae26523dbcf7500263df43db85cd1f4e3eac0058109029a146c6208459042e0fcc32686230c5a1b5a7d5c2531f5308440be4fa787060e1400547b79efa3dd400983f9069a0fdc03087b70a313e8e7c7878119d9195e4d18657134d1ede0a6800b06fa0e0c1b6821100ae3e8c396817d034e18cc3db4fa59e561d023dbc5650a3e1edc18087789f4738d42ac83551f1e00947d186330f0227ce012899712a226a44f989269f470d5471a80251f1e3e862ac87811f3f00947cb89969f3b1e047cdc997134a16d42e04f99931e220c4c84f8f9eda3e3a7cbc8f515f225427bec5c91ef93e56666875512753e4e12b824f0c993df600983f9069a017c7be4f91999a3e3e7bb89aa9f1b1ce439d891e9f171ebc3884f899b2225ca7c3c6370e223e162b287b49efb3df47c1c14d028a146a7bec00f1ef93e0608e810c992724e44a6890b1312324c46a4f4986ee3d227bfc43b0856139a7adcf5b12d13df6086851e9ef70d3428f4f79934a26ac368899699db33b44d54f778e921d444d143ad87620eb43884d4b91ea265c6a5890e9eeb17241a68f738aee14627b8c0250e7d311662289910b6e263a7b7c9ab13462e344ce4f6d8e921d2c4d24f6b9c6a154c2514f69932a24344798f65804a352a7b0c3d713093d6e29a89829eb3269c4d18b8113293d5e4b4896d170225ba7a6c903121a242c4848e4911fd3cb601288f7121624144d889be9cbf17241fc4e5188ea0fca723c2bb05820ad46b04e079c0e200a6a7ce331a9d387e0a48143061d0a9e39d82a69bab017c03083509b9b1ebc7524bb9804a17f45dc4d9189e615944c64c19857630160128740833b06741748298967700941698e46962300946024b058f5e059c28382eb160a0f4c55f826b04e22c442d585af01a612f40228063025603d2588c5710ada0a42582c2eb0a0e059c3d781b1067e12f456085af156a15c42b6829104d60f445d387108523002c1484ac18f5e36423afc47508f616c239bc6650b7d1cd61b983d08e6709cc31482008e3702fc27740ab8e5626aa012c0ab0e6e009238cc6b30d6a3852271c46d07bd107e0c78e7e81a712fc5884025883e1ccc49380d3004a245a069c5810b063582012c41f1e5a00942098d610e66249c38d837b01a6))) (q (q (ReplayFast.packedGroup 6 0x42f6723874096ab172421585e90bf22d541a68e4a96ab20fc3fe8847804a350a1fbc5c916aa172421585e907c20fe41fb834d00c218ac72587db0a32069c423857721773ea40e0800aa173082c0be50af83be0962779cef3124542964ad893f16ee245262fc217061d2c1e4a3865b129517a680885e9087617241fb485b8a6a25b22f4c5c91f5a0fdc2158183214a392c5838627215e17a442d8e352172139c2bb8c5ea17301ec03c81090daa0c3c0bd85f690b7216c401801510ae42d601290b189e62f7a2f4cb07030617a262fc00b038208447d48295060d2c1e2e4842b0e5a0fdc0c190a51c960f842fc90af216218cc85a8e35004a14643ed857700160844183832d2172317c36888f3160e253a62fc94b11de0b5c62f50b991d62c1c4a350b7801606fc7d450b590b6215c859c02517c542c62e4842b0e5a3eb48528e4b07c218dc781818f202a14643ed857721593c0e03a807700e63c0a857d0a5212542b67d481b31c0d3ea67d4800aa15738d403b90a6a1531bc47c7877ca14f192c83086d6a14b17241a650a380ea01dc0398e06a1430714158509f8d3a17925fad0611c022fd284ecbfd120d418e831899c8857172421545e9a02a17a4650509b999a1d926efc73f0e82332c15d89b3017e35046ef80ee8fff33343b28ff1127a23e43ff8928a1331d947f8909791f22cfc49450739fe241cc47c509581763852849c5650a314246012905699a7334c4c6508d91ea350c487501f8f02423480f508f80aa385415b508d8d464202845c2bb053142262b28f7ea10f24e408c890aa10b02540184eb39d66242a6bccd791279420e49d89310a6a24b2840c93506b225220facbed03ea0f3a700c45f1c0141fe104907d84c608da7fdc2131ff541ee109817c803f00c4019801e9b2b117c6ca5079921e0b344a845b98b722532826c07b209a15ec28e507788be159c28c4ffb8c9a2cdc7fd86d6a0eb147428f857d1881412e0048101209541ce1918928a0e31ac43cb506f859a1d0a836c1bf057108ee094823aa0d701740808075043141a648b8bfb1281419e1e583cf05de325a832c09100613efe01287591f7d418e29a8984a0c3192c1288650a0bf09342fb505d85820b4c460505b92662f5448e504ba096018a82cc93510ee247a82bc9b30e81381e0048ba5011a002c7038290a0ab082403a9053836605f2781c009174a02340058803002a19947815051831a05f2827c2bb07a1413603c86d72061412e364904984121932823c10700e541163cd903f0a31410e2b284e6a08324741eb89229e5b0f5c4a649bb93763cb27dfcfbf0de21df27b0cf571eb200946768be313063d844c4503f8936310281ec63307ed40ee494835b122140e60af8b40a06f00943fb88df11f224f481ac2d1155940ce109864ca06303f4083903100c540ae28c902b0a3d40c66b380729cd3312c734502f85660ac401881bf1c2940b61b08916a057051c7e450298e820aec14c8d28a04f071415c442b87ee10ec2158b2307f20d3428f805f1c8213aa575caeb0e214076012901ca04b24ec1b08924a04724ec1ac894ea03f24dc1ac894aa03309ac3884c938afa15fc649501380120432802cb230b4d3df621d842b2029317e4b68b61130d2d5631383f691273e743b28b5518bd1bc6378869d0d362662378c99b0d4626820c1c5c9030510f61278249046d060e21e901303060f6c3288f93139e0c14290814d1125060e0c1847b07f610ec7da86f120260f641ed843d14f63df480290150aa6406480f836d001a15dc251501f90520cec1c9824f09ce144c186501986fa4062802d00509cd3df621e901314f6060c23d83fb08760f641f08f7d09cd407668d87409efb3df41c1857d0019406e3a08f99923a0b0448246f1a0260f6c21e8183203e20a43788db3841e1942378d01f087a060c414833b0a8611ec1fd86330c4e10ec7da901307b20f6c00983e114f63e641b68db3001a1cb425081a30a420c143784f99867640742fc901b004a0d541278249046e05fc6228f7b0b823e62810cbe312e5407e0c1847b07f6404c1ec843b203e139a378c1d1046e097437884a30019407e21e901307b60f647da901d07c205347be8f93139e1acc006501d87060e14006857d0d7a128a1fac62f0c660fd253dc14d14f5406e80c839302920534276501986fe139c2bb800b1fa5405e2bc901513ae1e4280ac57909cd404e0c190118b922c8a807cf93041e1934328845f0dad40360a48e14a0170bd41e9443d8b9210f2804c2c515653fe600884611ff1401e2a28062a00b05342bb8057001a095c2fb5003925a25cc08c88fe9cd739ac48550019676258a673c07b19cd3ffe12b87909ff705f403a4ea58f4e3a927f9cf011219224e250800c887b10f40c18ffb0a223fcc0a68b230026224c00649ff841a27fc0054ffd8292051404b80729fe30c6418a88fa9f3b24cc7cdca6d128d3dce32b87611eb1097612b825c99cf01f41ca4c93974a0034005800919cd29ee03d81451882148221ec18308f60f841a68fad1f6a2c8c1fd8011087610f453d8ff10a4215e40a685591052324c006839109423dcc6d9c2711cc5324e2a48543105217e412b8253049217dc7fe86370ab20094124824f0eb20d54649838d105a08dc0bf8f9c9927156412b8253029a17dc01282490eb20d541b9816d09d6) (ReplayFast.packedGroup 6 0xf2a1facf1b07ea018a0fac26b079d07ce0f983db03ea1462381c27305c60f22130c7030b5107d60f983db002209840fa851f0fb60fdc40787790b921cb42bc87db0a3e3edc4f985f90aca2b3c3159036959f0f842ac8fbe93e717e43d586331f7126ee5f188e88f130b1448b476d8e7e3de421bc95309f6259a0fac57903e60f6c28f8261002233bc08d805f07ee1f6c2ac818307c217e42e4876d03ea1ecc1fd843b086e16c47ab87890c563d823c4cf911f3e009439f84f3159e24c20fac01119de046c02e880f07b207d431b863d21121ec41e78e231e7217da0fac5f90f121ec40fa47898ace00340128267198a0f223b6c18303e609841ed85c90a3e0044677811b00ba1f6c407902b002617e43b687890c6600940d090288f1307cc13083db0a3e004467785c900be0fea3b6c76d17da17e460c476d8f5e159c1e7826b0019145e80f877c84c307cc1ed82610b921cb41fb83d90026060c4f9806107d6145c31a876d066618f431a85f9004a1e246628c788f1300944dd476d860e086c12682510bed145e0f989f300c20f6c13085c91f6a0fdc3ed83d90026060c28b862915d61e2435d85f7048e1db4388478986661db43c44b7f91fe061c4724aeb8ef21bb45bf85f693e707cc1ed851f020609843ed818300c60cec57583068a2f07cc1ed851f020609842e4872d0fb600440c185f90a2e0fac31c80ad13e60ccc2bb800d0aca00948488bab16f527ce0f9851707d60f6c28f810304c2172439681830ef21ea43d58011015a18e401285f913e6396c5d5c4e11bbd27ce3d58705804a17e482b4517804a07cc1ed851f020609842e4872d0bf2018c19d87790f560fec3198d9e84c315e4130442b848e08da130c1f307b60fdc28f81030fb615640c18f8f085609842e4870517560fac31e873104f227cc0128516975717242bb800d0306018c10387311c660c1a382c5c919ba040c2e48577001a060c2f4806307d618f413385650b9917a610383068b9b1ec483345178f02145c5d58ef287eb081c83e4261885607cc1ed83f70ab20f842fc83f5004a07cc1ed83f70856154c28f81030fb6060c2fc83ed07de18ec2bb8063001a09842f4820704b238cc78d81b920ad10ae0f983db07ee1f6c28f81830bf210ac37687050b9a18a47d883031f8a0cb43da8567001a009412c81c51e053f1631087309f63173431386210dda0f640098183060e0fec030905f04353e164a38ad112392eb60c38bac8b9b040c2e685c90e620cb47c24f0f837209622e6c183060e17342fc8f0f07d618e47c280250f5e0e3c7bcc73f17c63d6627b89569e1f018c575c2071f8d17a610390af046d17362e683ef0aee018c006820703a110ae0f983db07ee147c08187db07b2060c2f4862915d610ac7198335065a11d43c486bb0e22091c2fb4f038e8226e64dc8e5f85860b144704789801a09d4368442b860e1e24122842a8f13004c3c4821a95d7172439847899cbe00322f4c1f307b6147c3ed83f70b92040c0c185e90f120fac0318e33060e081c11186d100191e260128f8f0ab2060c1f085f90c7215dc006826908560c1c7198f7908ea2baa2f4c02503e60f6c28f87db0b92040c0c185f90f120fac31980630bd2004c0d18e5f001a081c13282369cbf1b446a1c223060d1e262b2802503e60f6c3ed83f70b923e3c2ac83e10bf218e46768577001a0e941348aea8da3124c25087108bd33c6c6cf451792962b44490442b840e09447d8806287ef1f6c700906100190fd67c78f790de21df47f0873913321b444c741f383e610ac2f481830bf2397c1fa8f5908de357a1fac3f70b920fd40c1842b03e6397c28b83e11c02350c72590a70c961e243bc8f029a87060c2158f0f1cbd0fd60c1842b03e6397c28b85e90bf20fd46a18183085607cc72f85e90bf23f1228bce350a2e317a7e2cf5908de3d6428b8025061e083c03183311b3d350e0f9842b0bd2060c2fc8aa31a860fd61fa846f2185350e0f9842b0bd2060c2fc80251a8611bc7854d5f9eb2145c62f830f041e08540318129056e357c7f74f7da14e3c3e28b83089a87392c3ed8f0f1a8620fa7acc51f060619426afc14b012d07ce0f985c9207a357c21581f3004a17a42fc8f590ef21eac6cf4f59804a0ccc6cf4da19f123dc26afc5c90bd21cc2649c20b060e0cbc6cf41f387ee17242158fd90bd2060c6d08d5f0fb607cc1838cb9100e15dc7d441f38856060c2f483f70b923f646498da11abe147c2fc87db1eb20ccc1818637004a26ec0da82b103e605f27acc3e11f1e3d647e28311060e08442bb800a9b4343041058307065e18dc01285f920a206d44dd4c939fb21724215818320ea04247be8c930c6636844f5800b0d7e08440d9826904b1324e7be842b20ea04247ec85c907ee17a40c185f90c7210dc822857d19261f5c0054c93a0ea040c1f08c9304220c1c80c835300c20fe280cc6bf0f4a4062822c18320893df62e483f71efa18d24ddc9bb0e813f6621585e9030617e47ec8d5f2187392c15bc83f004a0adc3a050c18a321474237810300c53c762fc820b21720c1c78e832f20ad2d56490835b12950ade018803305760b0415b884a87ef10ac0c183f7170638c45aa8217001642fe084830e9cbf14642378e5e96ab0fdc2e4842b1c622e0c2f485f916aa18ac6d08e4b0fb620fc0198031004a)) (q (ReplayFast.packedGroup 6 0x100c01a4dc993a23724464502b92da15945f18986a0533d7c159501f8f5e13c41fa85ab0b4e059425e8062a02324ac27b892c9fd30b5c16c88bc9fb33c0448741e98e5607a26cac92d184225025e4c92311ba2f244894d0792722f5449146998ad614720f4c72f03d2341c7ec8fe9121e407c80889ab127a171c5628bfd0caa148c34c8e0117ea116482685cb1b2a0a447c98e5aa03f3f6401285f90e5e4232808cfd90bf21cbc7f6500b8a42048467d4fd98e5e3f627fdc0b7006110ce277843309d1365606280c700623fec22f8d951c9d3f660f48d07004a17e47ec8631201617e439f900f0aca10da807c4f109ce350427483ff1996146429085451c81402e39f87411fde13dc7f14fef91fa0b0448a4fe391fe0b0448b4fd9804a17e48438feb1fb204643fb890711b637cc78e89c69fb3421c49a88df11f20b444e34f7d9b9a23627b5c07310a601d416e908e85f70c6413e82fa9e3b0b4416d88be9a0f1cbc6834f03922a357e27b89169a2f237c16289108b8f171c0c14d078bf207a4317862d004a42340128feb1a0e23e446d87f7155a0b6c6f988be9a0f3fac0128aad0e7e0b441698d17163337cc45e41e98b8a07a24fac32f13e9280e4b0885f92a614d44ab4835804a35844e9807e8a2315f4745442b8d7a1c420f4c72b03d1106e1bf837d001507a60c185f9085607a420d885f0d32213c08588351b2a429c22c85111f26053414845118a2238cc184441b9c6a085c20d845908be19340ca80630dae040c7c98c5e90bf1cbc0f4842b0bf2217c6ca90a708c214441aa8f93029a002c5d28749140514466ca90a708c2144422c8d5f1ef9217e21580250bf21d040f481830d3220d42e590ab08be106c41f807300ea00c40198e46906b042c8038a1b0a42403c7c9845908be018c7ec80088d3311841ef864b093e429a20dce35042e05f422f864d04aa1b5a0f4c42b004a07a44d5841b0b9b1cbc487441b934a267c4d486990b6e3f8c2fc85df0dba1d0439f841b05a2258c31888f483d31cbc0f445a382163c0c50d41e988561bc47c780251ed60ebc0f443f59f8a10da15bcdf31189096628e85190206115403141e98b9607a41fa8631085600942fc8fef0206042403182b70b4605f40d982588b47040c0318109004a17e410882598016114412c42b78206018c08490071f1e009415b830706220d4c1c785a3134e30b44b045a38b9a168c03a45cd8b4601dc71245a388aa168a15bc10300c6009410d807508aa096628c8fc50ed907a61fa8631085600940c185f903363c743e0810b02120adc1888303065e08b412c81e90066173442f81b9106917367c7900b0372423c22d85a394be146212cc5530bf209648058e5b1a0e2c6401842b78f82042408585f9060e081c11182b71cb6341c018845b0fb20f7a15bc1090216009480585cd056e1d0400682bb08b60f241e585a30a3120d65d288351633116c58c500b93662ab2803c10b14361f0418485211f8a04b4238855687eb10ac1fa8f6b8ab2009485443f588563dac1fa81091fdf1f048034f6b8de23e3c01283ae87eb172c1fa4ab79f8a10fa1fac42b0c761bc47c78025030617e41d783f5200e040c0318ab71ed642dc6a44f6b895a11442038f6a956f1bc41d790071fde2ada803c00306113fbe085810300ea018c22a8c9388060f7a55bcfef04362ada1fac5f9004a18ec0c1806100ba324c1fa8d9e887f16b421f85aa992700947c786f1075e1f040858c931fdf07244ee808d001a38546c380150572313c6b049dd93ba01da7ecc1490256025a79bc4f71e6d3f1e7c98cc29f8b15048034fbf8a0e37327d8cf931f613ede1ff84ee9f631ad46a34e25801a38547124f9f88be1acc32541f586da07d2215c42b0c5a00947b9c5f91ec315943b64f5991b20b6c3a2442b8bf20094215862d0ed93d5e22d800c9c8b01847224437886e13cc7ac4f038a4211c47198309061a093c10d442b885618b42fc909307fe3bce2738e2389e23dc26efc50702ce09826d7c66900c536864ce88f3129e30be16b8ab28b3b08c41a9442b985e1cbc2a0854500c618b4317859d09ce0ffc3ec85cb085516762a0854500c609c43d78f1b1b421674283836b201530be39785f90c5e3ee23ecc5210216082c1038035081a10ee00681090a4107ce2738507185d060e0f9847b0b92060c1fd843b0fb2139a132c265039133de67b8d789b4315142ce859b0dca018a687ca890b36405266ec5a1079d217e4b889a712c226744d984f710bd331647281ab122d2fb635889ce970316dc2f14acb8cb6251a510c035006213b2215c2711e3608da1d2cf1b0615060e66e81f31b5e060c2a183e10bf217247ab802517c6260c4c48b81130d0996126842a830733741d2818303e6144c6d78829198a2fb451082650a8615241ec847b0bf217241fd843b0c4e2b2c01287590ab2145c6d04acb8f5620b41e783cb1a1e037c2754a21867628821d2c1f31b5e150c4148cc50afa15fc3ce83a5001a1afc5654daf99ba07cc29183e11b5e15e47c785c91ee536be0f9847b0aca155c096812b00ba33140098513030617e42bc85c907f618cc01281a1061240dc845874099df256c27b896a99bb33140f9851120c22fb2662d01103e52fb62bb857b00192eae25086d495d7159c2b5800c959f36bc48d485b90b6261a4f9c307048a) (ReplayFast.packedGroup 6 0x214e25e903c8fb33de44a946ed85d20cfc3d783ca87eb19a431980250bf23d8433483f50cdb19d4429431b8cda0c6c663417182e206ba02dc6ed03d215643348633004a17e402d86f70df61be439f84f1086e169c7e28229046a1f6439f84371b92432c6f98f0313a60c1c1aa8fde80b707a437685590cd218cc01285f900b61cfc21b8dc9203e37cc78189d3218f24fc27b894087eb18cc01285f90e7e13c421b83f521260ffc273405b84de016c3ecc0250eda1cc413780610ab2009439f84f1202237246a08f0313a60d847ef87af0362432a02dc0250fb21cc201cc7c30fe200e402d47d98ab20cd40cc87d9046d3f0603b84648fb31cfc27884e707fe1f62376c6ed13de19d437c86f70cd218cc01285f90ab23f043b6508b8ec22b148414fc19f8a3ece2d6811b0a391bb637681830ab219a431980250bf21cfc27884371b920fd41308fb302c6018a788cf9f185730ac005480180262002615c6b5206520fe3d78abe8ddb07a433480250dda1f9e3198c2b12b11bb63348633004a17e43b687e703d219a401286ed0e6106360c6820d046d1bb62ac8e6504de17e40cc8f11107e1cfc6b384f10dda1bbc2d3487b833209bc02e806105d21ebc0d890c7219641fc14c887b01513c4628e9077020e00247889048907f00bc0198fc08fcf20fc3348633004a148c3f3908b0a4609bc31985f90ffe426c3d783112196372439f50cd82be16847888f8aa1970bbc0b383d2a02711844314cd7944202e427447e78bf200943348633107e3e54845819904de01742ac8b650fce08dc23082091f3e335c2908a4d001a1bbc09d89f10b5d1f9e0cc826f00ba3e542ac802516ca08dc10682090fce404c290845f07fe002439f84f1018613b2864c93514da2522863c7af02be2afa861c92b14da24fa809c1071f3e404a3f3c7e700e601dc017803314da07e4174807e907f15643348633004a17e441f86751b5e1db241fc1e9107e19a43198959004a30ae2fc8c2b12d1424622c8e34a11f116483ec12b00c520fe3348633004a17e441f876c9d1f401c7478008a05711847cf8fb10875353e09582989087353c031483f8cd218cc01285f9107e256c615896a907f060c2ac86690c6600942fc902b1b5e3ecc2ac820f04de27ec421907d143620fc0c68d6702fa1a5c0d48bb8a0fb083c4fd852320f9210e78d8843071d41f683e908b92c222cc4b8507d8e9241f44a08b3f11fd41f65b28843846e39640c688b3108540ae4298dae9f6712f48484853866a09bc7d9483f907e28644294fb3841e066411b4fa3820614726d7cfc50315363e71a8aa31b0f116478d4b19841a3e8a576c461192526ee6fd88f890773c6c7854719810602141d1466983d2363c31c80250bf219a441d89691f6619c40c189bb0a861ea425f907d0ef215ac2b3882d0e321ad47888aeb0016200a41dc5f910762bb48454af98012361a576c83b0ce2060c2fc89bb0ce22bb457c89410f5620b439687790fee20a4496820f1b6614541864aed95f21cfc3a08be309f20aec16282d1128a233448d90c3120526ee33884590976151c240483b8ce217e42a187a9097e1cb43bc903d105a367a38cc7110c9a091411682748cd307a401285f90cd225a47d988eb0bf2159481546698e3207a46c78639004a17e441d88e511e626ec3a485f91632238457682bb0f5e12fc81e877d0f021a5c1aa8daf0cd215140b2856b0ace2d041e8850b04d6423c68d4b19872e1d0472f82d91632237241dcab7004a17e441d894115da0aec16282d105b6245c47f88c90e7e430e2788d3b2186350241dcab7107607a431c80250bf2431415d82c505a20b6c5f189451206246c46690af1a76430e2bb8f5e8fdf1fbc2544ab7804a2be241dc71903d2363c31c8025097e40f486282bb05ae0b1416d8ab70ad6159c86182b70f5e12fc3be87810d2e0d546d7854502ca2d041e8850b04d620ea55bc4bf207a17e439f82b709e22ada862c02515d936be4f78daea1873e543a4894f174a1ebc78d90a98d6a09ac1b68597079d422e4dd88e488331d5420c503d8ce6060c848471983d2363c31c80250bf2422c47289bb11ca15642fc84bf15da1cfc27884f90e3222f446e8dcd1cbd1c6625f85051506031c38c90a90cea1bdc81e508b8ab207a431c80250bf2422c3a082c505b642bc5f190c18ab2245c6d188c8a15f246c6d188cca1570b7420384031ebe32ac81750a989ce13a42038403018a40cc510508ba11615640f48d8f0c7200942fc84bf15f21cfc3a084f1058a0b6c15b87af156e15042d34ab7897e1ebc3348dcd0b5e1acc35a815f10750ade15b89128cd312fc3d78ab70cea19a255bc06302ca2ada848c67308b21504240508d805a00ac2f1508b8ab207a401285f911d640ac4b450899052062a83ec6710a861ea425f8779087e169c092850b0a3a146409d8459105a05a2815c73f0e8213c427c82c5119e350448e4d8f804a17e46c7902b11dd2b961128ae4a05725b439f8741205613c427c82c511a635044904d8f8ea2009483e88ed1b1e17e43a0878105760b1416d8355123e34ec4684d8f8bf2156439f874109e20b1416d8d8f123d41f63a880250bf21a8c3be85590e7e13c430883fd09cd41d63d7905f82ce034a828c3330ef1413609d811b02d1411625f85050b4d40f67e285a68f9724143e58968a06f)))) (q (q (ReplayFast.packedGroup 6 0x214c72e88ce90a737cc80d42a789f2233a09cc2e90a0a15944c789930d3a26541cb843906aa04e4153905b09ce32ac2038403177a3daa153c2e90aca0cb43ec8309200e21ec14c4139887204e41aa82e90a0a219445285850a1e059c01f8df301e6247482d80bd16960cb41848563054e120c70a4091812200940f4805b0c6e18d415b8d070bf2326448388530e8132662b2899d0e9217e4174896b0e7e13e44688c991145341e2fc873f0e820aec683890710a70b4c16088529a0f14142ac899d133625ac27c88d102ce00fc6f980f3123e02f464c8869115216142878b4b08722f541aa8139126a158c196848313d20a9c0464c99807e14140b380f3017a1a5c378850502ce00fc07a80f30146029c7ac9065031e36447208a6b0a3a023482a8fc4854f099c0b3803f01ea0f241b68fc881230adc02d81e90c6a18dc01285f9054e1cfc3a084f10122235c27c89708123159415d89a70d3a059c01f8df301ea03cc4928091017a0b044868bd5193224ec2038403006a1f6470a8367836635d2153c74907ae0adc02d81e90c6a18dc01285f90dde0d9c39f874109e213e415d88d502ce00fc6f980f312460b04485877d0aca0a9a1b3c05b0dde0f5c15b81e90c6a18dc01285f90e7e1d0427884f9057623540b3803f1be62c4c49180bd0582242c7bd89230ab221c445885850a1e10e4683835502720d9c19683c90ac609b413384831f8a09647034f7b87ae1bbc2fc873f09f223543a084f1007e37cc49182c11216156458982a7817a02c434b86f1054e3d667bf8aec9bbf0b045bc42a78a0a0ba40b3803f1e622c4c07a8923017241940c78d9112723e041538a6b035241ea6c8ca2d08be42b26a5c21702f90ade15b89e380b607a401289e319db266c4c7896b216226124f1c9e31326260c5a3896893c717e43778fbd07ae2f8c4c449b19fe6253a37cc94d1432242a15bc56500b607a437c82b71336263c4ce890713c6252215bc6f900b607a401282b70f9717e43e542b78dde17e4012873f0e8213e44d889b3056e37cc669c2cd117d214e4688df3123d1be6429805b0f6607a431a8637004a17e439f84f10df22edc669843309ce15147e28e41085e100c0cc85210b5e119409e81691c2a02e482a4cd38a0a2d3e2d38b05885e139a429c05b0f6607a431a8637004a17e4429873e90f7040c05448538bf213c43a082bb0df238cc3ec829909ce2edc219842f080641942d7813d21591f660cc818f1f8a096450d90a28df3150425c85a68ddf25bc1eb8970887f419c184405b80b600942fc86ef0c66258c6698565087d1bbe02d843f004a23d480786ef0417082c4c646ef8bf2159c2b587af052209ac3778f890e891bbe16d82c511b2249c0b38373209d082e012820a887f016c01285f91ef6016c21f900f0e5a243c4b987ab03d2265c4cf85430df20c44199882d127a12f413e85ad1efa3e8c0b388f511b218cc800443f80b600942fc89731b221bbc02d900f004a10fc6ef8fdc887f016c0f48997201e1bbc21f899f0b6625cc4cb863312c60f942fc8b4f19da1954429887b0362018c0b2883e887f1ebc21f89728ddf016c4b98b05127a26ac80781e9132e267c01285f90fb2243c18c827d1f4623d4319896309ee0f9459d88d90eda09cc2fc87af1f8a432c11382350dde33b23ecc05b12e600942fc8d9100b625cc582900f03d2265c2fc87af0a823f140d882711a9618cc865896300860f943ec8cec9a97403c7e282710a8206c43d7805b12e607a401285f90c7223d425f8f7d1a96059c7ac4d4b98320f4a21fc0250bf218e447a843f097e059c7be8f58960b016c80781e9132e267c2d98025160a3ecc80f8d4b12e5407e50d901f1cca3c6c42786732121352e4d5899719e6352c3198b4f12c53ece02d897300b6403c01285f91f660cbc7e28d909f67016c7d94b05a01e016c01285f912e61cfc27c88d9160a36427d9c1e9004a17e46c8852313563ecc7b68cf30ec13df627884f91ef9082e2fc902083a3082c0c981d0a03f286c732884f042e2a8c1868145020627bc788500f83d2016c4cb80250bf23e5c39f863312c613dc4b94fb38a8a3f144f78fb3041e1acc35a829102120c327d9c20f2056359c72c884e9ac705346b146f98a861de437c8fb310713f7e12783089f67150c7d9459784d61ad42cb47d99f8a09cc2a289ef031a1f6441f86691ff243340194fa3830e0b441444f739e360db41e746ef8a0e3734377864c9b8b003c054466985d206640fc405b8cd2009402d86331ee5016e2fc86690c66016c0128dc50e7e1d0427884f71b921cb46a08fe29b8b37142fc86690c66016c012872d0e7e1d048078fee9b8b016c2fc86690c66371401286330bf23e8c3b64dc387ca370a7d1c5f90f523e8c41c87791e2e12f44f885a69b8b00942a1876c803f0b8c5de8cab003d2d4618982cd073d0fd6498827d1205016e1fa805b0cd218cc0f485f91f1e00946e280251f1e407c6228fdf12b626645a8896aa03f3f0c3be4fdf8efa1a8c7dd873e9fa716447e947e786d620ea1fac1e90e6207a4334802507ea1f9a3ecc8531ec10fd63348633004a17e43b687d907ea3e5402d8669004a214c3c083551ec222cc4968d9b12811bb613786ec8fb30fd47ca805b0cd218cc01285f912561f644298d9b0f0224fc1aa8f6184e60ba43d781b10795) (q (ReplayFast.packedGroup 6 0x17142fc81cb0c621cbc3b686c9032e2c14544820507fe148428c81430543166c541420589de343c6f14197804a2cdc70a90bd1b11063602d80890b8a1db439781cb004a17e43c8879b0c9a1e9c7c982a1040a065c0c69056832f016c3cd83550f221e9c01285f905f6065c82b42fb85f63b123b6c6c71951072e044820b00b6274c0e585cb0eda18ec57686d31a1a00942fc8433159a00c45ecc403178b27c480a476d811200942fc86310ed92bb624f8ede959b02545ec852108e214720e5c9d30112171c02d86c70d9232ac31885cb01872bb42198e150286030c06380310a42072c324817c951739142308e65201620024e9c05b04160d3c04485f9195618c4012872f1a91218e2039014886b117c431434f9e921e6a0c1c79504ae2f12044cc3b004a016c2fc81830f4e02244b8894f0e7e2f044e984f111ae3504492418d832e0e1c5d240898306364401285f9031a1cfc012805b041618dc31a87a709e23114044834f0f361a5c80a85f915150d3e278805b0f4e17e401287410576016c582901509d20d3c02b8435085e09241c38acd03f226cc0cc8fc48113266c4c78949011224d20c6c05b03061e9c6c880250bf20634364873f09e20d3e01284e91c2a031c05e8fa4844f2094113834e9c0f251c750891c831b016c0c187a71b2206343cd4ced827e0524079418d841618d431b802500b617e47bf850515da2c14219901500ae385421a8249070e1d047d282bb136606340c781f89007200c7ce4acd8a3a16a47208163011d200e3b087651c86199418a894c830717e47de820b1c0e1a2c0c18c451b2218d431b80250bf2200c67686971ba200942ef873f0f960ff42788acc9c0f082c6c8863500b6381c3648e5c9cbf14740a184329cbb17e43e584a708653896174818f0531381e2fc8e071f7927f622c89fc973710cc80a8e4108062e6a703c20b1b22200e31b805b0bf2200c3cd4dcb828a1e6a6d8c37906f62e926d3c26d0791200e3dc837906f60ed41d8800d0012023402a800b100600bc00a85b31f961cda6c8c20b0c6a00942fc840713e2139a6bac385200e01ca683c96b20c6432242bc4710a410bee3a782fa83a30cd40e845118f3a215a105c0250bf2016c10587a517c5082e02d820b0a2132ae01285f90ed914462bc85111955216e42d89a28a231f64219851109561afc8064cab8af21f6428884ab0d7e2c147124c3b804a016c2fc8be397c61cfa5fac3870f252f8e27890150af238dc2744bc587122e92582c5790292051458285208417016c2bc805b0f4600942fc873f0e821f2c278820b086d2d3e7c8889321063d6c42d865b1816250473a8944841726b4319820b1a82397c48b4b0588663eda519c1650b59286617783d094070e0c54080748f9b3fc43e649e3a0d6043242bc6b10f210fde23083f68fd7258450190c28fb315e43c847cb804a2c1439f44ad817200c2105c0250e822f8c72f8579215d07a63c68f130a4106362bc8509144202e4219405b831a016c1054091841e12b44fd884e80b707a40c6805b012218d401285f90f96286439688d91cba243a3e5c18d133e016c4d4809112a21cb47ec418d804a07a40c687d90f9500062d98a33000216f20c6c18d0fb200942fc88570bf200940c689e318751f163e287ea93c717e4012805b03d218d404887d9031a2fd45e289e317221d0478084f105a623143d68565169d30ee5828b9097eb150c61d8bf512ce33d44644b05935a2c144644c3b90361cfa4f1c9e312dd2f1647f8bc5117d2fd64068b0597c623324f1c80d11a926b627f84f912cd215e4838e5d11a1206e48184ff117d1be647c82d3118512b61078e58831b07a402d863501221be4012818d143226142fc89e2831b00940f4805b0c6e18d404887d90df22c140c68a19019617e42568be30d3a0e3c4b6892d135a2f5486044ad8bf2261c4818741135a0b042ac90ae831b00942fc89f103d2016c31a80910df2063441680510a8e11640c18481095a429a0c6c1e900b618dc31a80910df22864177803f031a215c33e881f02c203d4079811d14d6131428f851d069a206a42bc18d160a07a402d86370c6a024437c8a19007e060c5fa8dcb08860ff461d418d83d2016c31b80910df220a433f826d031a060c0f4805b0c6e18d404886f9143200fc3ec80250bf22bb45c8874110ae3f8c5e680bf1956350242bc2ef007e032c2798857120602e416080f31db242bc655c15b1fa532660858076960b016c01281e90c6a024437c8a190bf22c1250cc7ad02ce142c6d846f98fb200942fc8a19004a016c3ec8c990bf21be42fc8da70bf23c044a08be3128932663ec80250bf21d046f989b29433252450c8906969725241668906960b26245f1896e93c72f8c4b5487b8a160bb4053816319091f6639680918122082c04880250bf21d043ec890f10a73fb4169887a8fb3009404885f90e7e1f6446c84f912e51f66012805b03d218d404885f90e7e278c3a082bb09e226ac31b8167007e3e2407a80f3014602f44298ccd0fb2139c5db8403215a00d2429c9a9132e26ac332816710a5278e2fc874112a2274c16c892710f737cc46c48538a0a1d842918b050b51024604889e2856f262c27f88d682730f5c4c44091812207a4012805b0c6e18d415b89950e92263c4c9869d0272228a153c2a712d104e62fc8139120a) (ReplayFast.packedGroup 6 0xc3a86ac24b048e17ba421c24d04a217ba0c9c1931085434e10786750c99215e0858857143543462f5870e98fb017c63e50cf88be1b0c5164c078936125c5d1485790ae301a866d0ad00ae275c2f74e8f82563f7c74750c384ae1b52860c033006a17ca85ec40f13b542c6006800b204142be03e807b1eae14626a8cd51131942b62f98b370bd9428e24d84970bd9420e2f7849f0be541ee24885aea0d71a5c1e3418b80c215040c5505ba07a235a82bc311198d2d56664868c959734645aa835b1595415603c807d04a22cdc187830703fa040c2ce504f8cde3ec212cca1b0422081c12c8074a09705940975041841e33ec328503d91a223541eb88ce9e5b3cb44a4502f82660e82816c9271f0e247a21dc43b0212401c62f8072887701e403d843aa05726a433289969d0f241c487890d1d0e2412500c05f00ba1a523c5c78b12d520be417886d115a2802413c82710ca2294500469188fe1a42810c035006213ba80fc269037208022ffc99d132a16cc2ff4fdf9fbe0c3280dc1ab1135403e4a28ad11235402e32d8908a003031c70a485b8eca331c42d865b1eb53fe613482009fe709ec1ad82bd05a93f6e0d28f809fb326144c7899d1cea26622ffc5ff1469187627384e907fe3f2a302c605133623b430e895a9ccf1484733851c85970df41654b79857a2de27e9c19b0bad3f2e04785209f67139c1ff85189f4b08d41a94afd817e2bf27d1c47d07f53e861188fc6993b32745724df58c0237d27cfc45f0a3d392e05180b5012d35d6501800b1f4e35d208ec11d12d5281e34a8bd9140d331602f805d0d21213e725884e9447288c1c94c3d80aa385461e8d6083d307a432947c58f82086a01ec03d0f8a00ea2eec27b057a17747ca457f8afe0e143ca42c991ca0b2448b8cc504f6226a50ac3851ae9280e501810b142935d60848c5f00f215fc6ba843b88c210ea501c6c9042a280c23086529f3715f409a845f0d8e27ac2908e4517b20c143274f9787061b246a34f958e922f427c8c3231f1e1d927c3d0411249047608e89728e9f1d3c3aa89aa9e5b3cb44a34f81840607fc12381cc9eff0b9c4f045dd8bba226a7bec9ab17c61df27bdc93717a63b1262ec71318ba1c325e9c37917a53de63378f92898b11e42624f6b84da066c5af4c498a1612fc6244aa989762aa204fc09f09b10c9635383249c8f385472343bb8f5a0eea320c3870c8127962c289e481ef053407b4f37804a3cda530c02514c138fe19b8e3e952f1b043ec8e2f152e1e442c180570bee01b412786531f2611cc7604e8f82163a3a680c0251ef1224e68088929c8f015472343bb8e5a0eea4f8c2dd13e107ce20881f293e70db44f94f5982863e827a4c0251f2d1906366864093cb00944f240f780f203da660c73d1981283e3238a0e9d2b1ebc74a4ad58b022b52616c0251859165e2cc85969677140459d4a618ea62982798c2e11e611cde30787369dbb15e476e4e938f5e3a4a5efc02517bd22ce01288b295af009456b4c6d838a31b25e3c025178d2fae0128bea9bbf00946ef4a038d92280a17dc57505f519a613686689e4b3fe4732480d804a2032789c56f1e492c062848b0095b7009456d4cf5804a33d266dc1c519b534960128d24978300945e04edf804a1d124dfc025137d33de17c8cf69d7f01f475f4ba78ef63e52408c78f174d0f6e1ed8810956b08d455a4b5f85de2d7a76dc9e71215397e3378f9e8c1b1c5455884c08c0f181c2f246059cbe183430288f09cbf257c30388e29cbb05fc58f4d07a0c20f8c32846ef8c761e6a09cc98b1306261409c898c823b1bbc4b440a99a0e2672049c093023a02a2721cde31c86155a6f1c47f1bc5390e096812707a5378e23b87149b3f1fdc49a4d999c9a26126c8cc0b12913526562890e9953421c4d44c3b84a607325f1c9a70d3a26aa5ecc47f0d292f160058f869737302c4a84b0582ee00ca566c9331eb63e6a4f8cf5f205d274e4e984e893c740b449649d389ce0ffc39f48739d46243a3c5c96d0d4625ca3a0c7910e821e523b6c0250e511d065768bca8543424c150873f8a323b6c29044338f421e52061c9fd10e50226044872b01850d2e2fc87468187082c061834b0c6a016c39f85190936146428e80250bf210cc720805f17b2119239fc34b041618d4061808900b615242a380250bf22bb44f88b9a86970224012805b0bf21cb43c887a120ae016c04487910ed6082c31a85cb004a17e41a589f1177d1c164a582c3124118ee03d8fda8b970e1c3cd41cb85b222fa061c0890416030c3958636832f047c03140c38112009402d85f901861e845f140c380b6030c36486c701121cb40cb851d0a32190c0e58704869710cc72f8e148397072c59b80091c2a203c15c878b0ef1072e75581431cb5065e044805b004a17e43b58be28187022402d87910f361dac3b48d990a3a39944f68eab0c9a1164825903313c5022604481cb0186009402d85f90e5e367c2fc8025032e3522061c0890e5e172c2e286310186072c105805b0bf218ec0128aed17961b4c6e9825104960d2c11b8fc50a320ffc5e2463b804a1e443d3873f0e8213c46e48d411365081603d80790da5065e3d38b14831b141c06440c3839602242e3820b00b6065c31d82050b96063436480c285f71e9c6dd42058d8e117c21a8fc50a31065e0c6805b0112))) (q (q (ReplayFast.packedGroup 6 0x15e442b90b10212439c0098e669f4f0e147d3800d2041465e22f86c7228a14840808a4c9a271e6c6898794a0e3445c61ec7a520e101b665786c1071201b24f5c29b070204d421d8c3c8edf27f42ab44358d8e1e4422f89eb21121dbc107864e83d332bc36083850f2201b422f90cf086a07a28c7c0251346269c3018c589db32d7c0bb81cc90531d0c7b888291db1462e49182c11215461648d8b67120545fe6168960a2f7186c7b85161a2f615e48ac896f17be45828bdcfe30e85456635b9158a2e71e6c3ca86b70f71458e4c28b911305456e397890ca293089410d5129837a3a72890c0bb2251446630c861b11c5440e16189bea1bb44644c94d318f2234c403b81b70bee125c857c76b0a3134c685790dd217934065a7914913252d3e30d8d308fd734044c9861512bd1da6008918a863f15e43b486c90b961fac3cc8ca10f222d3c7bc831f220343ac2798985123625145028982a1d725ac4a0891712d228162fe8ea0867324b42798930863f1da43f586c9063e0ce42bc85cb0f3232847bc8791140a2d3e8ad86f71f251fae2bc87690d920ce4880476986720c7c03e857923221da435f87990b961fac8c3857900fa4644502d18501511fae2bc831f06721da435f8ca104a61e6403e919100f245ec8788a4708163a7c7b88b4f0fd618544ca47698af201f418f833900f2440c880808922422f2c59b87691e0e3aec7278c41140a41b603e90f120da01d2502cdd122ee139c2868445171201023b4c31f067215e48819101049601f403c8b37224202248c8876912de26244cd8923222e225c4858a4911e2182c7b84769863e0ce42bc910300fa46448b189e714090ce62bc831f067245fc8b986c90b96463c39589af232a1da48758f7109e213e427984e9017223323b4c5790d921e4403c807d0ed240ca8cac94123273a8448b50eb80f243ac03a518f8af20ce48bf86c91d6e1e4412787690c9945fe18f807d0af2463c3a087a12322464c4b78989129a3dc458889af059a45fa8c9c07d0af20c7c8c8918f0e821e847b889e70e8626bc3978b4aa32313c421b901509d2100c878518f863e01e403e85791d6e1b34129917b21e2291c274840b09e21cac8c6d109132646264b791199166257a884cf711a03183c884431f87060c7c35f8ca0863f0c7c1c1807900fa15e46508795166e09443dc91190af24384680918912de248c27991170e5e225c48551899a020c7c2bc838323121e543dc8b47122e0e3c62788e49a0346241c18579063e401c8708a0300f2259c4c4917d130e00945f98d0107fa3b8a8c4c3830af20c7c8708a0312d6328435f8a0490530b044de431f8af201e403e83392312463418f8f3f166e270c15d8b11231d0c7e8c691890af20c7c19c882913662c444d9918f938e26228c6d1890af20c7c8708829130a2d2c588518b88063b8a8c4c579063e438419c882912d623fc4a08f0112dd461e3a1872f136546165c88743123a460e1618946a3032cfc8bfc72f121545f64c28603131128164c2899b133a39244cc49b7858626da414c38308650ce635f8a04863f0ce412c831f105145ee00891770bed45e61618b10a2ef0f747274af99c064332525cd8914962be28bac939168e24d28b9c7a117a5278615d89e11a5145c6605892c824b0f2c1e88f1b036208d40928350a2df458c4b7516d92d62e444b4516b930a18244ab51699ee2459e88d895b22cb18544c7516393ce25aa8b0c72f12d13d5e3158f56a2bf3dc48aed12512b618644cd515b80f201f48668caea25b1bfc896418183020f3a8acc7a50f21455e3a18b4b22aa2e444824efb837a3bea89fd13f0a4145565c88fd5119d454e10d848aa2a300fc0fe514f9e1a3012836c38720d94536173803f203d452e7868fb89e1f09a478751498c2e23c28a3c8f30cca23c2550c995154226728a2c07b08be393a880d1010f350bce17981fa9d63417475888bea28707740e35141833607ea89fc49707ba399a514c2ef14510c7e1c185e884b3096418f446ba20e3dc2234c46b08d2162289ecf71227641743a1513b9216183c48251398082111289bc4f10e8540c673285190a3a116407e89ef206144d630a8f70a26732843c8837b0f7144c64ce89e7134d44be732851d082a050c5234f679ece247a896c2450c9944ae4a4899d181624d2894c2e10565449e30c8f70a24b180c304895e9b9708146e551238c123012890c7b90e81447e1378199040544763028f70a23717f43048958980f180c603511998d6122a88bc9af1ee135a635f8d68a22b0b34602511384de080c119870ea22326745c889949ecf2fec4a44c078c32256a377c57900fa104c3778f67180d443e20985eca21b0aec3a1510b9e561d0a884c61912b1441e4d3860f1329441613683c903b608da881c6cd1d6e44063c883790f7143fe47582c5123937663668dd8a17b42f40064c2982b630a287ec4c10e1d43ee4d98742a1f3185430b88e2a1ef06ec74e50f59326242c879cf6511e143c639f84651cce017c7204f57837617c2377c6cb0ddd301e7278f57180e3f022bec57d152943be3628dd8a1db2e3c63c50eb88c2393a874c6c50ca5439e08490e5870a437a871c3831e3d43861c18eb6990320a464050df80f21f12597cb2f0015437623d83faa1b7088c10d50d9929e0d6c49250d7893a12842f647c58f8a) (ReplayFast.packedGroup 6 0x845768ca101ba0ddc054834f232e0384044807b063e35ec0b68a4709ce3b7469f80bf055613c4228848f10021114020810d0a3a391477785570d2604ac0c9410d80823f24407810d0fda064e38781ef0532455a0b6caed19420ddc1a7919701c201ec20384971002393c28c85210e7e003c7228eef1f920404398816d111e0b8414c80eb03ba2b72070c07b08261bbc2288edc81bb15e4010800315da02a406e8a6b13da4514080876e81bb03742bc802100062bb43c884210f4a02a40c98a4709ce13c418080e10a12023c0e8851c81c315e4010800315da1e4421087a5060202240c98edd08b6114427384f1148e037465083b50762200407080b91f821cbc1a5819104050d2e3028746860315e40c984e709e2000c06e802115da0c7c58585ed0e5e2ec41a54193800602a406e857900422bb43c884210f4a32841da83b7076201ec18f8407092e104c21b80891002393c28c85210e7e003c2918fc9039a064c0758045149220a206ec5790042000c576879108421e9405480dd08be27b47228bd90c9503762bc802100062bb43c884210f4a037427384f1222e0084001857915da1e4421087a501ba3b7422d845109ce13c45238ca107560ec4054807b06021424771808f1dae003c28e8e45227a0a645b581a08603139c523850d017217dc7e085ed036e18f206ec3c50041000e0548021063e15e400189eb07023cfc8038dd70d7a126c24f85190a42291c2738523020602fc27885570a1a11ec88b872f13ba064c06e820b91aa04d6406890a81bb0e043a189e705763c745de88ec800702a40108579000603743638e5f187d037600180a9004215e406e84e709e204d41b88ca11bae1af424d851903a31cbc2918829032725c44b687f912dd04d62bc800301ba139c278918681c718842f640dd8152008418f8579080e127c24b8413081a12446508c3f0a3214841b8820b1c8a2c9c08184290d1a175c387819104e9000e054802100061b1c22f8a6b026a3e6c516810302160c1403b89ef13f5000e054802100f615e400181d109ce13c406e83711942401c8b686bd1dc639d206ec57903a2139c2788a47015235ec010807b063e1cc44ed8429001e032477180e301ba41a40c984510a3211dc25186bd1ce9064e7198299193a064a0e8c003188a02a40108025063e15e41fe8407093e125c2068491194230fc28c852106e2082c7228103060a10a42ab847f0e1e09d4398818f02fa06a48758fd92236178a001c0a90af235ec010807b063e375c20986cb0afa42f41b88a4709ce30fc214800f19fa05dc06485ed0e62038c06e81d105320c040014429863e15e403b8a1b1c8a086c2d18c811cb102a639580a888432bb431d8ca0815300842bc8a1d0152117c21a8edd078b101c2098856815300842bc8a1d015226bc1e28741215e125c77943c58af20f140548021143a26bc79f849f1de50f1605480210af2287403d831f078a2bb43a08b9919410f16054802100f615e41e28421080e291c771808f143614843b5849b0fb11086286861c878b00841e2850910c50f162bc8021143a215c054c0211bae104c3658a47084215e4010841309ce13c42be87a1063e442c20984e7148e1b2c50e807b01721424698863d0bd9008618f85790cfe00840548a15086602242888389018e1e546898aa5148e13a43988a8b100210a415982b905c60f140e4814f02ee03f467d85d68a2310cc05480210af20c7c33f87df151626b42bc831f0cfe008421987df0a220dec61e916f0e5e20a270ed09d13392a2e50a80bd1ba2291c8978a8b08291f7e21980a9004215e418f867f0a220dec61e87df1c3a26b64d688c909e6233270ec0210af20c7c33f84330a220dec83848018a1a274a3efca15017a3744523912f082a39145ec88008a2310cc0108579063e19fc0548a151a263c940a48a4709d210542788dd1221510ce0108579063e19fc0548caf0d82052409f81452266356c52384e90a42147428684590aae04ac73e8ec7067610dc022910d01d50cee0db87de815315e418f867f00420cec2198f250152052452384151ba213a4278838906f6442a219c72b0af200840548511063e19fc4d78433018e388c2744a57817a3dd2219c0a9004215e428889af08660c7c33f8a571eea374605e8e1c94af02a401085790a22215e4d78455886e3dc2054c579063e008433f8caf152e1dac75540218af20c7c33f8021018e3e9c42b9191221a0aca010c579063e19fc7d38e670f2a328401086d30f4a215c8c8918701523dc42fe8acd132900862bc831f0cfe3e9c7338ca122e6115414d8e0910622a9401082fc88ab15e418f867f1f4e399c8b9889f1ba2328442b84551c923b7452b84e7207e02f40a190f10a1a147400986231c8a1a442f984452286175a724c45510ae15e48c8831f0cfe3e9c733917322c2227c205872f1e9a46148448e49112e248a844c89712413926724917e88ab215c2bc9191063e19fc7d38e6722e6458444f8e7508163b7452b813d017a050c878851d08aa155c096812b0e8644f415d8d1b05320f240ec8a3e9ceb44244d38989134239d44c94fa78292051489f8a469ccf15e418f867f19420aa43698e671c1220c45238c751d763b1a733c5790f2a1e8442b91910e5a43ea33fc00921610cee844867f041e0cec72c89fb1f4e2a8c8104857863e)) (q (ReplayFast.packedGroup 6 0x181605e80b9016a111c31986310bf21424177803f0c0a059c06c81610c3a38542be83eb0062063c1b346598cd2018a30ecbbf0afd181622386311f5a02d405e86330bf21424177803f190a029c2f183eb20ca063c1b38e15177e047423a856d0c09016e001805a8c0b12e42218b230b5115fe08e8475a16604e2223c0bd0a12111c2bf8475080e385223ac5090afe099c5af818f0172100c2729020888f02d428482ef007e029c06c85a320ca11d420184468b47004c0c7872f15fe002c2038b9688eb41941f581b100c609b42d140b58a120bbc01f862b0b9602d470a84090892125454940b58c560bbc01f841f0a1202d40a4815b00e6321420280a70892111c23a85e38362369c03145cb8376099c10045a38b3608041e482af0399166e03e807904ce080402b83c88aff0bbc01f8c850892111c0b084750afb06c455d80628af3063c0da81fe8ad302d40ad8cba885331e40de8b8e8843125425085ae869f02e476385f6863f13a405e867e8603244456288f6855709ec3b642a1a16625ba09ac98d01c342cc4b9406d9d422542001c0e1000615a40368bf9026908ae33a8bcf0e1904d6070806d000615a460b80030ad22a2412c867f0292051409a41e98576271a09aca83148e148428283fe80db0384036845f026a000c2b482a0826b117c36380030ad228b46d7852120263262036c0e100da04d20e8c00d178901b6001856903a201b40f480c70cfd07b670a80551495074636485ca80db32bc1c3806c826b000c3cf87a70f46038409a81d10852000c3d187a70f3e04d42b4808903d21cfc23081ed124a244c488891f062a180c52b8e150d9232841aa8057049208ac5e441ed800615a43d187a70f3e04d404481e90e7e11840f689490c06295c70a86c91942015c124900911c208ae4e382bb13663cac10081fb0172063c01741ed83d202c401282c31726000c3d187a70f3e04d416189c7126907a600185691506291c282859b1cca10520e8c0e100061e8c3d3879f026a10a407080030ad236b40e88917185a24520e8c0030f461e9c3cf81350ad236b40e882ab1281074600185691b5a07a413f81d083d30b0c360802503d2315475081a90bf217ba0f4c0030ad236b40e8d01117f5063656c8a7c826b000c2b48a0303d235d450a800d0012023400a860310690386001856901c2063409a8aed0f2104d60708135000615a45448fa70cfd06360708135000615a42bf810715121e4433f89d7202e126c52385071f95013e3308663009d041e1c0879481c307b409a80030ad21e8c3d381d1031a2684115831f1296000c2b48dad01c23eec33f8bfb1f4e050c0838921148e31d4763422b80061e8c4d081d10f4e15a408581090cfe15e41a78300831b04d40c6822a863f372c33f8a790af90aae616893e8457074400187a70f4615a418f80891b9619fc5768421194237cc2be84f10a0a166c0219093092e291c15582af045644722bec0030ad2218c4e9431f83a2000c3d3856901c219fc7d38143020e2a0c52384f10a0e3b1c63a910a831b074400187a70f4607b409a85690216042433f834f031a125c8498523063e000c2b4813503a2042433f810b069e063424b90930a4607b43a587a30eba15f48c08ff6869f000c2b4834e8afb000c0c684971846424a2bcc4131bae0e040c6451191c20b6c46244358e5e247218fc7f9129907b609a80030ad207b454487911f4e19fc4eb849b202e2bb452385210a0e0e0404741ed826a000c2b487a30f4e1e7c4b889a7063e267430181d11b962e940f684211be610ce46b83b189f23dc20f6c0030ad207b41a7c3811e7e126c24f8d0f21250c7e00187a30f3e269c18f897086970b5c56b4135800615a409a82599ffe2a22105c20b12dd07ce366879083a3000c2b4851d227e166c273413580061e7c3d387a300f215a40f98df3070e172c75b82551d760744836917709ce13c412c896f11aa445c397813484b30964001856914f2139a12cc0030ad2139c278913083a307cc0018df30f4e1e8c0e8821d92de25345e088d483a3000c3d1879f03e615a41c38eb70b9609544e182bb043a074412c421d869e269a0f9c0030f3e1e9c3d1821d069607cc21483b1060110a6012800312722534491827f05862e145fd80b1078b13c454143b1804a1964895860317e629e41fe90148327064c48b41f380f201f4001856903e643c454184f10a0e442a1a5c925129e269c161834b069f271c4ce434b92e2000c18fc5691b5a45fa10ec0030f4e1e8c2b490e1043a2684180c70504b3271c4cc421d80061e8c3d3879f0ad2438403c8383200e06341fe8ca10d2e08744cd85b704b217e44d7860b224a23c4397896f07063284125890b101a235401f905484b300942ef421d80061e8c3d3879f0ad243840e881ed924a26744a78a1f134d06360018569148e063427341d1800615a43fc8cd90a460c4412c4193936a3a820b6c96f220625a2086c60b1dbd03760ad8a1881531afc5fa402190620fa2001c31f0af20084054800315da328406e834f06ee465c0708089021a05b45238edd1a7e02fc1578451091e116c7e08801032605f410e82230d0a1c3a0c9c5d5032244e20b6c57915da32841bb919701c2022403d831f080e125c20684911c9e1464290873f1c8a2c9c080868d0e1e175c13a81ed03b20ad2086c0030af2) (ReplayFast.packedGroup 6 0x392a5e4ce2500e63b1c1ef424f9d86093c5e2c36f00292f0e6168962833b017c02e8341014e067434a40e5879203940fc41e583760794614801483e307c41e94bbf8bde420c36a4baf91b20b1c4934bad92462e9616388d495b332f456c4b9989de13a4205850c972733ac3be4b858c1e25f25b5c14d188d2bc668a8ad99fea1d0a03bc62904e607ea03acf5f04f101ce039807700ea00522d2c6430bd915fe0a283c880db15fc337899700da16922bfc6af0c5215fc385806d0c96356c6c6457f80da263455d89270afe1eac4a882c310af2c444b9457f80da1ed42bf866f132e16964c68e0b0b3f212c4b1457f8c5209cc0ac806d0d5e1c3c2f684911ab613020acc6af0ce61c3c236864a80db18a4357806d0b4a056433984bd0e1d056603687a90b4a26ac314887f0b3e195433a857f1576249c3d78951058618a46e385a510fe06dc2cf89ef0dfa1abc2f68c8b02b206dc578470981fa147a2cfc6af0e1e167c2ca84b7002a40c442b45a58f5e1c2437f8ad90b32169413486290d5e192c8518015027a13a256cc6af0c5217bc13786af15b2018c1348abb124e254416181b70c9611c4578c74309e234242d44ad984de18a4357805f15e22b643254af184d200545c1805f0c52215a036c62900da09a45788b2195de0052578c6af0c522bc42f7457f8a463f142bf4b058ce612f43854af1957601b4139826904de18a40db892712a22fec3578af10c961c2c2368ad895e313c44f7870102b234242d7406d8c521abc3868ccf0e2612dc43f801500da19d4357865315b32b646ac406d8c521abc38984b70e1a27bc25f866f132e21fc00a89630cea333c55d89270bde056430a81b700da01e410c8aed9e360dbc1e74ad99d7a3b02562c1670a1628a255dc1bd0c52371a545c6bb0d720052544cd0909dd29fe3d6882d079929e62048d0294df18a40e347e58a4e1f9252bc7a71ad529467ab801485e745441794a4b844609da524c2e11a75291e30f8c0494431adc6ad4a1f8f4615bc3cb42bd8a1600fc15e4035880600d20a0c38707123bec00a4123807e350405f8bc30282048a505c14d1ba127c689489d3037a27044eb81490569212e30a85a28b07160c2c080149017195473847fd805200ac5f4884884871df412187808f0b0bbc5374783802a15cc5fc47338712005226ac63b0f2612843ca432b87ca231a146c7850e2e1e0a12cc56f04b10a2630b8bac84430a34144811704420caa234c46909ad002602a800900aa1d0a15ec4bf0c66112200ac055002907b61398633190d074615e84dc811b1354146407f857626fa02ac4f10016282a017c4bf088500563a1800903da01fa004cf710bf20aec006800b001200bc02a8015011a279c30581d114a21ff200ac5f9057600340058009005e385402a89f10ffa1ccc0ff8015101636241608a65109527c6006800b001234941628d8913e2212a0f6c00d001600243a18bfb05ae0b340f6884a943301741078ee68b4713ec7b840b98a0a29fa01ac509007e0bb405e80b90b4600d250ac9730a6a26aa501c0bd01722cbc01849fb89ca052c85645bf89ce435c856814b09d506160c285be93db14945d749eb9da217ca4eecd6d1ab602f46d549d3938210440de8625210644a475d90c118ea3ae480049a189fe132429287431cae13620b4c5a70b5e049c0b4484f87ee213a44ec89d000622e2453c74d10c7249c001891890af35643578ec10c9520a64a28829123520d6567892490531064568480f861a0c1c0a2872090030d5418387df9af233dc81d47d99a3224923e8ccf313551dbe4bb897f0cb625ea3b5cdeb09b625841f289948e8f24641ad89428e83253c29589408e0b435459046f38e761dfa377cecd1ef919a63e08d0506111876453903b0efd178e3a8875312f515fe76687608ad333444bf898b0a4a25c22a9cd41056a0acc2b8856d00ad138e16084658c2a3d2a223d0a308c910b654d89c106ea275a112c40507da11120d2c03f05de172c05a82730e662d7c02a815b034a017411982250462066c88283d319da052407580ad1d9e111c2f5842d2225111e22286f31a05069601f80b504e60bbc3998b5f036e111c0ad8b330b96018c0d284e3160a10141f684450aa603741e98149025203aa2a9c6f31615138e17780a10ad1111e02f8061097606941f8868d21a2111205ac50901690366177803f1db2080205ac0b505de00fc0788a290146056c22384e301b213b42018a2089c7111c05a8af0888f1cb405a803f1626111c69085f90c6218cc31585810afd111e05a8a2902b600fc17780f10146036481b80b509d503660c78367001502d639680d909c602f405c80b5088e016c28485e3021e02fc177803f0aa61874133825303f219a40c7806300620fac22b8c928c3b38541ca8407065a0c34107821700c600c41f587d08aa70de45df8e1489c703642848447016a18c405e80b90c6617e4177803f0d16138c018861d031e3ed47d6834d06ce38545df811d0aa6128c2b684748c0b160427344e38a12178c05f80b5088e016c318803f0026100c271844307d606c403181990cd210f40e645e385de029c0b08c8489c73ed41ef846d091e119a06cc0bd01721424177803f0c0a1874201844309c6142417780d9190a05842be40d985de029c06c85e28c3b00c40c783671c2a101c2218493176d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf341e58127045e018a300cbb11615154e1248f4e857f02fc2a941d5934e1d34764800312f906ae0d582bf0c020752733c52b12dd39664d48e57804a421a58fc187163d07de20881f69ca305348664d71930a35c44c64df791f60d6c487433d882217b20f9c795152a07cc102c3850029041e67c8df7134502561c081070f26128410286d31dea0944245830f067a02540874e4f80f6057c2b88ef09c973cb44a74e49827e3bc2722d05b11b138564b9896b0e72400a6fec5811d1537de3ab897e9a6f1b1c36480148bc7178c3be4bab9a6e2eaa6fac54b1059278e4f189729bbf09ec15f901a9b1336244724dbd8ab621da6d5c07b00f21b626c9cdfd0fae02a43994d8990de24b26bdc8df04fa236a6bcc94306b224ba04bc09700e51f5e3eb8b9b055135d63c9814d0f2135ae1bd83ce818304841844031818200c26a1cf27126e1d6c4bd4d3f87f21102698c255048e1c3268cc4a103ed343e3ca837b002934160b387af07a531b644780bf177631b2681c47f046627bc346869299fb02a464c4cd984d60de41e840b7816e236c16988bd1a52349c15d802519b2237c3fb8ced86ee34ea66ccd271a520dac15d88db05a634ec45e4bcf8e1e0f04385457391de196c475429788fe2ad45e740b7804a236c69482bb1a4e0b4c2b987ad11e61ebc47887a711ea046446f8ced117a059c67b8311065e3c6c1988bbb1e6a0ac405b8297021e33f466c88ee99fb33f41588015166e351a67ecfc520ed0a5e187817b049a07243e282970caa331a67bc3c91a8633ce79c82b08ae722f40b388db004a15cc67683d1079a08b479c8025056233b61bb836b11ea32f608c88de8ae722f40b38573193e32f44724cd18d7a3cfa64fcc9f141132f645e81670ae6148c46d88f3197a0f341b58bfd11bd32f647988bd02ce1cd465e8015096e15cc0128ab519a20d541bb83a711ea41ac7c54cd1862223cc45e816719a20f4265ec8bd0ae6059c1ba8cbd079a0f44479831119a308b47e28ee88ae7059c39a857319a200541ba80bb079a0f441168ced0a16011407581291e6a0d42676c16716823d1a668c167096e141c2d8457382ce1cd40128cbd002a12dc2d885ad09e2159c2b984a111ce23d43a98ea914fe1a1c57a8e92993f0d1464f4cbd82ce0dd453f854b097a3a142d6473584d61cd264ccb1505f6326265dc1671943142c2d8432b865623224f5c9eb0bd9326e3d68778993315cc00a4c9384ea1c3a5dacb77122d02960528072884f109c7284b9b8ae62e6a5d3c3cd07a6092413b4b9b8aea00525b8c14b00292ce631481bd16720ae42f780c715152ce659c8b9b174e0b8c4a882bb121e2aec0de862906aa17cc2f79083219a319449e875904fa0c4c5b8828b02fe02647fe8dbd02f92e9e0de862921d92e6e0de862905be2e3c13c4b398c5206f420885f2941b0b9c59c46b58d661ad400a43af9d7a1f6a179c13f027a0ae2059c63305e5000633789ef0ce2195434b86b50c8a1acc35786e70dd6190c3588015028a04fc64c8b9b075e26544ce8a0d174e04fc1e98355132a2674492890d176a23cc17788d71bbe02cc2fe8875116a04540008970941b16cc492830d071a2afc6fa88f2875f1ac435786710c861ad4359801519322e6c7c6813f028a1bac37386450caa0d541d7899f124e324c15d8c9b071a24f413f8c9d157e283447a4c9d9a9224f264dc6710d6a191435886b3002a05143218c990619324e1e98ba6875f1ac435786710d6a1acc00a8b9b075d2e9e186838c875f1a5c3a48f8d075d2e6e01283550d2e0dfc5d38b9b06fe333434b83550efe24f25cdc37f06aa195434b8375174e2e6c1bf8ccd0d2e0eba5d3c9ab1fc22e9c6494c998d2e19541aa8311156a3e0c76680250ec6324e3bf89aa99071b0c64144638c9a194c239846299031e443c98c5118f3053400a4c5585c62a72623c37d193530fe03d807d0721308e4af896112b20f5c4ad4c17861a0c1c0a2839297f30e141c18014979f0c244fa812100c5286e7328a1b00e51bbe377899c8d57085c18643638d560d8c4ec4a338f5e28ca5e4c37b06f200525c2c1c11a1a17ba4fdc4110b4b139c2b681f789d627ec27341e591aa13e44b740c9935a37240f284f109d6139c0a5856d0ade07dc00a80c903d6364c2fc86270d8a430c60c90a083ef37240fb862b09e2079427580c51a36431214bcdf70c9638c4229801483ef13c40f285be83df188c0f5d0d7215907962058dc883bf2e144bb419d88e63b042d2411192ae156c4b140e5932e260c2ad897680670ba408880a30066067403981b7031e05f432285ef0bf2104c1098e23017a056c27480f3029a07dc072419d882200ce08880a3016a1cb40ce8cfb1f46077c36185f7036e322401941df85d2077c2f685f70bf206ec0f581e5002a388c67641df822202d4396819d19f63e8c321864501460a5c1ef8073036e05f2088c2e9053207bc0ad811103be0d3e361824f8d8a0052088c1ef02b6059c174872d033a15f42398eed082638941748015049e1b1413381bb21d208541e587b100060444763834f012d07be174872d033a15f423c8473053233ec7768bd9016a3e8c5e481ef17f203d25e4c2e90532389405a83d307922f245e7824f0d86194c76183710f62077c24e85a917f313c48c641df8bda077c2fb424f849e43a400a4bcf828a) (q (ReplayFast.packedGroup 6 0x1fec4614d199792160c3ca4a939c2a111477189391dca277e549840b1a32277a772c50911860b1c1934ee39c2a111449889dd118613fc3fd4e158816385268bc29b05820b1c68b88f9016a230a763cd251d8e23e276ec1bd16ae0b8c5c74ed9a12e24ea76bc40b20853b4648882bf08893b3e0b382e507a13b265e487949d8b18cc6264e8589f21d0a6a1c61918093426496892b126a2b4e3048f4a891b19dc24687598eb2350a33bc93b0232000c63d448d891a24a4396872b11f224cc1668ad31809123624687ad0cee24f4675854320ee1de4416834508b205f48308ec48cef1eb431f82fb1d0912366848553127a33ac33b893315a624b42468bc71be6230a684c677126624446848671137e24e2569c5f90c1e17f430a8939126a24ac3d4867115a53426160848d8e5a23e21cdc48d047a1f3a194c4f723190c9e3a189c7064e24d2143c88f0e7a06e46844117822e0e6c14383289d8f1cbc4998ebd8c2e3dc2561c2730f4a0ddc55286bb158604f47b146bb86ee0b8c1e5400984e612fc31981ed0e2a19c434086891072271451981650942358c1e7825700110c9e19c8dad125a13e44618d6d067215bc49e840b125a13e44618eb903de24cc2b68055017e244419386bb1272183c6028ea10582345c49480b511f10c9e05f840b1eae237c68b83269d7315c405e80b89c8f026404b4c7398ce24ca60ec279037a18a45c74445925a3074498891109e63ae42228c73126a391c3978b911265391e2798e4698e711142798c731c8f3f5447c4c73837a0b7c13c8b8f0bf242ca222cebd11861d7414284450e6117463128ec2888b13cc3a18f71059a17e44948bbb1d8624d48ba860904e624ac5af914d007e17442ea8e47096a31cc2224ec3885a2d5a75ec8c305ce13cc47c872f12663dc45c885f91d7710a449a4eb99262237c75c82d111f21cbc499861721653ae65888930983b24c4488893b0e561cb4496893311f213cc60e8eb911be185c772475980061d6275cc939127624b449884f30e5a23e439589331d6e0b344948b6d172224d275bc9311d6b2c444964ea985ce3a3e2848122983b24ec49689310e5642d449945538f3e154c60e8e8b97361e52742cf7b0d8e2082534c2d115ad293e527862914d213547284e7d923a183c4914e658f4e32ea726c15f0b59385628285a481f303e404b473d8a0e35022eec73d0bb90256001809490b73ddc42d484f8006213a048c0030121372e0a38dca9bef000c85342fd85360bf26d8c4f71ee10d8e3aa83629a73182c69c49e193c226ca6ccc24b225932a608290de993b1abc526410b80063e2207fc6c10c9501ce07f807281f303e40394105820a01ca062c0c500e5028605080728147028c03940ad821601ca008c0110159043e008810e82270044089400f801e043a64cc8e70a562392619c74112852f8e203850909d92d4e4b589c712dd2bce40688d0939b06440fc81fb0c62010a377c1510b5119ee4e38c050c1623c21d2c6770cde269c4ce8603074a10ce4a78433180919e62b787b888670b348ad42a5804a0a921d2c66f0cee269c4ce86031f7a19dc337899d001619ec67d8679074a1e9c337867712e2269c30184330cde19dc4b889a70c0645fc33b8cfb02ca009433786ef180a2494160915a8ddf141c5e680bf1e623cd401f8fe6874b25c44d3899d004a27347668af313ce13e446b89cd1356059428383a50b56156437743a586aa2ad4090812b079e0f345a982ef204a09dc10a83a495e72f8c4ec89aa939b374c6068db08f071e9c60e8c988e9f00fc4e646dfa1b226aa2e2cdf711ed154e60e83890f0514f61e985530799002e397800a875b28544c641c1a1de2bca005c0030cee002c32a81c1121e24344818e4d11fd0706001800b0cee19bc0e08767075a262c4b8853d09e63a2c2e2880d11ad171617389f0875b000c00586770ece046432a908a8383000c33b866f00161d9c33c865503820eb44d689e711a23f5448343ad8caa0eb44b5899d1b32267a1d6c603026a171430187b1004a046432a874f18660d5436f82ef0fee0eb470a474fa0e61d8a36fc655024a096c36f45c58c063ef21d7c98519ea23420e0cfcd134d05f67e283ae801719ec7e28cfb21261594005851d08c20406080807282331d3c666893a8017070433d8fc50ece000c67d86790cee19bc32a90930aca41dc75e86470a3a002c08d8eb50f6605f408c44158322414a08cc5650a3a004c00180250e5e06fc04785071f66139c2d484a508623d64177853d1952327408c88df126a1a747904119823223dc46d9009120d06fe27484ef0a0a10520bec1bf0ba205f20e0ce651cfa117c3218e85001607042e285ee9d0b39f433d8ebc9cfb19ec7e290929ccb19ec7e28e7d00e63994575846121d217144214e7d8cf63f1467d81011c1b159428e47679cfa159474280030cee39f467d86550ece040c706814d06223f7c663ca6b00291d9e3b18cc70ece28544e54e858e5e19dc73e8cfb131625c4742890c9d172d9c4924e858206225c4928a6b0206311c00a8ce306fe04b418786470e1139f667d81031cfa1aac096851c9cfb33ec0818a530cf619dc50d8e7d00e62ad47474e7d9436117c29081210216018c45b80729ceb059c28585a895e7005436180708e4f141457944d98e4e13cc26c4bb18562091c64c4b0b88fe) (ReplayFast.packedGroup 6 0x19ac65f86550eba3b543de87d10f4a38f425887428f7b1d743de876f1daa16143a1893700f619ac3ae85730fb232fc32a84b1058e09cc77d870f034a363426084770fb51ef676a866b0eba32fc32a8743096209cc3de4937926e005465f866b15dd24de65f8a8b0caa19ac7088b011daa1d7476387d1126e1dbc13587bd8e1e12943de4ed5997e13ec6ad8f4c9d8f1e947638f76926f19ac49b875d00061f447a68ed5197e29f654585ed082632ca49bc5730caa32fc3358003126e196c3ae87d90fa20d845458025081617c40d48f59096229f27acca8b04e63d5c3878d35896a005249bccbf0cd624dc1b68b20926f195465f866b1c222a2c49b83091e362f3c25d8d8d08ee147a49bca8b067a02b45778b2e8cd732fc3ae86290962431232dc9370cb624ca330c66b0cc2264244fc49d092e14622b9cd35197e1d747da85730fa2000c50f876f1602149c7ac889f1e7e224a7acc29b0c822b522b9cfb51eb2031c15c81bd0ae63df406382b3057636fa7accfb51f963df465f8cdb05720ac47ac82bb0c5236fc2b94fb59f96104c3ae8fcd002a0e243e88fb51f961d742098fcd002a05347ec81bd0962031c89b84e89fb334d42f74fcd9a6a1d740e283870fa217bc7daccbf0c523ed27d9cba3067a03147d94fcb8eba32fc69a8fc1096215cc5238f7c9f8318a40de85f09f6b3df476ac75d1da934d665f8a8b018e34d4580857109de1d7465f86b70fa22a2c06386970bd6201415c4d358eba32fc35b87d11516031c7be8d35160e3ed47928a911dab15cc2588dbe9a6b3df43ae84fb197e2a2c06386b70fa23b5469a85729f6b3df427d906e9f6717c40e28a8894f31ae453c4f7d9e9a32fc313840b17423ecc0638f7c9f671d74770840b096213ac7a7850516222c027d6d11b22c910ae3d2842a9f4f15ec2bb80149f47000c36c849f0aee13ba7cdc70d15621b627c6c98f0cb626627c1c75d1ef712c48a74b458bf22d147864e118f5e2a2c7088f769edf32fc32a87af1ede104c7bb8f7b08163d347c1875d1eb21f6405e8efb0a021fea7c1c75d197e3e243e884e909e2141c77d8f83186a29743984f8986f6227a7c1c75d0fb20b1c2444f6f8caa32fc7bd84ef1b5a139c7a685071ede031c5d08f7d95160cf40624f7b8f5e15b42b88f769edf3bec65f86551ede1ebc0a5856d1eed3dbe65f86550f5e3dbc35c8e109edf1d743ec8cbf0caa3dbc7bbca8b002a09ac3864f6f858e3d3c27b8cbf0eba052444f84890fa13d662088413018e2cbc0624077831e01da517c2e7145d3c9e27b874283d713ac27380bd03d53c8623b84c081cb32fc3148efb140610443ae82bb145e1f641618f99128e028c0ad809701de05148238147020a141c44f89330fa2039443b4cb390fe0052501c4110826280a3a5cefb0bf232fc3a580bd15160cf42f881b709591d2e3ae87d90bf232fc32a82c30e96251c3e887a50d6e38f23a5c75d0fb217e43a5855909dd1d2e39d89910e9632cc3be4e3f84e61c3a580cf6f130512c671f8573058a1f647908f59149238fc7908573058a1f6479384b1017e30d42758d6d09e23d3430f8f7089633d6471f8573058a1f647938f210576195c32a8f0d1e7212c43d78b0108a912c64478a4915ba05dc79c80bf1eee09c41d38299014e2c040318639096232543854f7795621b445f186389edf196c4c34f639e1a3dc27afc50b16813d6671f857305a23c927a7c96d0cb625a27a6c95d0cb6256271fc8f31c7e0b444864e3f91e638fc16287d89c7f3c9c32b8e3b1c7e1ebc7de4e3f9e423c9c71f8f389e8f0dcc1ba80149e733d7c5244e3f9e8e3ce432b8f211c7619547a6888f17c606a42508e3f1edd3d3605f8f209e8f3c844578f269e7325840228f211e4e26546db884b13153c9e79388f305ae253a793c5731e4e0b5c4a34f278ae6196c16b894a9e433c8477d82db0ae53c9680589049e4323cc16d88d69df7234c32d88ce9dc71ebc0d883cd0796059413880629da32e6c3cb4ec78f4a1adc385849322b138fe31384b50e152a764b98b11131927a671f82dd06d62a744f48ebb9d76050c0074ebba10a050c0874eb78826139a6b5c15f1ad5345e6e6901917352d9e1378b6892732e3c15846f98a0e3b9a16ac6f905aa24e2549c62500b50b5616a892b125a13dc7b88ec70e8617e430488df05763aea49cc8f905aa24ac49684f716ce244237cc2d5125624b427b872f226a24ca246c507139104de160827b026d11163578dc7045613f2193c62904e638f438787af1b190906012824085ab0b542fc8c051ee20aec68b84f1125a13e476888c280131dd400442d5888a2a4c49a8eb7091a141437c82d512520c9c5028932864f24f4494872f1fe623e216ac6f905362a4c49a8ee30e5e23e4734892d1a2e14142468eb7127a0b54602880d064e0d5430588c31272237c777c1670f5e1e12774c5fd15593b8e54989351d6e1be449985fd1a2e3ba237cc505152624d477182bb1da2230c37c872f126624b42fe83b09dc72a4c49a89111dc624cc2fe8eb71dd32ab449e4ee38a0a2a4c49a872f125a3b8c47c4ee785ca0afa771cc05101a182c46188df05ce0afa75bcee3088a15bc27384e91c6e1e9c3d189291272180c75b89111a82230c772c2d9138d3ade3d38ea1125111162228eb71a2f0b0c68b89289dc713c42828509088a))) (q (q (ReplayFast.packedGroup 6 0x3f5c5dd85c71de2354c2eb8191166e128424d849f0a42276c080908503b20aca778c2731f8a1ebc8a08e3d15622cda2e3c3b700061cbc48782d311b23f5c83c8ed515261cac15d81351f8a171c7e943b780061cac32a800b1f1e077660a89aa83b3000c397890f1daa0aec0cd81d903ba3f1403180eb026a0edc6f14ed585a223d2761c9271c930b1447a45c78b8e37cc6a9c47b000604d42ab8273025a049c1e48f47017e2f342bb8d53164d35d6310805a942b000c4d58973142a2cfc4a8828509e642cc5888d2519ea17e47eb88f511b20dac0118273060e267c2fe8609132e258c8a68b5f1ed6064410d4cf38212284a5b4ce5f209e00541b78ce3087504d64d48b690c1e04d265fc36d20c2320622c883a96d3265c3b789a9131a25cc8598b11168e17e430d899f11ea1cbc7618fd68edf25445a2876f0e860b347a1476f968a1dbc4a84b45931a13cc4b94b0f8c32168a384c12d02521c242308096960f428484a82b29603141c04d4aff846204a4031489f85c616441598fa71e8e227c27743f189720fc422540f99d2203e256fc15f15d929560a2800e944b343436b480f860e203c60b82530bdd224e183837f06fa0052410c14104f11fc605180968fd31e4c73c87908fb326bc60247d1817e34ec71c821708362f8c77e84990ca51f36357864c8f7b029404b477f8b7634442fe806d133d1dbe1cb8f7117222fec7a4860f133e249c59c89a88e971d2c7ef851d0a3e126400a474b82122892331c07d03663ea2330c37705ca059c116cecf079a08b46794329882e0ca232dc35d0d4e1dfa127cc5f1502433c084824e8bd7210c741870e8b3335b428480bd03de139a2c7c7910f260e0c2c140e58f3e03922bccb9b009d15ce45f88fb178223fa26fcafd050d13662b784e720f63bc2265c07b1c9112c612b900c88031e4c3c88383173509de4108d7517ea0052102c15f002907ce0af83cd07a20cfc13b41539e3e3a2a072c1f321c62e6a066c90b120a19943e6877b1d0e236c30980250fee03345568feb1aee3c72066c8db0c2601145568feb1b6e3c72027c2050f2900ee072875d1ef6054c58085eb009e00ec3ae80cd0fa2000c3b781531602149c20083811125100601d8b070eba1362027c4cb00762c1c3ae80cd0fa2000c3b781531602149c0838b3f1e4a12c477d804f1e9a32fc20084d997f61f62200c2ed007e18cc8a685792242005415984b51ff6100422444cb82a62c042588efb009e14247a644b180762fac5834153809e3d3401d8b071e9e12c4285815289631d7406687d1197e013c7a686330f4612fc6268b9b0caa1c2c35e80151e9e00ec58385af02ba054e5e08efa819b013c7a680e5197e1d747bd86331e9e054c01d8b0717823bec01280e5188a1d7406682e705da1f647928f95095313440e840cd809e3d3465f8f4f02a613cc58084bf09e200ec5838bc11df600fc2258c4908060fe4030805f0caa03943bd80cd00aa3c9425480f101e62ecc2cc873d1fb512a67a7815309e200ec5838bc11df61d243ae80bf1fe61f6202ac403080e00fc278803501e203cc051815d031e2bfc02a415380762c1c7a78bc11df6013c7a680e5197e1d747b8874317f617e478682bb059a1f647928e8f007e15e425f850b1892112c1ec80a31ff603c2068c2e702450336278870b0e2a11246d5849f0496015204dc571161d013e3a584170ae500f61af902e8077196c2588b0100763d3488d85a28077039432d8a550bfa3c342588b0100762d145888f4e8077039452a8f0d0bf2196c65f82e316d21d0c5e691551e4a00ec7a390291ea6400201dcefb0cb629542fe8991197e039478682730c1617e43de8f6d0eba105c2588b01004a198432a807d090612d43878f4f1eb600ec0a9809b1bd6136426f876f099600f47d180b101a100ee258865b14aa17f47ad8f4f132222943de8f6d082e2c0456f8661009e1fa425480cd004a136426f84cb007512a620b8661197e1b6c56f865b14aa17f44c88663114a1efc3f884a909623d6c2c78b00979b142401f914d179a056c6a08d2100292da625885eb160129562588a5516012d1656c80b51f311ef665f87a509622c0407286550f7a2d1452ad0b31e9d1ef665f87bd0f4a12d476447bd997e1e9407286550b0609ac35f870d0c663e0a3c7c7af04e619aa258c0e50eba3dec65f87af0cb61954139866b1e9a446c258466b897e2da2258c4b11df614047b8465b81ca3e32258cf4f02ce32fc3d780e50caa19ac25885f91e1a2d143c28e3d092a095c3c786d8896319ac0b38cbf0f5e19543ae85650ede196c25f850b1a2e1f446f88aad06220aec52a84b08cd732fc3d780e520be3d347d68db08cb73d3427b857381ca3eb47b840e581ca32fc335875d0f7a1f4435b85730fb22c1c58082c3218a196a565c7a318a224de5cd87908cb732fc3d186550e1a1c2c12d84b71a3e320432d47bd81ca15cc583875d0fb22fec0728573159610e434b8cbf1ab63d343a5c4f71e9d19ae0728b070eba15cc3ec85eb17f5039676a8b0101ca17ae2798f4e81cb1d7465f893700f619ac2b987d90e86039425882c71e9a069477d40e59daa2c043ae8cbf0f7a24dc2b987d910961d0c7b88f99057612c4163874b01ca17ac03b4ed58cd63dba37ac15f0f5e1bd425e8aec8f7b19ac3de8f6f16013b1e2ba8f888f7b) (ReplayFast.packedGroup 6 0x84e0be826d163108268198d0d052100c603f809107ee23d414b89a9026a186c423890f0062192c326845908be084c0d8820880a705fc39b403180620a5c03f8091026a23d44d4861b108e243c83b86d7049609441fb8df708b206c402982371a1a0c12029c8f5052e26a430d8847121e3d040bf8031052e26a44cf85b30e6d00c603f809111ea0a5c09a8b8300621b1400a856b0a3a050c0a289a90c36211c4878a5d00a6249a104c32f05220824182432fa08e1a62109cd6702fa084a018c03111ea0a5c4d4861b108e243c09a872f165a18f2018c07f0c9a2e0c47a82971352186c423890f01220fdc2f7884302f600540e38eab00622972182c063014a0404825429791ea01fc000893d004a0a5c357864d060a243c3fb88470f5e17e4222430583161cbc688429791ea267c305818a812302244cb80910efe062e0c58f708453057c2d086b51f1507761758d04831725cc08584f309ee13e44c6896320ea2362048c089132e26a409a89bf17be13c44b9810b012101fe0c58655182a01fa048c4f709f2258c46c8d41165a249c02d8e4880ff1954000893d1a9201fc4f7800b132e1dfc048864308be077414889f5206107764b9834104d642cc602898d05761ebc651409180fe002c4cb877f13ea146203fc1351c1a002c3ae813500fe1a5422c909280ff0004048800b132e26a409a807f045e0cfc7768fc902be15fa048c00b132e26a43078135121e214c6024001812219540c58001042a0db46588306800302441148001052e20ec50d84590ce6147c09a8aeb0159000611480910caa062c3ae836f0522117c000865305fe0c140ee874a8003117c1b780910002204409a85211b5e1f9c05642298122085c1148a2d065e0a4435a90cf135204d44cf843b06d6249c62788f500b641da21dc091052e424a197c36f217d08a6321845f178a2a02048c0911b1e38d465f836f08be0a42048c973012226346798134812302446ba8fc5015a213c6c3874a83171d746668f6d1d9a354c197818b13fe38d442780911f89062e3ae8ccd1eda354c1978ecd08761c7c0c5800b132e27bc4d4860f04522a8c1b5836d124e0a4483b90cf140d08a610b8655156a209483b8b3718023ea20c5c75d1d9a3db40058997199a354c19789ef1352183c1148f1b031627d60858f7084531d747668f6d001633346a9832f13de10ec11487e71b5e2bac10a836d060d1f9e23089a900c2404c4fa87e706da204449382910a321b0c503c05b133e313c47a4229815a0c341148a06865f3b342a28bee81230cbc048443b8ad60dbc21d4d7588c20fdc6d98fc49aa725cc3ae8ecd1eda33344c681351aa633ce6ba89970efe42ca4ffc4591e36018c65f8cf313fe02426bac0891cbe413c427829108b20dbc41d4d5389e6002c4cb877f1ee12fbe08183310e952f0e1368062972f203446c484f9c6a213a596c5051dad2c9e07580ef0a160112574c1671a0a2b7625b8ab10e262ba455a8e2095070a1416880b70582246c4898eef20b929ee13987af1d9d28563d38bd30f4e215c17d86c70029276e66c8b9a840b1e6435e82051c4115d63d185750f21215e3c9879106f22e6a39fc6b10c991a163178e3c8b9b435c72845c785f61ad45e989368aaf18a471e43b784d61ebc0b38d0507a22ad412e412780c201742aa40ab911e2b7469d405b800604d4001899f0112265c2fe805b1f8a25cc05584f909ee23644b18df31fda00fc278819905da01547c08013172d02ae00180891722265a044c127000625cc05580891be63a1446c412780060224093898c83b3448c4b141278006215a057cad711e902ae00180af00b602ac00180af133e022409389c71351049e00185cd000625cc001812703b226340448b1083b302240018fc50f5e09c434289730e2a12fc7938962824f000c49380af133e02244a8832312e6203458888d9131a3f143428bef02fe175c2b2850709ce2a0c1ec84ad017a2c9c7888bb7002a43c460286630c1623d2057c00301122a7400180890e5e25cc487880d11b202bc47a8f3712c6142c76b40af800625cc397890f101a23642a08fc50c4a066c05785d71c2a141c4fd83f2815f000c397890f015e150c4d589510a46002c7c840af8e5e000c05788d9121e20344b940af8006022409388f512e607646ba80af000602247e287af04e21a1438a84bf1e6e258a0ecc00301122b5c4d441278c4a000c4b98127135204d47e28f6b1785049e31282ef0112000c0368273015e3f143d7816703361a141e885d714f63bc2057c00315390226001872f1fae0224397812702560aec0018bb3194a02bc40890791bce3d1a044c1270256000c39782bb176602bc83c8f470e5e000c4878ed5225241e415d812702562ecc05781d9011102be05780111ff60aca0ecc0030e5e243c76a805b024e04ac2b3849303b21a3471f41d9800604d2044c12700f60dac7e480030e5e243c76a912902560aec290808908e2125c031826d102e4502093c0030e5e243c76a82bb0e562a4c83c8fd705a623645dd83b70b8e09cc77881d90e1e11dc2ab812d024e04841e48f47091e124c29041d98e561cbc0019079121e3b542e3827305762a4c7eb82d311b22eec1db8ef11c86263435a8f8f03b231ac59682b5142a3d1c408849b0e7d0766001872f121e3b5454983b705760b4c46c872b20f2)) (q (ReplayFast.packedGroup 6 0x1cc03140d185de14ea040c0870e86062c06880811122021c0188881017e2c0439e856d002a3dfc0ebc3550e3103460408031110222840eb84f109fe13ec43e80d1112908260b382e30a1618c4562803f190a3dac05d83f100c604a4095859b002a12cc6908e748103020406bc209114102060328067009201a4023804b043200c444082e313e220ac115828900622204043808101060acc77c80d685130194033804900d2011c02582190062220417189f110560c14115c219010e00c4440835506ee3d1c45c89c71162220c31782730f5e2ac433788ac84330124025806500ce01a402388270412228411582890522086445843058062220477c818a852300c44408a7b03150a26024804b00ca019c0348047104e021c1bb88b905123ba4415428986ee22e4043803111022db44588305155908ae024804b00ca019c0348047104e021c01888811dbe2dd41828615115222c444a81bd16ae3c247a34209810e08243a14219810e26fa0ebc0870e85062e0e9887c810f00c444082bb03ae2284043889105b20b0c43e8889031613c427d81231129069e3a887808317021c44882cd110a0b0c44482d910fa075c15d8031110201a403380650096011c024888f037a20ac7b886091d1e2252043c0871162075c450818b110a0b0444483050431062e04388b103ae22841048bdf034d021e0eb88a103162214169887d0582222411588b5051201a403380650096011c04380490ab2226405f8d410e5613bc284882707fa28dc44a422b83162214160888905a621f40eb88a1057608ac45c8749113237e429a8b6311190a262c68031110213ec144863311290a26018888109f62f3444a422b80622204139877b0f4a1aec44e83110a4e2ffa0c5c1d7114208ac104818a83af0aec01280311102075c144888905820b1c161888510fa22440b3829104e61ebc77781dd06aa06c41a184bd116a0cbc45c83ad0f6e16b21d6c47f18220f1a197c4bd0f5e33641bd8b9b002a16b423f842a852300c444080b51162449c44a428983ae0a2443e82d305b222144488291065e22c418286e311610cbe018888100d2019c032804b008e01241978f71073a20ac2fe81a6873b1ae403a43418c5e2a9a197c031065e2202148c03111021a5c14888b1065f09cc0f6889500863dc42fc8609166622a2148c03111021a5c14888b9060a0cba148c7a706ee2e74768428983ae0aec1448885059a224414888b1060a3dc2197c6970062220404080870d3a22a40de85f715360ff4315842311290c1601888810c1e180c45285d111510a4615d81d70512221416688910062220413987af1dde3d1c57a8ae8851300c426f888083af0aec018888103ae224416c82c3059a21f444484df1109075e0eb82911129075e018888103ae222416082c7110a02d443e41d7806222040e9887d007e36da0e9c4f9113100c601882d103a62212018c06500ce01240348047009600c4559882a8063074c44281d7116a226402480690096019c0238065006220bc14488a505a22b5c45883051e6e2252182cb111142203443e82979d722a2c18b40718e0a01c20ebc1d3110a0b4402480690096019c02380650e56209c0c3861703ad074e0e9804900d2012c033804700ca1cbc75e882683a7074c16282d705b62224448887d041222841488f3111290a4627b8898846f1adc42b41d383a63012115c72d116901fe01d8760806300c403f822b113208dc27b8e15112908de03f8f708457228410ccf71041313cc44c407f80fe074e30b81a78e5e22920c5c8990a6a33a203fc07f041222c203fc07f031600c40e786af0456069c0e988a50cde175c74f8d591086192c4e7817b08de109c760870f0bd62da41388218834f08ac03f88850062073c034806700ca012c0238049046e069c41342378d5e19bc2eb8d59139e109c5e785ea84570124025806500ce01a4023822b104e074e44281a7834e06a40c3808501020b440e941a78062371a0d1c617206901fe0e7806900ce019402580470092067c11b88270346069c0bb823300fe1f34458407f831622d40188085010e1994309807f0bdd08de0e7819f041222c4115c66f0f99082653488848317062c39588a48317062c4588613180a0b443968884831700c40e7861702fa1eac44882d7180905f635786710c9a192c386870b04560914247846d04ea005441680630ef204845098444806317e4018818b0e5a05f4442418b8092012c032806700d2011c01888270bf2021404388b50316189c29f88b083172264024804b00ca019c03480470062209c2fc889509ee370a0bec2d11b690246042808306ae0e7203fc6970dc100c62fc872f108e2212000c03100fe0244000890f031605f44cb8213180a3fb415d8e011e8e2ef20bec1911526175c4b98e01041220343ed88d91fca2d7c7b5827302fa04d20c5c001121e062c03f809107ee12b4000890f006225cc44f89271fae225c3a183c51319084e3bf860f1351062e5cb8972800300c403f809107ee00043ae82130316066468384590362018c05281010a3a04bc2ac810b02a205944c683ad0b15062e048807f0426380401882e907ee062c09a832f0522418422c81b1053241fc05280628317062c0184213806201fc0488213031701b4397899f132e17f40c54213831e04d410990770411084e109833f02f9) (ReplayFast.packedGroup 6 0x218427982a510662192152c40b062e188c36585f3106242b2115c02d1082062c42281d71e6e21620ebc1d705ae0ddc428418b805a2104012802b10d20a1416882fd0ff9035e79b8854805b21640158869004e00a40c58845005a218427980d710aa3b840e9883d20ba035206bc0d7005a21840c58845005621a442c8b0f10e21adc30a88652252225c42440d7805a218442c84f3031621140158869178e20f45178e27109100b642c802b10d2009c016856f1b5a215427b80d70bf218946be886481af21640c58845005621a42b78dad10aa011c41e82d301ad011e2838dd9008d035e27b80d6831700ac434818b04560a8e430827f8ade36b2115c02b10d2062c770884903a620f416383c483a718ac205850903d5062e42c81d300062174264885509ee062c26b41d380062174295822a83170f9418241238f4e33f433040d7804e00a406a40d38f261e447c985828057009406b80d310f2048c1e0883d054a074c43685b70876111426c884105de212406b802b00521ff4151884504fe062c42644d9804a182c846444585ca33b221dc43b10820b141688849115e211221dc0d703a621b42db8025087621241608845016a1cbc88d908c887702fc21d8b14854b0f0441e80d310f2035c42882a505860b5c42488411e2621847548855086318242d142a5854a21841e2cb1110b10a9642883c1107a048c069887901ae00ac0148f13010a212442683570549074e35881d28247034c43c88710c06048c41e8ee510a230144f382c709fe212400288608247034c43c8123108219ec16882d7058a211442888af1091048e43883c510aa180c28480d310f2035c60282bb0862212405f8f1309d2048c21dc5910b0510c66028ea10582214405a8844878b21c4069887901ae2c3c4308f131092271c438860301a621e401280d7005600b4161885117e61794436869703a730345e4879283170cb463089f30b05034e1e280d310920094015802d03160b0416182c5108a214442080b50e5e219488d8a9e831700ac633886501a62124012802917d20a22086c84905820a22069c10d10aa18240698ac6821b034c1e280bf0a12074c393818b021a21043a7815d08620052211c2e715f9074e1e285091392101c0e9884105ce3be47a3812283a7034c1e2810d05760b5c69d8f4710a1034e069886109e62162069c3c5084613c405f80d70e4e10ec00a815d0ae21d3c06981d3108110ee1e284f10846062c218cc050bf2180c3058871229a2102211c85509ee21620c5c2bb017e035c393818b02ba15c407985af086213b20c5c0bf01ae00540c58a4913c23c1c1238ece83173d1c02b8851111e062a1e2c83d07830f1442283c11fa90f161e08b9106090f0627c885883af0b6c16281d6860b1cbc432422b8e5a21d20e9c22b10e1035e012802b005a074c43280d705131cbc42240d781ae21e4001885d0512180c43887a30f4a1e7443088510fca21d2144c289222a2142144c0d710f21e9443887a710c22d1c42c40d781ae21c4012802b005a0a246028f71153e0b3416982c105a213c44328851107a2124420862f1dce2f3421b428981ae21c4016802b0bce21b43bd80250bf2182430585fd10aa2104432866f0e562164406883d0a120a243d78c49097e21442038f3d059a005404d87fc8513203441e88610f6a2c445e682c11091035e01280d6844f209410b822684571ce4015802d0d3a181a0ebc83d149221220e9c5fd153d062e166884481af00ac0168603213d02463138704810f13c452c8dc8810731ec3ad897e8103085c107810501f6115c03140698c6638f2033cc5d09221c4a032c3c10097080410181b71dfd01265fb891c808f160c38e403181ae0124025806500ce01a402381d3104e108c30788b10bfa22a430a8895010e00c444084bf010222443d781ed1516057c1824081810222d4024804b00ca019c034804703a6209c211860f010622c2040c049009601940338069008e074c41384230c2a225430788b1097e062c01888810bfa22a40db81bb0bf202043d480091122075c38586710d0e14e4048822b0fd2203a115c049009601940338069008e074c41384230c1e22c43d480311102185444a80091122062c0d480811112021c01283c481230204444808706223c5c04841d78092012c032806700d2011c0e988270846183c45885fd11521adc11588b88123024444641d3810e1d0c0eb88b10846186444a82891152074c43e842788161662211c08718090a260eb828911610f1662b888c83af075c44c43a3804a1a5c5438e2083af035c01888810c5e062c040808700d2019c032804b008e01243a184f709f2225443e8c49081620ac0eb827303da095406c418b831622540438f2711310d0e3d384d8831700c4440818b147e22a2182c3050e850cbe05880b8860b13c42b885ae852318cc25f8c4d173607b43c782730d7a00540af8d6b156a16b20c5c18b03ae035a115c0811112021c11541d791220204444808703ae22e4115c35b0e31075e448822b010622d404381d70fad02163d18acb18a21af42bc408381022224043808501060e8c68f835506b6223445c87a318a23a2a115c8b10c0608ac448418b810e062c0188881043221f404381d30e85086613982188513021c4e3400980121e3a115c0811d42222210cc2ef16b5062e4e388b080e7)))) (q (q (ReplayFast.packedGroup 6 0x25e244ac2bb05ae0b0c47384df1231224627b84f912aa012446545cd933e000c4bc40eb92ee000c4cb406f85de028407540318c461734018806f0292304a018c72f1d3a188c2f690f71e3205241bd872b13660514202889101320e1473480e700620a2a448c1b7012d22365458f189113210c10d42af855e2e3a442c1910c4a39fa440c6af0e1d21f610a801490f31adc0334875923e1cbc3094871924a1fec46b45119fd21442399c75d1d9a33e43d186b10e65196625b84bd0f5e3d840d88abf027e059402b865890db13dc340848512ed2196282886490d3059c170832d06d60f343d78cf690cb102c3138ba113f60314275486191a23aa44ad485d8d92160a215c7a304d61bac76843a786f20dec00a83a7156a10aa42cc37906f600543d186bd10ad21561778ca690a70b7425e84b71e8e3b8a428c4bf1d2a2d02427c27321951bfe1e486ff079921363d7862f04e62d5471e4487890e193a424c35f1105211e1ad829e908b242404e88d2908300542b68168907b193474187109063057405d80f2905f005425b856d1f7d20ae00884ac904f41cc6f8404f98a237f42c1804e8c8319042c148118d961b3401080148ffb3a6c1c347ef8b9600523f4cc7113391f9e0828308890f117c00a443b890e10ec3f747db950e35023ebc49d056a1f4e0a680568f9f0ff455047cd87022a02237c47b08de14623e0c11f1d75019e139862900ce17b23dfc37b01b91eee4a682c312451e666968ceb12791dfe2068c888e9f319c4c2411b81da046c04b4739937e262239bc409096a112209dc13b028603ca048c6270d6e0244522473388023b3238ec11f188d1a7e7c584b7097a2b7c00a44418d3e110238cc3dd0e310a7e39d829e8e33103485341af887a1f840d7470982ba3a3407646e3905a326a370c6870ef11b5e0a68e768d77031471c46ad86fa34aa34dc07d0d7a324a156c2ad012d1a6625680ec870f0e1c399469589fe3dc233bcaef151639ec00a46619c663f7a309cb9115b1181e49289950bef28144ce45f392120b044904599821201e43e083090f8a1c241a9458d932e084c602457f932e2ee44cf4579815a147a018c37b20e6303a013c02700622b2208bc031022d0e6e01880270735158e01380311bc9088601882208a7f00c401385628a7700c401386ac8037009c018801a82af009c0ab44d9804e1eea220c0270062275221ec02700621f4a21dc031004e1f3a035c027006201aa21ac0310f7d0c960188027064910b635a8a4c87af23b447583d711e10f1687c8d4511d50f064db8c04867f41644cf43058c6611020e0c62b0381075e0b3850903ae2d02041c0830ced0a8e30d860b133501262848049016a1cbc8a790c513bd00ae3d28dfd0055068673081a081df028c25680ee85130914525427f9dbe2d3c47888331325049e733897c81ab1d24453404981aa0b14024891b122e13cc75e84348093035416281270f5e09fc02489190a161cb476b872f2059012606a82c5122e049c3d789230e5a249413f89270e9214ac3978048824f0354162850b0e5a249413f89270e920bac0b3802505121564093892316822cd455c83cc824f035436d82890ab20b1413f892705d6142c396892502ce02d4012812703620cb419f84b90b6211fc2388e6d0d2e1a7434d891f1242193c27e8f22824f08ac29e8ba7079a10f40a68d610926159c09385b08513142c0b380b505d616bc82f84b9096606c4115853d174e0f3421e8a0b002909fe06a82c50a161cb44928167016a0bac00187a704fe0a2475282a30b550a2600189190e9a1e9c175816717360de41e68311036212e452f8e6484ff1e9c0b389db20bd08be32a8cb684570f4c1178ba681ab02d447280d509e213cc47481670e5a23cc13f8b4111e20c1447a8289016a035427888e509e623a40b3827f16821cb447988e719321d3411588f3228e1d82182c7a70ade16aa13fc0d509e202d447284f311d21cb40b382eb03ae09fc47a800314721e9c151c127097206c45d342899dae23b41eb822a84ff02d406a84f111ca13cc474872d11e61d2417581d70a461d848a3822b8e5e23aa0ebc4bf1b9a0edc086c56d0ae2005206ac72f016a23ac5ef88f11ee22774786402d82ce3d7a015c7990029009e42c802d10f2035441e84f9004e2d244284027804e075c4324027804e21c442c80d5107a13e45ef402790b2035441e84f9004e2104015886903ae21940868861101a1d0c4258845058e215442481bd1e1201d20ebc85901aa20f44068288821b216406a883d09f2009c420802b10d221944068f710e86211430a82c710aa21241ce81ec81ab009c4208859005621a406a8871185a074c42a40d5804e210442c80d510aa13dc3a18f710c2a21940868851059a0a22086c02b10d2043431481bd148210b45068a8a81ab00ac434802703a62102014c40b1969009e0eb883d10b200a430b886501aa1cbc013884483af00a430f88550c3621c401589dd10d1062e5dd80d795163d4206ac2d1051100a60168879005621a460282c505b60b4416b8849107a211442880bf18da3ce44478a4910ba01f420981c306aa2a245308860804f009c01484f901a900b642c802d1082062c42482c501ae00ac43482a3005621a442c802d108213cc510917b10e1062e0c58845005a210442c802b10d2075c115885504fe) (q (ReplayFast.packedGroup 6 0xe8c4c086bf17350e8e0d180870a9a25fc16785230e660abc1d182371809153637486eb0f5e1a1c41c882d0a9a05941e785ad0857095c0a684a100290b3e3998b43010d08de04381a302ca057c3468a8b13a9021e3d781a303ba240411b89550f1e239c168842b0c1625e4545815f059e417c0438742859f0b3c4bf81a3046e25543c788e70856182c4bc86b713021ccc34b8025150d10ae0ee8901046e25543c788e705a212fc5568edf130213c468b896509f2232a167c1dd120208dc4aa878f11ce12fc3d7842b0ef232ec1888333119624bc167896488570774480823712aa1e3c47382d1097e1ebc0d18a0912ca0d1413887150bf23b7c27c88cb02ce41d421583ce846f15d411b45fb8f5e3384371423792ee185411b45758f5e068c34b82370c3e182447389790d6e1cac545898112fe057c1578743087214041aa878511950d0613983408857095c0864237855e1ebc0d18aad130215bc35e8ec88347068c11b897d0bf6225c42688e7085615d44bc860b1115224625f862d0e1515d60d1823712fa17ec44b884d11ce1ebc0ee89010c4238443858575097e22444c0442b834608dc4be85fb112e2134473842b0c3e182c4aa8d5b12f110ae0d1823712fa1ebc2fd88970d1a05941e7842b1172260244bc23712fa068c4bb889711151e5e3d7879721523b4244bc23712fa185430b895503da239a2fdc23712fa068c2fd888b855e2ab450f89808bf70774480823712fa17ec25f89550346187c4738eef119614047ea45fb86220abc11b897d0f5e225c32a8ab50bf625dc3468165226e16c22fdc23712fa0abc3d781a30bf6239c777827303da232c389888b12a917ee15781dd1202185c2fd4897846e25f415787af03461c2c38885f904d63b4435447078e5625da380c7af0e0220b42a584bd0d0e16b41df87108e031ebc436870710721c046644707897a1ebc74986e30e0e3372436c7af1d2a1de451988388103271c4bc4073842a083c040801508a63afc0394237846e2604157886c846f068c3d38ed1055e1b6c4e3823715ae215e4bc81bb11cd1aa6556898083bf1eb44168a7f079605945e141a383ba22c41aa81dd1202161401283b51302215c76681a3112e25f425b8f47112a246462581370482009a0d1c6a9076a26040d181de8d530ed44c087af03bf077c4be41a3876a26040d186a90e25215e0d187ad10ae225c4be8f8b0e263a5441c85f902ca2b9c2d84897876a2604436c6db03bf271c4bc8aad0c32225c0ef485790ae25f44b284bf12aa21b427b8e031d2522561b68bc490af1cac4df8976876b1e9c42b423792fa2b5c4e38c0511ce25e474e81de83470ed442b8981034622544be8237138e25e45568619112f0c5c4aa489583ba240413984bf11ce22466e08954846f068c0ee8901046e09cc25f88e7078a40d211bc1df1559068e1da81a3046e077c5568857130108de45383b304920ed44488b9b046d22463ae83b3076a0d544c08ecd004a1e042ac8237a26e16ba0d1c23704922e6c4c0855904e6239c1aa81dd120222440d1897691232604012872b1d9a1e0211bc27311ce0ecc1da81dd120216bc2788d2483bb0abc44888e703ba2acc4bc41dd912a25f43d781dd046e2602448c1dd1302224417d8978912322544be87af03ba26041488955055e448a1cec2af18090776157889112322ab44db889512fa09cc0ee839d112d27564bb85fd12f1224644a897d0f5e224439989d50d2e27645ea8355125e0cb44ed89b71171276e13982e9079526de4738617136d27561578aad053622544be82af03ba09cc473861f0c1625544bc8049139f03243a141dd8bf222544be87af0e26333c64381b112aa077430f80430cb2239a45cc2af15590bee3d38a5705f6215c3658014912b26dc15789be91231cb44bf42af855e259226fc4b919750abe45882af12320b0c16389431196012444889550e5e44d44bb42af91620abc44a88b909be26da45cc4f709f225543cc88ca89bf225415788b109be0b6c4738bdf12fa1ebc13988531ee217e42fe8713073a25e226fc4df1d7a239a26fc8cb055e22c415d84de912b0abc458894305b2225446542af92ea0abc47389cf12ee185c45c49cf8e5e22c2157c8b1055e26de3978976855f22c415d89b70bf218542fe895512f2273c48c8279055e2a424e7c2c3058e250c05a88ca936f25d445cd0b312c91c0e64b87029163240416988cb0582246416888e7059a250c4b280bf0b2222c445ac10d0e7922c64ba84f3216617e4517897913ce18244be8bcd12a922b61398d04915302144c048a78e5625fa44ecb9b0f711e6679880488d9b094412a8c47060e1f0415c45538f820c1a200c4a1037a1b145b882b8812b1e7c2a98401012a1e543668b9a808f011c1668f01180a2b5c4bc861911ce25544b2880d03a6232a023c025008e260417c8799072e35e46108313059a0e7c11e83a1026622740134047808e22742b789749143182c4bc404792fa22840a882cd0e863014278889d0bf225d43d185af097e2554304861f0a0225e447380471195228616688a112ca203458888cb12ea22963d18f1291432dbc48c489f9c6e139a44ec2cd11332c444b242a9855228741c347338e6631ea26ec4dd09a2177214bc895180a0a5c47381d3112f25e439785fd12ed0a5e6028ab715ae182c4bb897d052e) (ReplayFast.packedGroup 6 0x464145830b0e92243c05887d50856002c06a8997042629ca058c00302320a2c185874906a631f419b8a1b1f3e02c46238015029a052c2cc40b19f3e286c0018749121e254438b80d5090e018c09480970162052c00a8215061e0d545bc4487841e08d4326433786161d2419b858c86a7000c000433780060c2c3a48337000241e219bc0030516046419682279c660cdc22c822713fa15e2185c28b000604643b1894f06160b6416682c311ae2434492842b0b3a1fc2185c0030ec60a2c08c8353066a38cc19b8459044e15e4185874286a70a2c001811906a6311c215859d012e04a43348fa505fe0dfc243459d8006046414580c5085728b462f845f08350d4e4a7890d06220a2c00181190dbe24941a9842b044e04b472e80030232317c7d58a2288571c5c404809686a704a43348fa505fe1932145c00302321c8c3a3845908be1924321830f061a3e4c44a84b108560c44719801506fe26cc28e812d06a616743e08097013216343a4828b1219163600180890b191f06001811921721f043a480890e611f060d489b30e4626ac4a7889b12491d1e2908003023210ac3a3442d85b22362006c00302321184529851f085a0c2c006901286173f144c584f312e10036250820f1b6608d41858dff04ae0032061c0030232040c28a87c1015a1e543f48a4d01851fa600181190f8202b428a81090fd2003412b906108fe2ad478547e9800604643e080ad0f2a042435a9107132a1454081871f093e21ac1f0847b00c62f746d947c18a2a000c08c8109020626ac10b8a2d0ca21ad423f8ab50016269c0318f0b132a08cc85c81a900ae433c3f4446b97d6235a216c46100060464216876314a615ec7d38215188e41843298ab50bc60c2a216c4610006046408181090f2a10b423547958212040c23087672082418403188b700290fde0018119015a040c1fb89ef0016441c7b88003023202b4230879192e2000c4d584f3212610623b1c00302321d8c7cf851f112a32023b1c00302321d8c53588948ec7000c08c830f107608542388fa70a411d1e18782151f4d1cce10a837d1e1d1c8635f80148b731adc52043a392a216e421c894e83971d0c1d181cb11f50e8e1668fd511890ab64c68c051e9217f4156899e873b0e8c1ce470786ee1e5437582b104aa160a375c79117ea160a374c003008d14f632088110ffa1e6a0bcc179229107c60f8853c8d9b21cc612890289ff00ec27f46a9842a38c40ce90e88cff128424a85a88bc734dc39045958f8a3aec02e811f22a50d4e09683528aeb05ec1258cb889ff32dc3b189030646251227ac96d14e225aa156c743109613fc4b181d311b104167e386510c9a305c24d889281d302fc6a084ef08222b8c69d82b918ea03a4156810519b513865248387017e16045f144dd880e0052200c371195d0e8e6b78582873b1e846b78a951a1d0cbe0de8c831e8e2d5a157cc0d17a63462023c04712ea0abc44c429f8ed212b2015c7a5005635a42c1402b8f4a36ec015429785ba0ac211bc48b1e7e081610a858283bb047c0074087828e4392023c39d008e021c102408194322822023c081008e24644b2808712861cf45e088ca82d312fc2828168808f02044a182c3008e24043a189650102250c27c84f711960a5c4aa40478102250c161897d12ca011c49781dd12fe02144c08237147a255211bc0811286011c49782c30e8612fc3d48965010e13c427c8c270b4e232c0b1815d0eee362c274867f1d763f7a0eec0811286011c49782c312fa2594043802503ba13dc4aa88a906b613744bc832f16f107760408bfb1285069e40a8bb8812312fc3d18090810f04342b78981010e25f41578aad15ae271c42b83a2810f069c2b789811d9602044a18559010e2b4448c41a38e1a165438740878102250c2b789810ab2009411b829f021a068c0438b7b0572239c0e288a0810f0a7c2fc856d021a068c04384e509c20a340ee8fb3042225dc4bc80c50c12182c4aa88e7097e0fb4182429f855e15bc354428d9126092e3e0830e834f02044a1810d0346069c48c828d12023d4c524824b1fd23012146c1a7123202044a1810d010e0b343958977180a0a340dc824a834f02044a1856f130204340d180870ab200941ad872d1202011c4978d47034e25ea0d1c56f03450a3630b85fd0c2a239c4bc84f512a9068e4c08559021a068c146802506aa3b2c3c0428d8bf2021c3958e7913a9068e4c0828d03462462146c081128600941be82379b3624ba0eec6170bfa239c7e08978810f12840ee80870ade2602043c08711ce08dc3838081156e250a125c8e70c2e1c1a11bc6970ab2009412540878d2e15640128b9301021a5c2ac80870e8e0a320b9c323053e09ec0b941a381023a844a140878d2e1564012824b09421a5c043872b0d9a10044bb801512f22ee40a58814810f1a5c2ac80250bc5020601281a30d2e02042ac8237130210ac04387ad04973b2c3be41dd84ae31e2043c1dd010e02040d1810d04aa092c1d18c1907a1077604381a3010212840ee890102ce057c4658b3705a630141d1c97d0c36186430188e712aa28fc4bc42378ade02060ee88b1010e25f4040823705f62602167c2e5160d08de043897d1172081630c860312aa36b44bc408783461ebc04386e90a9a25fc15782cf0a460e8c10285ad130208dc55643a38346))) (q (q (ReplayFast.packedGroup 6 0x1304021870f03fa4472085c08700060e0406182510ade3cfa083c12719320d2c61940c38f8a086c02e8eba810f0e0400180c30422021a061ce1f0105021e043808517363cfc00183810aea270c15d8e090da6127c3ee8742810f000c1c0857513860aec05f8053935a1d0a006c381000600340298f3f010e020c1088582810f0e0404382b901861f14126830e8187021c4d180c31bde23cc1c082b9038a267430581a9004a041c1fe8b80820f0e0415982bb17c9030e1c080870566014c2a88f3f001a00545cd849d0926030c183811f077a02c4071868d0215030e0298f3f1736262c0068015092612741c080870ab2154400185390216038c78c80c3134d021e1c080030b2a014c79f8381000601f4146824d13860aec2b7898b162225c2029c00d0702014c043810706d21f12083c0031d76017408f8c6f0915021e34b8381057206a459b86bd0d96463c4ce4053801a0e04001808302f6014c15c4083860e07741874053801a2c344ce8251002a1af44d38003070215d40f489c2801b031c1c082b9001a3cfc07b8147169900361c082b9035200944d18697001a32a40da8c7511e626743058c58801b008403d8013010e060c1c082b3057201e436981c90dce12ac0ed85d707b23782000c001020e000c7c740018002011c3a68ecd001a1b044ce86b103aa180c34b871f0e2e2dcc0008ecd001a34dc1f48001008e1d3402989950e5e0004023874d121a3b3400686c1124a2674358811880a7089c00080470e9a3b3400686c1133a020c69b838500a619141838e1f061e051c0d38925040a084a029c053044f16ec00080470e9a3b3400686c1133a1ac40ea86030d2e1c5c3e7420585860b044a7832d1219014e029820484270004766800d008e1d34360899d09da13c45ba4205840a0004766800d10ba13ba102c00101063b340068d371c3e085c74840538002020c102865104260c0c0298001008e1d34766800d0d82267435889c703a9014e00080470e9a3b3400686c1133a1ac40ea860301061a5c38b82bb00a6249463f89c284270004766800d010634dc1c286c90612050c6f041a78d2e069a102c0011d9a00340418d37070a19241838457001a0004023874d1d9a1b044ce86b103aa020c78d8e331361078632680730c95042e15982b90392315472d81e10e1e1ee2029c2c30582253c531890c801b014c00080470e9a020c766864d0c960854006894f02163cfc49282c3144e005424b91370c09052e050809682170004766808300a60814326400d8002020c029864d042a3b342c18001008e1d34766808300a6192c3268215001a01cc085892514c624341b88401187a267408ccc0303a9042e1b8829b15aa3cfa061c10b12c1014e0008ecd008e1d3402983a50106030c2008f970b05042e2b48bf08187000476680470e9a014c1d2866f03aa020c061805b0bf2186430d86a912c223cc01880b081870004023874d0866014a02dc3810215014e00080831d9a016c02983811e7e030c085cd470161030e0008ecd0106011c3a689e91ed22e742c140538002011c3a6805b124a030c029800101063b3451380d59a8e0052061c05b0002011c3a6892500a63b3403e85830f3502c63c9889d0f350226717889d195d014e00080470e9a441c0418ecd06e2014a02dc6730002011c3a680831d9a016c14d83811e7e02243998ad481133da4719823680b70004023874d132a020c766805b010a272c4258d5b12c1016e00080470e9a265400080470e9a26742fe892513de020c766900911e6014c3d28371066209cc3cb843e80a73a844a7400d8002011c3a680831d9a085c3e68a2d0faa2a04492847306e2253c00686ab104a38cc029899514023da419d85f680a700040098083042e118c5168ecd15020dc400686ab008e1d343ea84731c6624344a7849706aa1f344928717074a3594392400d8002011c3a680831d9a1f344928a8106e2253c1618a2d0026085c231849707061f54006866f074a07543008ad711e500360008ecd01060dc452a80470e9a253c4ca8a01001a1bdc0ce85f6801b00046fe8ecc80171e8c2d6400180060464006810900b602b410b80010ca627e43ea8a0f08be225420d83928003000c08c800d00b602b410b800b0a2a0004328400b8006046400681090d6a0754061850f00b602b43a4800b016204d438f9077002a014c686400b8212040c044800a81870034001811900b602b4084810301860354005c7670015035600680c30006046408486b503aa016c05681030a1e1c7c058800b0caa190c28c8efd0942093c512817f13ed002e8488e0100c600547d08d0c8003002c0018119001a042435a869700b602b40618ab517b21d2455182330002178c6a581a9038615fa02dc00302320034287879501620354109810b00b63dc2085c00301aa143c08c800d0f2a02c410989f481ab1d2400680c300260fda058c9950e9203aa02dc0030232003408480b120261ad423087950a32030c3a48997026a00044b984f712c636b402d8f48816311840018119001a0424081806301621464237847f13fa0f7c35a84110e3102c600684610a26042c3a48790801b000c058800d0e92118428f8089132e084c4fa8a528163000c08c80b11fbe0c2418686ab041e1d2c663814d02921484847809681630a2c001811906161d241a982270006) (ReplayFast.packedGroup 6 0x15642b7810d20f221cc1658b92810f076c023819d000200944d980870d9a41e2043c047010e0004006909883b723ec16c88bf169634a44d98df31d52240c0eac43111f9067648682cd129d05be05f82e70569052e21b918c82871c3c385826b0f69049e2568a10821700044928acf0ec1041e256814a81ff30143a185fd075e206a07bc6130e8621d416388d081ab31cc49a40d38b220dcc52e87f6810f2434293890280431d0c5c882cd1209000e35880d50216067402780ff020e034c07b80210006021c5f6877e8007000c2b4800117f21e6c09381d51329021e35880f7020e0e5c06a810b03b6050c336800301a6153c2c0879b144e1f54326864b03c20bfc229808700c605bc052812e83b7042c0ce80ff01ee041c1cb80211366076c3a141cb8e9e260a085c02101ee034c08380ff0286042c00181cb03ab07544c2891f22f225aa0eac1db1721072e4ca8933195a29b2085c397000615a40858f9d072e069c7b887431722185416c8860834f26b475484368217262c4ca899d021625c20cec1430d623cfc3998582824f2d9409341438286008408380ff034e072c524819c83970e5c8a541a7872e05ee4dc914e8287050c06a8f928287041c35885830f36050c0bd8387034e17e41e041a78d62050c06a8107072e000c0d38ec100c211b464941a78d620354325417b81fe0354083839700421ac42038497092218e4327870f04461a6a0a1c6b10b061e6c0a1817b17f2035408383970d62192c86981ca82f71ac42c1879b020e0e5c0bd80ff020e00840d384ee8397123c34d41a7817e06767f4914e82f72dac1c541438bf2160c77940ff81aa1ac400180ff0faa38c451385831916050c79f8a6f0e4903fe06a80ff0d621934001819d09fa09340bd80611d82356431481c70b06205c3cd419d81ee1dc46558dc681ab000c33a80d5034e2a5c37b819d1b8e13f450b41a781aa19d4339865501a603dc08380210d62069c00181cb09e2075405f84eb1d82194c27e8437080e0e1c15c41db872e43ac2798983123628144c241d58006011c08f86068397000c023811f2221069e06a865501a603dc0838003008e072c0d3846a8397047c4c541a781aa195407b81070006011c08fcc0b196e24c206ac67313de041c07b80210d62000c513804f023e1bdc37e8143033e0354513858109e210dc20387691a7d03563588a2717f203520cfcbfb030724740bccb91123d050e3548b20824f160c3c68cc2823f3cfc11b871d0b05034e338879d0d62034a083c02b004203dc083894901ee00844a389451096382c49f4119909624fa085c5fd2165041e4a385fd128a3dc4279894081ef1ac467f40b18f46171a010c0210f461ac40588f79126d02c601087a30f8d0086358866f0c96008406980f7016236340838d9919561c3a083c6b10cde008432580870162000c2c183e30f36041c1ed80150bae05243108fb6820f1ac43cd866f0042192c043802b092e1c6c31d4087944e1f5410a80150b06021a07bc02b0e5e26b40e540b18c5a000c0158509016211b42478ec107b6373c2eb872f033d02c6284870f048a088c13a803f0892112c20383da810f117424b84ad09dd020e0008764804319bc39f400d801a1cc40018381004202c4041857513860aec00680f70cae27a416f80870002041c3b040b1800600841c0807d051a09344e182bb04a23cfc10880b1001a03dc691856f0f722e248a740f7804200341c080030216046408f807d051a093407b89c2823f0e0400180830aea270c1478a990286160c66880148233008400680010232047c09386bd2001049e0018001001a04640428047047e13fa08fc0850006011c05887a509fd0466006810b132a24344ce85fd023202c43d29115129d046600689950042042c4ce85fd0702000c04185751832270a085c6b70c823cfa010c381057200840e2810b0d6e160c79f410b80420e0415c81bd05660aec00680c280430e0415982bb0572003401081b5229d0086085800d07020acc15d82b9039200843ec410b801a0e0415982b9049a0c1c147873081ef0aec16f914e8187340460240b180f201f41c080030aa23bd4128828c810f441c60240838f8a030c2a940218b063154042838105660b7c15c81bd001a000c02380011e7e13fc4ca81a713390036006848b0702021c15c824d19720acc15d8021010a03dc1738052804300342458381010e0ae465c824d0436017403081790a722a6415982bb000600846e58265021e005472d8c5503ce175c05883f3093e125489b8448804300341c080870572122c12680211bae0052010c00d00422a62006c381010e0ae4006817b049a0c0c3e2400d801a0e0418780870572020c6f781bd18aa372c0588c950029020e043800d07020c3c15c80030042020c085807d1bae0722010cdcb0042289a085c38105660ae459b8ef51e7e0ef433c400d8216003207bc1c90d6e038c3108f3f093a03dc782410b810a0c4400080031ea9021e1c08003010e092c1834087810e0e0400180c300fa094412682451e7e15444e1810b061231ac08c8acb018a1cbc27280bf18fa0bdc233862f07be0fb42e790fc8233000c1c08087018609442a8824d02160c2463586791e7d042e0018381010e030c1288f3f048a093403e90851d76017c233810b0c82139405f83df135a17541f685cf0b92)) (q (ReplayFast.packedGroup 6 0x522a9c4bf183d154631787af04e6057c5538aec8a9f13c46b98dc88a8706c425e8fbe87bb0f746cb43038f4230241bb86eb06063c1a238c9eb215a031c187444783fa1254238844680df0584037448b837a2efa243c48b090d0a7e6a084e91ba20a7a29cc36b060e3c544f983cb1972436a243c48700c5043e087800f014510fe2788d4086f703a405f90270425071643f837d038a0bdc158435782120c22154c7ab20a109963d5833303ce3ccc3bc86b91e4108c628684e6844709e45488629037a30fc06384b1165e2f84062421388fe116400a41e78f56155a0eed11911e2187c4af41539a023dc2048c79f02a500c602d8095120600c4485808511f21e8c35b823111f607740488627097e10fc2dc8713121a26cc47b825b1a3d077647e81dd11b6187c1188fb883bb016c04a89030062242c04288f9000608c447d843f0b7224344d988f71cd20d5c0ee803b181507760128ae104c900c636d8213120a088c154803111fa18640ee8c048063243402d862504621ba401881e71cd6022687780888553084c6ae422391b608c46948ad6842726fc0eec05b046223ec4d98d2905b228bc45f40958462161411b90c500b6025447e82310b0a08dc205874309e207ac40d409589f608c42c28087846e1d0a02dc23100b60774109405b80b624140438003137e242a043c05b0a9e025447e89070462088c4d980870f3e09342a1890a812b016c482823111f602541bd853900b624144838cdf16e902a63ce82a90152160a04ac90700b624142fe8c05046226cc0438095042514e64d9821305b21e7c29c454f920a319c483437b921224348398b8680b7016c395837b11fd150689188fc86f708c448690731be21ba202dc05b0462021411b8eaf0e85079e2a0890c80b7241c118890b0e56016c04389c680b708c4485890706f6153c47c872b0462242c483805b03ce271a2a7c72b121a08c437485499fe2151e6f888fe8a8708c447d837b138e0b6429ccf13117d0dee4d989c684630dec4818ead0461147e6808fea84630dec481823112162c3c47e851f0e86279c75885451a4d08c61bd85390a8624141188743180a2b6c40d85fd11b615160e989068463150c29c87a50a3e0aec7588d2704e600fc3198b1716be221c2c982310795150e29c862d0a3e0dec2a18eaf0e863ac4693854504e61afc06c45458c5a1e9428f82bb1a4e09cc3428b17199e1a042c981248a87288429cc7a50a3e0dec48188fd09f610c43a1890710f2349a28fc37b0a3e00ac485437b8ade0dec3c185391812243475986e912121d5c3b085418a5623fa29cc2ff06f50ece7588eef1a4d0dee6e9837906f6164c29c8eb1180a0ecc48589bd227618643658f1911f90ece2fc83791736164c1bd87a700061af425b87130e160ecc13982710b5a236c4e2861f0c1623f444689068a730de45cd85930f4e059c29c88fd0a8212dc2d683a7109e349c52388da8a83164c1bc8b9b0a720d0e0b38507068514e6259850b1d49148669387a706f2099c28e451f86ee1b6c28f913b1ee21484602451f8a3e23f41bb86db054a241c4de8f71138e148640d82bb1a75147e58789028a3b0aec7028eb08a37160c0638fd08a33189c49c4517838624e228ac2750029094e44782531491144e47d8237136634a4169819d1189143e0b184630b5112361fe848c89ff2e444a444fd85ba2ec221fc24d087d132e264876a895700946cf41e18faa07821d2d0f7074902561c0809489430174820449d8a1e1552007c50f001d043e287810e8227143c08940478a3e011a24bc519008d125628e80468927411c02340ad815a011a080c101008d116e22d80468917152402340fd81fa011a081c103008d04260848046890f151c023447f8af6011a237c56b008d11ae2b3804688cf159402344638a8a011a230c543008d117e2a0804688bb117c02344598aee011a228c451008d115e230804688a7116402340838eba020a1dec75d00022cfa1d6c47707590156176805480cb0ef403241f380f207ca21fc7a3149d10ce3ae885a88571d6428b43f780023b620c5c7af15d104b6313818a818304b406043e9804a18721f1c02518ed0f6e1668a8281570b8405543c1829a132a08bc6331799006600c8116874b44a4300438385fe2b0a1b9c7ad193d069631581a4803b00742b1414186e63a02018c14100610b3e7a382ce812b021404a43698c4e1cda1a9c62b10410d2e3158edc86771cec59e42918f4a0a4219bc0790cc50c3e16e902886172ad4585428788460a1a181c255175500263d68008828318ac0a042ff8f4a33f215fc6311ed50a3e174857c844b188c112428d8a0e0afa145c633229909de43285f484eb14146c54073842e01ca132c6b71d3d093e3cf8276849b1e746c9424b9072340a036c00300d909161f68dce847f2a2c5204237936634a410982cd046e25241698a2f118908de10982cd044624fc30485a3128905be77c87d302dd089e28d80468447084c16682d3118a34a475489b2842723ec16c88bf120634a44d98ea911fa23ec16c88bf1a5226cc15d80bf14ca10c45a5420595f623f20fec521008d07a66d7804683cf021c47d82d9117e26cc15d8d370712318a0eec9b31a5223ec16c819d117d076e31986311d0d067639e810d037205ba043c8fb05b222fc694802513660aec0ed80870e7a) (ReplayFast.packedGroup 6 0x33921a3cfe300160b044d989030e563ac47eb810b2316009431f8cc51cde0d1c0318691095e39d419243479d62349c4d982bf064b30b47f743018c4a104c0f54179868e2152085cd270c5e042c69389b304e6002c15d8eb10582062c481410b9a4e18bc4d9827300fa002c75882c115de03647f78431120d00461608030801726cc69382bb1d62002c0bc892304e618bc00889270dd21e943df810b0caa1a04341812506f200547a2818b1235042e3d282731c7a2ac439040119a4e002c0bc89230c5e26cc1398011102623dc1d389250602161408583c30d2e1c3c20e891f074a32cc260813102b20c942f943a58216349c0058179124618bc4d9827307861a5c387849107490f0e08580111fde0c041d389251a4e002c0bc892313663ac415d83db100a0f0a1edceb11366056c0088fef060205e44918d27084a32cc1ed44259a4e002c0bc89230c5e1074577891e883b00447f7843106010fce22e864a8787000431782730792228c1e18aef07b50f0e2ac855b07860f6e218891e878718bc43f8015017a053c277810901fa10446ea806307e63f4a085c301074e19542c2810a86030e9c4928d27001605e449189b304e623dc75882bb12360f6c3d78d0506820d5478d84390d2e1a1432a830087531894283833d1d3a06dc66b43a78e56002a1a2c57504c3117412ec46b092d05e60088fef185a245a0bbc5a90986123c33f864e80cb141c4fd400b80223fbc005918b00ca3f5c6af8c1a80cb002c8c580111fde110c4d98f9900223fbc17d8fe309ee05e2005c0111fde3ac415d800b1366349c1398d051236212c7cc403788a6125a005c0111fde3e6430a88f71d62349c4d98311006e05dc491862900ca246c1ed816700163f5c12e8001124a297c0b383c30ab2388c130425d8f5e20b41a38333107237d425e8ce704ba31e42fd400b9d6226cc0b3852117362f2425b83a700150196032891e82ef00447f78443006e004436d8635136605dc4168345066637d417d89111fae0ea44d987ad1d62059c0088d270a0e080472785ab095e00542ac82670a3a0f0e1aa8aae82ef0c440bb8f98806f3e6401b80111fde357c0bc43a98eb61d54431406580223fbc27d8b90806f3ac469389b3057600dc0b3815b02c20f0c1d483bf123613945458557199e20e409240379f3200dc032891a87572c3c8c540658022012e4258fee806f3e6469389b3057600dc13381bb03f605fc403806507661474025918a80cb01e403e90cc809726cc69380111fde18543d683ab124a386c33286970b861b7420e8f70806f0c447cc89b3006e1eb43d78001124a323c8c54037809600dc0088fef1f32185469389b3057601941d9827315ba0d5400a8ec7029a3f5c6af842f0b5a12947f183e5084910be0128373156a2494835870c80cb004475889b300ca13c40f58e4f1eb901960088fef226a3e62025c3111f32349c4d982bb0b9601940258273077e462c0bb84e5123637d42178011226a3fba272d18b0022129e5878fee88872c3c48d442f89e20d9e08685aa82ef0004647892480233ac4693842f02ee462c75880110432246a1a8d0b31fc508665a38fe283e32ecc41541779d62004469381f111ee0aec4d981770d0219540854177857e07fc3198219007e09cc10181770d0a1c3c3d584b50976249441a81a500c630ec0b083c906622ff448841f19366349c75881ff05760044319803f04e607347cc81f1110d07fe10c863304e6095406c86b9034907c601f8633222612d40d28178839b2e5448d40119a4e00fc4d982bb02ce142c2c081cd01ea004425c81df03e2249c3d3851d079a09b40948f1b06a107c60e684b30b020044693803f1366142c589816705761dec0ff81d3017a247c00a826703e107fe69389b30576160400881cd0972077c259803f0a162c4c25381bb036640b422184ac839b3ac42c080111a4e00fc4d9850b1626059c15d83671fae07fc0e68267037606cc1e8891f095a1eb47c38443880609120e6c10d0a1600fc0b380f51cea04ac0e98bb3039907fe0ff842f83a6247a1b3ceb1136614845cd8ea483ff142c01f816701ea07c413682011f0e18c41f8844903fe112c031819107b20282100c7ad141216c20f8c20107a218c43d68f868023142c15d8d27007e26cc0b380f5162605240e9891f06ce10bc51c8449088600447eb86310ada04347c3805704ce1eb43af81f0885f349c4d982bb097212cc00a8bc904ce3f5c02b81f1840207e43188aff1f0e1eb40f840118a1600fc73a8449088604ac318801116450d9e693803f0a160aec4d98167162605240e9891f0806101c27284ad002a015c5e4826706ce3f5c1008191085e3e1c3d685ae8b033ac469389b3076641d415e86d7043115fe3d582731a3a1a1c41c882d10a90a1614282d1016d15f67b889bd1faa234416989e711a9135e29684d68af7118424b42b18a462e7c2304007a142001a123c3871e5d037e3d484bf04ba091c335871104aa037a123c7a9097e0974134824701bf12fc3d4872d05720ac417b80df1941018639e8dc880bb018402e849c8af310441ef45778c4219da2bac45f08c6018a003c007002915ae0af8a8a8ad312dc51943418f5e0d022b3c26b04a21c422b2c10908de12522b1c4b708d616b21abc357002915563d683330ef228241388e930e2a2ac437a85a103ea))))) (q (q (q (ReplayFast.packedGroup 6 0x13942908c2d12b114863f5918d185a3a8455b8dc90a3b238c0ce89148a0313241f3852889cb139448b8969231a2adc6e4819d11c913963f58ea08917189489489d304ae122a26dc9730652258a262c4670af5130e1668c04895f25bc39590dc894f25244e3894c894b19ec4cd44a19a8624aa23cc9830c2a255a1abc35702121ad223bc8fd0a0222fa235c51305b2334a166c2cd0a25110e2b783f288831fac602442f8bfa265a212c9451d42246a089c113025d097622d825c883b26342cf899687e7227c27441f9831e07e21c8c8c705b224fa124c95105ae23d20fcc1b5177a0ad40fc814904920e4208cc947023225121edc24d13490ece42284da8757117424b43a7a166262a0fdc1f903f618cc02143a588a619421bcd0c30daa09447154347865a0d1a1abc10306a22ca4056422786c22bda0a2c15b04e61c54306878508ee05340a28226864f0c9c325435188ae192a0accd5902b234cc44042bf8c5209cc7778da503162a2c25885711a5d04a631982bf00c60584094423582b608d20cbc509007e37740cb429d8f5a0a746fa8cbb097220b21a3c04b1c621b0c44a8356868b141c0ed42c1832206dc0fd41f18a0e04340328cd681cf11742508344809738c43ea864b08ba115c2298895002a3c6c3f340118d421102005c00b0582004447c81f11a4e26cc025836f112a104c0738629064b2a2c2f6406f8d860fca025c00b05820c946938031021607c402583111d6226cc15d806f079630a43d8862914f901be0378fef00160b0419289031a4e26cc13983aa864b012c1888d271d6226cc15d88ad01cf3f8c1d2806f9a4e07c40e98eb08023349c0f88eb10022074c7f74011802201bc8c5401183e226cc0058eb10582349c018810b121a3f8c0258311057609cc68280110c52240c2798535064a32cc0738c28864b341448182f90d72339c38783c9094a14da085c9b31a4e012c188800b05820aec192810b12150c9636d800b058226cc6938eb10022012c188829d12063f8c19290b2853b1eb4865877904da28220f8c04b0622349c00582c10062004475889b30576241c1a3918b053a3e647438fe31a2a2d1c61684f112063fbc0b387ad158a32143bc812b03e10a763958d2700160b041a3918b120e3f8c5a38c2d12063fbc318829c868f002c160890700960c440088eb11a4e26cc15d8273068e17e430485fd1fde3e6401f81ff057e03642cd870f02c212ec03143479a4e002c160804b06220aec75889b304e634141a88902863f192c869845300c5076e086831e80bf07fc034404b9a4e002c16080111d6226cc15d8fe30096462c0ed890d185a3fbc19290b31ee2240c2788167158a32140f8812b00be1b8a192c00b05821cac89d42258f5a11843bc41db844a3f8c758800b05821d7469380310096462c6168fef03a6076a112c00b05820894481875d00960a7675889b31a4e002c160918b1fc60aec6168fef02ce142c6428ac50062074c0f8812906f23a1a122c3790251089600582c10062243c3a48eeb1fc5012e7f18d2700160b0475889b3057609cc0258d051206042c0008eeb1219042e0738b0280973f8c00582c10062243c4d9804b120613cc085890d066623e41b0875515ea26cc3d58d2700160b04018890f002236e471e410b9fc6002c160804b120600c448787491dd5012e00582c11366039c1d940119d62002c69389b305761954085827302f20b04018890f121a004448190571a09004669389b31d62042c0088f99057609cc112804a846707ac50184e882f309cc41c87ab02f1089601f8633110e08cc10142198ada3ada028c7ad103e014442a8b2b04ce0432100c16704021a2a085c0110016349c1608031021608640e98e868433042c8c58219044a17ca100c7ad068e1a3c23c8200844b349c00582c10062243c01280111f3230dc14e81d318e2241a10ccd2700160b04008913b13660aec33e8fe3043242cc481421981ce077a085d18b1fde01be6168fe28023349c00582c10062243c10c810b0cde36048c589b31d6233ec00882bb1fc609141928625007e142c2e58885098a00541128e8d00dd091669389b31d62058415d83a5007e3214514888520ca101412243a5864a462a0d2ca0303d5042e4d98d270016004475882c1006208646bf890f1d461a04486868d022a069434185f30d4e1a941638397074a0054098815701ce3fbc7f184f71a4e002c16089b304e63ac41d989030a6a2df408543a59a4e002c16080310432243c751869721ed08667f18d271d6200444d982bb043219bc67d918b02c230b47f78631025108661d28d27074e3fbc3188218874f002c1608031121e0aec4d98eb106aa0d8447c83a707871a340b083310dfd0e9e616918a8433002c1608d270062243c1b088f91d6200444d982bb074e462c09481d302ce241c10c8902874f00fc139868d034a03640b083310b350e9600582c1006217cc4878025074a30dc8c541298a1200fc0cb823501ea00540f881290b350e96018890f0d023a9a11ac0bd032f1424514410b82b630a405e8235032e053a045c03f0c62022a008c00b0022042a1a3c26d046a432a085c10b068e462c25383471d62349c7f184f30216462c00582c113ce15121a3c2bb1366349c00582c112063ac40b3810b23163f8c1a385f319f60c941bcc03f0c6212cc2858c851a42) (q (ReplayFast.packedGroup 6 0x96407284d507162f2c09f8edf14b6459a072c01701221cb401882cd009e02e64d78ede8123005c3cf809101ca18ec08c84f10ade38b412c88bb09620e2c05c83c08233005c072872d012218ec01882cd0f3e15bc71688bb096202e43f58ede809f1e74027410b89e2005c3cf8f2f1e26091c12c83891b9212cc4204021849e02443658386802f1cb4173810b0042005c08c84371c161cac0d3914a85cf1cac1734321839a0b0c1a442e78042042c00b8119086e382c880423189fe251a0e2c53308d106264728ab312d506164b684f3130d046600b80de822b14443a140218e56042c00b802112a225cc4c6899709e63d248bc8b91124e2ce44cf40e98b6a197c0c24021802e00840748941128a251c08c8bd709e63af44a4874311c208dc530835504f2074c88540e980420624012801701d2260c0e2896881d3005c085818900421d4c0748025022a07162798b110a4a1d4c3c083990b15045600b810b031200843a980e90642005c118900e81d32adc4b384f511ca2fac4258ad11192254c48b82e707f100860c480e90042252c5388948804303a40c4801709ea0c84279802081d303a400b8115128903a6074842506f503a60c4802512da1d44568891712da1d4408580171b361e0449683550e5a0714074437b802e062441489830462259a0e2c37b038a084a190c983130a17f44a28b91156e0c82118cbc1156e233451788e8832726b46bb8436831308c40c980170e5a08dc5888237031225a2118c193002e08c408ac115128108c60c980170a2604544b440e981d22e640e280c7151600546ad84130461144e0c9810b002e1cb411b8b1117d6212c46489dd12a5109600b811487f306f428c4193802e260c0c989850bfa0fe20c9c01712ce25142ac810b0e5a08dc5e08743180a233427885f90465045639682371621042e00b810b0542064c21281151369109600b83f9980a1cb411b42a1928a26244c2917d1d42279c61782a11235064e0858017135e3dc40c98349928213cc4a24193935e30147b882d7064242cc0c981a711c90c8621282a1834e23a20b7c2a113110456588872f046d042e00b872d046e042c04384f3135a10dc0e9844d1f71042e4b3896f12822c3c6028beb12a6186c46481d311c9037e3968086811b02342e040178216005c06f8115064213dc1a484f90e561cb48a5816f039e0b34602857b033a17f4467416f8b9e05ba1a4c10b01be1cac39680170f52170c55d817d0c4e0b5447e8959127e21bc47143218e561cb4190834906420fe2246d081126a241c29d89d9047a2d421fcc72b00431cb401043218216005c06f872d0f522aec0be8d291c050456395872d11fe0b344b481150313319c4b541158e5625a439688ff1282170c55d8d8881bf1cac190897312a2005c0858997022a267c1fc84f109ee258c06f893d0e5a41e40c4890e87f30c844cb8115133e1cb483c8b74822b0c844b9801702162ce4688824907f23b7a00ec655107216f408a801c87f313dc432896286431cac00b832107f225044a58947129217f439685131dbe184427c848d11890fe62968321002e042c39683f90baa3c348b3802109f217a42fe85e3119d17a646885e3851622d22eacf7109ee05be8a58c05059a05bc47e452d8642005c085852d22ce141406f452d802e1cb42c18aac81bf026c3d484bf04ea00541be852d0b62037c41c8775192114b650487770bd1027e264852d013d172e7868ede8b8f0ff42fe861080431d0c0108b4a87f300943c58d948693251c4a4851316e90c8600b810b0e5a219419083c51f710c86517846b04d337243a140bb857611ac6948a65017608fa0d5cadb11c9005e08580170e5a002c2e3872b035625444cf890f132e09a449e818990de062447a4269932e17f44b98edf08ca13e44b1826911b106ae08585c7002e1cb400586710f5206ac4a089471226252447d85fd04f6138c49f84bf1dbe13e446282690fbe314c470863316ce3cf4504810d208909a628286711f6209d40ed41ab8216171c396800b0bda172c3a9872d0ba906264b9810b0f52265c2328b7512c613c427c84bf0c66236415e803f0806015422583f916460d24370401782161ea4395872d0016178c41b895112e6265c49389a5121e09ec2e3899f0bfa138c4b18cc10312197419084bf0a0a09d427c843511b21f0c0ed8017035623d4319803f057a09a4225840315520fe22f1c10b0e5a1cac2e385cb001600942f1894717ce25222f1c00b0bc617b648e8c67123d178e3a985d580161d0c60284f11fe6173e73989048b971ea42308467098a125482283ff0b0213bc283808e8b8f042c396872b0b8d17263138e148b8f002c3a18c0509e217e44ef8aef1b920f1443f81da8b871abc33887a91c62434c50487791e2e12f45828629107916960058ede8b470b0c49345a18586245430a891c82171cac085416f88d602fc39e872702dd167e01f86988b3b26e4602459b938e166656b88ec8b2b25ac57989068b273be41be88b4895f271c4a4410b895e042c39685828b1b237c0ce88c28b0711ac0ce8d288af715ec468410b895e1cb4085458188ce139a2bdc19d11d912be2578c050a8b14142fc89af0816169229bc62b0851120622984808a5304346d644af895e250449f8c2d129914862378014895f1cac25744e5802a042424a44af895e) (ReplayFast.packedGroup 6 0x27c1698435118e0cac01c41578402242204ec08f015e005c004809c822302bc00b8009011e044404e4145921e258c46c8b3b133d044600b867104e61eac171814101ba1ad400a84b71cc503760af837507a102768b38dc90b49023e04e80af0c52005c13987ab011e074c2058aa9105a037454587131eae34d206ecb1b1ac62e62047c09d015e18a400b839d04e607340058437011e12244b9408f813a005c05782730c5207340058157073a1eac04781790afe09940f38d8d0d2e2a2c0a280dd06aa0a743ac8111130624746de893282231e1c2328110811f10dc00b82730c5207340ab839d0a1a023c127829d921e265c4b184e3124d023e0ab808e849f002c1278bdb1305093e264824f053a22cc47e429d8ea6002c0c68bdb1235063626482aa811f18a443f85bf042610445cc808f088d0276057818d002e09cc3148009039a002c6e4809d12d212144a9409d802e0e7414e809d132d0a760578017001209cc31481cd00160e7404e825988ca258a0c6c01702f20bbc15f409d802e02bc13986290012073400581570f5621fc577810d002a057c2a7834504c6096448e88cf120a027414e82d506c20ac42fd854d03190a7600b833304ff22541e74263802e057c23084950bf603f441c42598ea61324127825911fa0aac48a425980161192127c5b512ba0f941d941cd85c628bc0218b3082af005c3d586af0ce2155a070c5050399036e00b82e306660dac43382cb177a38a464b8da7043502be396804f8e56013c00b80af000a036c00b804f015e03840188303050a26b413f40e1809e02bc00b87a105c61c1a06dc04f002e1e8415740af815e26bc0058c04815f013c1ce8016809f1cb402780db1352243c14280ae809f036c4d48017009e263407081570ba2267c5a3897282af036c005804f1539038606d804f131a26a44cb860f01c1036e39580da809b15742c4858b087601340ab422d95ae23920b7c4370e85054e0ee8c04800f3d1c00340db809e005c11689931312093c06d896f09e622cc4af80b502a5036e1168993121643cc11680db049e013c51789af02dd093e396804f045a23544c48cf5121508b6396822c848f005c1b58e28845b036c0278025002e08b412c82471bf624cc3fb8a2f135e3dc42798968848f093c11680db009e009412387550fee28bc378802517be13c43ed4247845a036c00b82471bf623e414289be848f096412780db045a009451786f1048e1d64587892b0efa15646d14259849e08b406d804f004a260c20c8d5112063d944748a2f0fb613c48b1424f802e036c11682e5009e00941278983048e24cc3fb896909e6098c88b4247845a091c06d424f845a036c0278025002e093c3fb8bdf086e08d605f8259046a164426e42638a6e052a127c0db045a183c1278247216624b212cc5091391093e11680db009e009400b8419048e24c43fb8bdf09e20cbc6aa87da848f37ec00b422d845a233c482880d12d108b6027822b935a2f7a100c2d311a5077e46482d311fd049e6658f7081b7013c00b80db024e264c4c481df0092212c4af41df8402049e093804f1306036c00b81df0092256427d918c83bf049c0ef8933009e036c012800b0fee271c4c781d30295077e06d801703be264c1158049231108ae0ef820181b6002c87a8c05135e074c3f541df8e5a147c09382010016077a100c04f01b6044c00b41df809e260c00b8b11071d049e00b80db009e26fc00581138092052a030c21300c102e67b88af101721d0a06dc04f135a036c49187fb11a9036e02789ad15e102e65d28e7c80c30eac272405199062252027c72b00c202e44b9801709f2236427b89630f32243c0b389a9132e183c27887ad00a2077c13a81db009e37d4504877304c63e4c1e7404f802e09d40ed807902ce013c47a87ad09be16ac41686e308ce195440f822b188616cc4cf840b1ada0d3c68580db0226049a0efc061017213c44b984f911b213dc4b1805111ea005c3cc890f132e26a45d489a480a3005c14e8051040101863958060823325bc27b895e810313c40e68dc880c3046400b87ad00c202040b382e51b6e02fc02287271e8e08b20e6c09b0a29020608c80611a021cb40b68c0480c302e4278818500c2061400b82e30f5a02042d3854b03be2edc7a34185802e05040864081802e0b8c25984b9010105b678e80b681033d1c0ef404f802e1eb4027856d084202042d541198e5a002c0488aac809f005c3d6889519aa38a4504804e8217005c3d68461098a119c2c085a708da0f72072c9bf119d037e4b781e509ee074c4af40b98e5602447b8404f809e21f2048c5450fd5021e4b689e3186d013e00b833306de1de418480fb103d005e3958016804328ac4c440178042005c3968237009e02440d382fd229d013e3968021046e005c0278003010e073405c84f30e72260a05cc349000605b2027c0170dd2013c05c84c921d502e600b872d0062008404881cd04f61ba40c28757009e31143b6404f8e5a008411b8017006202444d68349086e07340e980b909e6260c4748739163e013c1898338817300844d6843703a6005c396803112d23d94472409181be008600b872d00620b34048824d004226bc0858ede8123024427880170f3e110a048c0910e5a005c01882cd01ca000c05c40e581221cb400b8031059a1e7c2b78f2f1c5a))) (q (q (ReplayFast.packedGroup 6 0x1eb43bc86e3097a2b042d3815f0b2e0efc36880148037005c00787ad0012006c016805f00e2007405b8ede803b003c00d802d0dd2002400b807301d600744d282851c1e027432a822480e317e478683c5151612fc0384073801e006c040805f005a118400b87ad00e6264404e8225011e20e448e81651a72158c4c7801504d62be41e7409d801e017c00480170eea3b7c2fc8f0d15163a4a047c461002e1eb4112854d107205942b18f47079e1c0413585208103002400b82bb050a0eea039c00f106600b6278810a8037002400d8073005a027447a4073803602744cb402d803600740168073013a2692039c27b00120a14039809d12e500b6004801d050a003c040802d07b62482040c01712e60bfc48b402d8c2e003c00b8edf09f200b404780850df2249a016c8c1049a236200ec031121d006e00487530036007447588ef11b623942da818c803b006c14d800b005a24144c8801d12d100a644a801502be0f3200ec00f001234e44c78029003a0f147a58958803b142c00e4029801e002402088cf178e17e41e284bf005100b600d86170059013e00b81670f5a141c1a2810d096e1084436402d853600247f5401d802e059c3d6802d097e189c4288a090a9a361200dc00f0012005c0278167003623ac46e80b711ca0b941b9802d08ca238a00dc00f002e013c0b380090036241448e8969050a0b941b9802d1e6e256200dc00f002e013c0b387ad0012185c00d833303ea007414280811dbe245c27884f703b609d448a408185ca14e200ec01711ee0b941dd401b801e005c02781670012006c4b6890912420a141728373005a11944ae401b8c2e003c00b804f02ce1eb4004808f0576002c142873506e623fc47c8081005a132447e83e509ae28c41f28017001e00b40b387ad05020a0c5dd8015096e16b424c85b5002e03a432e85c1003a006c37183d51bb5023e007801702ce1eb441984f10102023c48b82e50e6a0dcc1b3408f80e613dc734827d1256023617281d68103005c0b388f711fe0b9427b8373005a23f2027c753001e002400b816d009e23ac47788dd11ca22f42da84c909f21db46bd8867048e2dd447680810bf20f142aa884314f220e407d80148103002464688bc809f00240b6804f132225b406088d2809f003c040800902da013c46488bf119e230c13e8072809f003c004816d011a24144b484f9009e2f1c13b83c4811b00240b68041001e185c046883309e213e413b8b7f12d616d430885c107fa0f840174081802e0ccc004816d0f5a02a446488cf1182185c1238edf13a2020425f808e815300240b680a9123a245c060c617191902a600480a9120a25a40608bc704ee3c32060c96900120f145e340a9848e005c199800902da1eb404684bf10660204047c1f50ace059441c408d801205b46e48832801f1cb40074051935a012421b400f8e56003a027cf0d0e89003e007800b0012014402784f300d306ac4b4404f80a2013c04e800f001600240468d1100d10236007800b091101a65b0897280a3013c04e8017001e002c004898311d2246c481896704f601a44c28073130e19c404786af1c620ccc3ea81e1038e01441844073830e185c2da808d1dbd01a64b38903001e246c13d8983001223a40c38617009e0274411800b002e0e5c3ae85b31886023c17c85c107ce0882007c72d0e56005c05787ab001201cc054833306d6219c1238dfb00d2325c40389ad02da07d41e78271043632e45c58fa9001e030415486fb15de172a039c0af0012005c33880a906660dac433824705522a8c0398215024237a464e86b503922e2a054c0af01520024744808f850a023c4cb88f5168a20ca047c08f13ca24cc46f83391d79027e27889ad087e272405f82e50fae34f2047c7f7126101a600b87ab06660dac433809f02060424172883902d60aa41e78271090d017e23782628073185448a4009804a1cb43958009011e02bc04e801704e61eac01c817900be036c4c6899712c625cc21b91670b4a02fc2c889ed00d1036e0048017015e1eac01c817900be10dc0ab4069842613bc5dd8ef913ae00542488e6280bf08d402f40398012023c057809d135a00e4487899711b204444cf4039815e02740478009007205140348689002e09cc31987ab155220b44d680db090e060407f8613131d03fe00580fe83030b8c0a083d30426325c24a4069802e09cc31987ab155220b40348f9b0ef236ac12b818081b702bc01c8145002e09cc31987ab155220b400489ad011e45b43a9808f188a002405780170992061417180db16060d5453083f50ed906162648753188a16942e781851306353446741858bfa2f4448f4145802e09cc31987ab155220b433880691a3a1ad458d8d63163900e604780af013a00e40a24157811e459c5634039811e459c00489ad158d00260578009002e059c0bc82ef0a0e0dcc56086e2801302bc00b8009011e027401c814482230b4c5ba409d8056005a01cc111015e005c004808f04e61eac04e82e3030a037401c8461098a12541ff84ef0282027c7208569002900e604e8017011e02bc00481111b9200e44b4896b03be2dd201cc01704e60b8c00485850071027e00b83330a7100e68b38c451b923b7c52181570072263c46789051676256201cc6db039e00e447e8907146a2e340bf81a903f500e66e485010d9e) (ReplayFast.packedGroup 6 0x143c49383f100c6315c0cd826f0352454201ec97315a606244b140278db607fc01e8027026e060647f8a3d11f904de36d807d03fe00f4013907308ce16140c082d5180a1d0c2158dc90e7a04da16ad0110e85060636d807d03fe00f4013907308ce013c337818105aa3014221895b147a25aa16ac929126a237c1d58ddf0a460fe448841818b0a0b5460287431b9206743ef843f026e0cfa01ec24d0302073c197402783fe009c47f890711f623e41ac803d1d2d0aa629186ee807b01f401e8241985e236a01ec04f0cde141431684bf1e7a2f0445f82bd080e076a013c1ff20e601f42338585007a090460283f7088626644a490810736009a120c03d03fe41cc03e8585180a0b5421583bf026f09f43ef843f123e0aa412081370a7d0efe28284670bc602a42c084e908be118c1ee8e4103f900f60ff907300fa119c36d863f180a10ec1fb8443129200f41df44438676182c46e88e50e7a203445e443b83fe3014027863f20e601f42c286db05aa10ec3ef843f123e252409b83be887f0cec1b18913004f00f4013443b897e18b43378f3d01c107fe03e804f031210ec47f890703fe23f221dc04f00fa06241f7804f00fa06243d784670e8613c46e48d83202106263d78467208a0624231868c884b150448343f988ce098424b83ff08ae13bc0638c2b01890fbe11283c3847a09c6569820083ff18246d841898f5e119c822855304e215d20abc60b0c12238a0a1c66f02ad04a63a180ff81fe10da03ec04f00fa042e3a18437084e26b2057c941185e239203ec07d015e261455988e8815f01f4588818880fb2a7403e810b130a240c3a189450442259c0d380af1235042e03e80d98e8613cc1a481a711fe08f44b5891706b6211c21c85db180901f61fc838f16220fbc6b88221009e10e41aa8743071e0be4139862f09f210dc4d6810b05de03640ff83c300fa050c25d812887df0e3c588804f0c5e19bc3a1838f05f209cc27c8437135a042c06c81ff1c250f7e0268111003e3c6c22d840d07de0f7a088c36b1bf604421fcc3f9130a24c4602874322d60cec081891a87f30fe475a4419962208f21fccb1112d630143a1833b086e040c48b43f7925224d461788de87eb10c410043e9910609921f3c33b12290f96218892a87c7148c0e640838a46020a12ec07d0d661a7a0dcc565037206d400a87c504ba02b2183c36b060d0f6e2b08af686cf30342c78bf910ba0d9a1eac6e90a4e0f3e001807e879b06ec362836d042a386219dcbd50bb60cea026cc5502824002000c00100990f060008f84877f0004246405d80023952004c00900b90e9e00483a68777002424e41438012050a1d9c001155d0ade00482b6801b002400643a380120e8a1d5c00907ed0e76004887080ff000403f42418002090209bc001026d009e00080268737000432d40cd801203321ccc0091c890e2e00486de8713002472543878012308a121c00104850e16004874086fb0024265437b80020fa2092c00902490dce0048e1c86cf0024689436180022a3a1abc0090bfd0d3e00086f2867300248834333801240b208ec009023904e6004813886630004401432f80123682195c0091f850c0e0048fbc85fb002432b42f38012418a173c00920450b8e0048fae857f002471d42b18002228a157c0010b0d04ce0008132855700243f642a9800229d214ec00107c50a0e0008bf6850300044ec427f80021df213bc0090f65099600489a284c700243d8425f80121ed212bc0091249093e004894e849b0024486424780121ee211fc00911ad08f60048970845300244d3422580122672110c0091315087e00489aa840300244b041e780121a4a0f0c0091329073600087608393002447941c7801224ea067cded019e2aaa0d5c0b106123f7c44a821308ba07f20d2c009137e269a0abc7af0d6a1c2c38684b702ad0226004862b03820e14044418d80122b6c4794185837a0614641834f002a0df46a34187834a01ca0c2c109018e11fc1bf82f3029d0606004894f004a24ec811827d062630846cd8b51007a08f41cd87e3043e097a0b9c35b02e505ae357816a80971954025803a82fb0f1460241798c5227ec3578d5921de30e4645810d1d2213a20acc65502b200ea0b5c16b0c99006e0b2801a82d712fc31385ea82af09ac00a403d800200f20a2c009135e11d2088c7031da5042e4668dfb1261019e35b87a500cd040e08b89ac81ff27744d640fb81f60742025c6af009502763d7809c81f7134c1de40eb84e607b43d782e301ba07ec0dc8b37021a2eda074c0010e51036e00087af0f1e195472a876108ce148c82240c1817e164445a40b1820627bc1ab40af89521772054c4670a0a12fc82285a9092a1ebc826409d82ce1cd445a408f8a563672040c6af0c5243bc61c81f080e7119c27440718c2a254a02fc7a30d6e38b2027c0090e6100b622b8578803b119c6d6401b866209fa00bc7af04e60b8c06e823e801f09cc3148b3280030004004c0250e561cb40578017001e1eb4004801b016219c4016805f00e2236c472801d1bea28245e38271009e22f200ec01d001d01c600b800f0f5a006c02f80b1005a19c456d890512d201c46fa8a09178e09c4467804f84520f3c7c9804e80e3005c00787ad00be0076573801c80bf00242fc817d1e1900b600482850102243a00ec671002e)) (q (ReplayFast.packedGroup 6 0x38417b80cf01f7031c1bf82b281c315c407040ed8a0a18b425f80cb01362ab407684c91d0a177446040ed922e211c1ad85db0871032e282857102ba02f401f85a90012032a074c57112823a1446280e1817a2a12065c3f120fa03b2041c01b0106087c4878951004e28ec4b940838106109404180cb01c2256c6df88ec81c3032c041801b02ae3ee206dc1571559032e04180cb19de1d0a065c083003601ac013807d078602361348593026e13243a184f7127e177448a40838036020c48388fb048201f4027808311fe006c47d8907031224240468bc1117d023603e88fb0bc62ddc47b408380fa1414027862d097e006c0358027010602cc04682f7008211242038403002a032c067c0cf1d0a2ab430588bc819f0b244a040cb8d5a1aea046c08d049e02be11e8bc1047d02360468e8514762312046c189128225b45da850512820c8c0c4896d1092073c14d80e10472157c538843d0ab21f8427383fd02e2179a041c01b004e02cc027807d004e006c041832f009e01f4013801b010602bc556860b14762382041c0cb0c5a12fc20b85850bc60af4203801501060234059c22512d628ec4a4408d811a0e2c1f4408d8e86023451d84c91296244c2db827b01d102364a0881d122e140c2ee88470fe6133c26681ad09b1020e3378f3c8037020c4cf804f00fa009c035801b03b1020e041806b004e01f4046836f05aa15c40af87af0a0e02f47df85ab029e12f409083ba811b020c035807d009e09a43d78167105e09ac7b990c5154d020e03e804f00d6009c00dc1090c5a1ebc0598083003601040eb808d1e360ee46f1401b8166141431684bf0f5e11241f8840707760054135801a811b1ebc83a816703ea0432041c0b30a0a1ebc1a0827303da0eec0b28421003501ae013808301f601ac11283c300d609340418225011a01f411e880d047e15c4282815d017a301430581c90e7a00fc1c680ed194a053a035c083004e41cc2a3814301060234098802700fa013c2dd848909e201ac04d80cf015a2522067c0db155901ae24490730b0a105c067806b20e637c44b5406b89120d8c2af806b0fea37c428141438106061c0134083811a01f4041899f02120762041c08d00fa020c48381090a81020e046807d004e050c0418225047a09c4084c7af02be0422041c48906322ab40418cef0c1237c44a9408389e20c6404190388287057c3d78d09021312fc073c5710a0a16ba046c08d07de0234212808d01ce148c5fe8d0881b718241f3408d804e023410f890f127a2c944b9408d80fa1414027862d01ce009c06d824d044a071c11e808d049e0b9c18983a1073e20340a8825b047e301430581c9057a00fc203840307e200541dd812b0b3e06cc0c89150811b08f4112862d02860cac602880d17aa182c046823e81b701f40738523004e042448387ff11fe2ab430580db11b504265fe8108819f032c27c80ce831318b425f866f0d6a224438782751b320052046c08d03ae0bbc46e4109830e24b449a8aad101a182c46188df05de075a073c0e7021207644cf410981ce01f468484891b9233bc55686090c160cec28e40e780fa013c01380b301ce09342a488f881cf013c03e80b30a0a009c0738fdd009e061c08490730e8637c4067c27d128223241ac80ce830f071c496852b0755039e027807d0166009c07380fb843e209c4b940e7809e01f40598505004e039c07d81098c5a12fc112824f05ce0c4c5a883a104b605442d4855914e2099433786b5034503ee03e8027009e02cc0739073155a03ec2ac8d9b1be2250207dc0b30a0a12fc2d481511a821f7c1d089490676244a073c1c7126a24b449484c9180a177430589110bc6237a059c505097e1ebc5a085a702ca0434346826b0aa5022e0dd8ff8804f01f4013804f0c42022c00e82688117141c0c3403d830e3722013c07d009e009c4cf8973007a2544487807d009e119c5698743180a2034617896309e217e446c88f5097e368c28782bd007e1a3420383f100c609bc0cd870f016609541a2403d807a267a013c08b049a241c47f802700fa013c23380fb11f6039c7518ad3178223f445f8da30b8a0f1a07dc90700fa013c0c48ad311f9022e0ff807d009e16ec045896b01f628f44ad40fb92920894233880d11a2368c056c173123d022e0df81ff011608f419580ad147a0802056c07d08ce203411f8da307160d3c12b408b80fa119c0df81ff004e013c0ca808b15a61d0c4ae8dc90e7a4292045c04f00fa009c0ff81bf032a161425f862d155a1d0c406860b015a022c05488d3117a118c2ba86a3078e39b4346826f03360d541ad835d06be14fc38785d71182120c6d58b370db209441f682b9082a0312045c5050c5a12fc2338da30a1e03ec35183c706b6022c46e40fb81f62482056c5050c5a12fc23388c511c2143c045c2bd007e022c203840307e2310403181fd033604240568337002906564a0878b026e119c28283c706b6245c6d1809b0b0201cc0548275080615d40628195216d06fe013807d009e039e33780e70162119c24a81fd08c615d422b831f041e1ad470f81be83ff009c03e804f031207fc16acdc9091107fe23387af02ce3efc28385ab097a12dc2ba8f1b112a1b9209bd12312a5009e03e804f004e267c4b9893d15a6258c25f862d007a3f744a88c2f0a1623d42338da3007e) (ReplayFast.packedGroup 6 0x3c04114404d809a001403580530b36014c0268001000a30144e389b5129206745e088d080a70134000899b0e8607940ce867a809b000400282a1000204d4002823701b2013200bc001002d0136000804d0546001411b8c04809b000447688f111d22d1c472401f88ce07a2002c005003e0bec026824d0182002c029828481830134002801f000208a402780b71a86080204ac36507b50136000801f000a01340058053050a05b44878dfb012a033447c4053800a1744027404d80a60134002804f003e02dc6028619118e3a144a940b79b5a102c2b881ee80a700140278427016e013402980c11a86258a060c001000a007c027842702a6141c01281d30c4a0c0406080e1094222541c78c050c3214ac0e98df10ff20c444ae8aa3079a07c2070cbd5044e1a5c2ac83a88183074c48a8f27122d02de00f8507000a013c000801d0b0201cc2088413095a076c0a982ef0c4a099c160404d800201340008005009e02763a184270231014e002801f009e025402985d1013a3a14116409d8ba22b5c45e40958ba235dc3334053800a013c2e880011cb237ec026c8d51d0a25ba010c2b70739007e010801f0016014a013ccb7039a14ac4b34021800a007c0058026803f001429e802500421fdc00f800b050a26ec0b64027809e00840008c05084e0772010c001000a007c15d800b145e3b844f88ccb2319007e002810b009d00160028021012a002c483828505a603044684005800a009c0108603012a002c7b8801f02da36dc05f80450e4e3d1c69e401f833a3a62002c095000a0a140138603012a002c1b58021009a007c2b6840d1de5001604a800b0042027414280c105a6001446c409d813a025416982d1004e002c010869d0c060a6c012858d1ee20ac41b1855f09e215642b084e707fa02da05dc4670e79027604e8094816f17942ef8175035d0276142800b00420004233873d0afa13c42c080cf1b910256013859b009e009c01089c7180a301c04a8594804f00044cd890b013a009a050c56504c2005204ec09d0002242c01080a100160b4c46a80b70412457a05bc001013a445a050c09d0e850256177816701290276000890b1336009c010804f000207941778167023202563188245032d00860108001012a241c40d8eda812b0004010809505a6235446889ad13cd025604a8021138e0eba04ac0210002262467a88d4804f0a1433d40218042009c69380950b32349c000867a812b349c00084a4804f111401080250fee009c14289ba804f37ec00081350042395c4e384aa8043009c00580010042002c3a1800109e62d4a03cc001120e271c4854027846a000400dd15d08a9005e11289c70451000600d8017001602ec000401780f2000400d800b002e02dc78e801b0016000403c8027009d01e600d82370002006c0058b6d050a240c04a801b0002002c5b68285120605b401282bb0fee23e41678f151e6a1ae40e18ffb081e04b407188fd10962412000c01b000200c4166801b001600043d282bb0e0d0006000801b00160aec035809d02da0284483804f00f211dc10240d3863a14c484d40a180360aec000806b001602740b682d311a2013c03c88c71b922bea03cc4bf0a0a1e3c06780eb0ba60c12035c5830015000600d80a100d600044878903117e156c4d081de800301ac00d823701420e5c01286db05a62364466823f11a2156c29389ad0862162c121800080d7006c15d800b009e02840b6823704e60384317802500d6010c286901f0426139c27480c71f9d01ae00d800b046e05b406982bb04e603840678079018e0314035845b02820052070c1b5139901e603c821309dd034e1b583de819f100c2038f47003d028600d8237001600946fd80a11206241c744811703a9028600d8025001608dc6fd80bf00f2013c15d8285022e10dc05080cf22d63dc2067c0cf07ea0892067c527019e0dcc49a40cf8a4e2ff41f2400182660002050c42304e618bc05f821309de34ec7a3849f081a1244387868d0202041a03cc23700161644069828511f1006e00d80a10f4615bc03c80cf0e86372406dc4bf02d2039c09f8ef6819f006c05087a30ade141c1f940cb8a4e259a050c0a108320882050c079003600c437480a1064637c43f2896681430d243a1408d92262b3c1de408390b23bba03ec96b1622261203cc02b003501ae2018cf08037009400d4027802e1ebc0b382e50e6a009c03d82ce804f188454580150bde038c25b81c3081e1c2c7fd868d01422c9a00dc04f00fa006c013807900d615c46d6826880f3013c3108aef151600542bb90ad165e0c5c43f90d5008a0bc41348621067a141c50180f109d2028434681a2804f013c03e801b004e01ac0848079043e243c4b9896311b222ac5e3893d0c3e154447a4079809e009c08485710a9e1222035c0790c422bbc1a240278f5e18845778a8b002a15dc85690cd165e0c5c19e85ef0e0a09ac43f8d31097a0114346812504760bd42838a030235006e013807d009e020c00d899f03b212fc3168973180a3a1430588d9019623d200dc0cf0302006c01380b3019e006c035802700fa02341008a3d0479023604680da819f006c01380cf0166241a067c07d009e18b425f80830036009c067824d065e08f4065880d047d033e03e80830036033c0708572819f01f40278083003601ac01380e901da)))) (q (q (ReplayFast.packedGroup 6 0x1cbc02680cf175e03f408d89d122d1046e3d781ed0f1e1a5c13f83c70ab20d54185904481fb245c16388c8819f000428381671dde22b4067814d072a06c425e83b71581033e00085431159013600080170df2001415d82730f5e03740a085151b921cbc0268f70813f23a4162891a802f000400b809f0e5e033c07bc0f70001035648d82c71199033e000872f002e027c0249168802f005c04f80591ec5031e47482db1199005e000809f0e5e45a40008141019e1cbc1398633002e032c8b1807f045e031a067c00120020c3a063c4b50d661c3a00bc001046a033c319872f0282084c27780c7002a12d400b80d5093601fc291849681ab000400b82730e1e128c155847308b60a3c6e29064802f1acc00b409f813e0144000400f96b2003a002c059000a078406a81a481d7000416f81bd152228bc5f0804303f2031206ac00503c208f406a84650401038e07181cc80bf0d0c6e4400f80021e9c07e400580b203ac220800f01d6001402f816e80cf0bec03340fd85ba0ddc5ae81f31519003e075800f088103e600082dd056a2974277837519b5003e00780f9007603ac60280fd1816046649f8615128d003e075800f02f9040661a8818801f0004075800505d218a4139816f0202003c03a818b0085040600087af04e6001431482e901d6040400081b10e8613c40288dc90f5e059c25e8de30b61045e7ad861510bd00f631484f1007a03fa080c8ad107e276c021815f19ce1fba07ec92b0c2a24ca07cc0eb088203ac0be800501f244dc0bc40f981d605ba052c00113de1abc314887f15de30e419e8015014a03e2065c52b019501be03780fd08ce0d142838167092a00dc362810102ed03f600086e904c6131c24081b1021621540b080a704ce04bc07e8014821700040d88063051e09b458c80a282030d44080806320920834249801482030d4407e90330201040e0008a49111e070c02b80a31ff903b6357832681d700142058743180a13c406485f903d503a622c8da281cf000425f850b0e5e0bb401f911f089611f40f340e3870a14ac8b840e1800212fc313850b05da00fc15e841f06d2101407080a30e1103865458f3b0029036e00081bd05be146206cc00103da15ac41f40d5800a27744e740cd8076030608f8cb7128902de000862705ba145c2058ee100022bbc23840b382323dc2056c001009202d409140058002001439787d881371e8c25f86330a160af401f8ec508960f645cd9004803b1384000400580021cbc0028059003a000c01d809b180a02b42fe8d91126902b6001803b1266302c4a3409d8ade1e8c06d409b80560072046c72700ad01f64b584f911a101e6000816705d6141c079406b8ab209fa02dc0a301e1007600e80598e5e000200ec01d000a016c3ef8059131e265c4a38933138e0c5460289930bf23c348b3806b130600044b48743178201e4467406b928e0abc1e0405980b20074002805b0fbe0354774894912d60c5460289af22ce01f428284bf1be201aa03cc055057901ae4a4831508ce432415483a080b7007402d896900021d0c60284f922ce0124467405b80b200747748743000225ac67784f900922342029c001125a404427c80491185013e05d804f0152118c4f7401d800200740298969180a3c341438e85119d0166633899e80a70074633896b180a26bc78691671d0a17a2027c5050136160403986b5080e100c81980c4809b26bc78691670282042428a40318002141404d90ab0b0100768a7801d034e1d0a010c98502aa432200ecc05135e459c0818742802f1174251400b885e267a002c22518ce0782000c017000a00040058d29145e11aa000c01d002e00040028031009e242c602861911fa186c46d890f049a3b8418b85c51b5100760298001003a08a40278017009a186c30c81c90402074c05b802080a700740008229000a005c1668c050c3618640e48ee10401007602d8059003a014c026861912c6254c51d86e880a7005c00282cd009e188c205874309e216fa00ec059003a016c00282cd009e16ec00b85d900d6014c026406b802e007402d8005009e0c5c34b806b016e0232035c35b069d016600282cd009e005c000809d0415014e30c81731229007600282cd009e005c000801d00b2301430d806b00a6077415288f480d7007400282cd180a186430d80170a7a02b202cc01d000a0b34027801700021dec026861b0c3202b402981dd11ca35dc74288bc80a744a44e08c6513a5007600e807900b50076374805b002e013c000804d00d6186c30c80ad00a6077447a88e5003a016422640ad800a0b3401280ad018202cc47a40c1802e28bc77089d10e8502ce0008cbc815b005c00090031dc2254a035c04d0dd2016c00b804f000226a44b7806b00a6077400e8059131101ae00282cd002e000472b80df0911016e0028017000225340268619127e250430d88e103a6203446240538dd2005c00081850915013600284c2802f005c02d8001009a014c00b805b000a1ba4059806b002e016c02686e900f3000451d896e80d7005c02d8f01009b001400b805b059a030200bc001000a01ac02680cd01b2033402680051366005c03c804f0b763c0405640d9800a26cc25740cd809a00144d9801700f200044cd894d12de248c2ee81d109a21d0a060c001094d01ae487899f13523c044a84053844a) (q (ReplayFast.packedGroup 6 0xe6204ac0010e5e0252052c7bb1cfa183c8c14095814a00140088095000e1eec0e987eb1c0e04bc68a40a5800a004404a804f0fbe001c3dd83a30586247c34e837a812b28bc000872f00020a1c0038087828a047203bd0b302710046000872f002101d647182c5122901963c488e4806f248c16288f08023004400380051a0200dc08f801300a703247b8405191aa0b6c47840378002001c0088053009218f402280050576014401b81670a0e019403c80f501de02f410c8001002a433486a8b8505260f22029c6f9006d014600080370022001c002811d0df21e647618329070d00de00380111a021f2c003814b0002001c09a80050576012469d80bf1e720d545f1802d8ab20eca009c017207a0b6c1eb4011800e014403a80110192016405c40118002001c05a8059002208f41948200802300043978001016a001c26d8001000e02d43f58f710002014400380df00ea014c05a80250022021c7dd84f71aae2452008c001000e014406f807500a602d4009801109ee256448a866510ee156402e802c802301440098025000e037c03a8053103a278c4b48af7050219942ac802d012a004418d8c3101a614bc21a402d800202d4016845f006d01d60008051000e1cbc03a80c90696463203ac6f90025014602c800100a2001c002801b023a02d4194806f870e258a028c0010e5e004c00389af0df200c61cc83b10239004e000872f000e004c0a5402d800206c41fd8033005a01bc085812b0242389408340138002004c003804900a202e2009c0010026001c09a872f00621fac0938a2f002500c6000827906aa01d40de862b081202942f8401b86660b1c1cc401380021cbc0098007135e04e434a83988027000400380b50035001e0028031000e004c02780c500ed033e2d08118818b00144dc8f2b0c52141c14e85590465028e000862910f603844f780e680ef00140038031009e1f7c009825f000201dc00289b91e561cbc00282bb0146029634b828081470004314833d1872028c05282e3199e1f2414c40a58c520314389870b04de02940f340c5a21e130203bc0051372074c795406b858e2452021c7bd000100c60008007000a0aec01280431a363b0c024804500d601dc3d781670a0e00c203bc0010e5e000400280070086346c02483c500a23dc2035c1c9058a095a021c0010026001415d862900b209cc03580770f5e172402186590116080c3898715021a1abc54582ab0496393203bc005000e01ac07c801300b20aec03b82730c52031402181590116143407e8103002a033c0fb8e908207104c273805d0425033e2868ccb173213ac109841119160df40a38e46818b0014003806b00262ebc000800501fa382c20580f900b2031453c80cf029204f455e8101862210ca062c0c5173103e612b82c7047d0316705840b007603140678e7108fd033e5458a50818b382c01d8e7108b101ae000801300b2001c00282bb016a033c20e862900d602f4501832480d7000405a8005057601dc02c806b012f08840f0807b9096080203bc001036e01da035c00100b209cc05a862902b201ec6598025012e104419e84ef0d2e01aa04bc0010146025c013849280f718a457740078002001c0098005057601ec28880b79a76094c61f8c69017e299c081407b84460002003c013000a0aec03d8001000e1ae4209856d174603e408080c5089e3b8a03dc013000a0aec5b6800700f615dc0c980b7078a3dc205bc0b70025005e0e482db047d004e00b801300021cbc00281250262067c0028125046204c679589b900aa04be86382c31e05015600082bd0c660152092c059024904b612782c304ad0496002832104620b0c0c1404f8b462542009c017000a0aec009804f051a144208dc2d711c9013e0008013002e0014027824f05b20a1c11f404f80021cbc0008005002e004c143802f02360004002801700260a1c06e804f1ee2001409282d91186232418a852b213504964a084f91189013e0008005050e00bc7b88001050e13c46e48581009e0ff43088f28823717f4084c8cf05b2251a06ec42d12a100be46882d91291008612782d70391004e00b80210002001428880ab04a629240098c3f18d2385a010c021000a005c12782d9047e08841128ea907e900860008017034e3dc439780210bfa2b3200bc001000a0aec00b8225021208fc16d82c70392095c39781e10bfa00bc08d80010e5e089410f8201047a09cc3d780dd10a607840928265171a06a40fd817f06ad04963d786b51ca61c42017c001002e08940028109047e0b6c0e4872f03c217f413982bb004a046c3c781ed0caa1a5c2d9802e8237000400b822502121cbc0f085fd056e3dc2084c017044a001415d81090402049412b82c50392033c08d41258df2005c11281090402046e30483028213000402c8799000202d4786830281e723ac16d88ce809b2344163891e805f17840d48c0103f5005e00080170f5e001415d8025009a00bc68d8ec30092141c0b38045006303cc05e882f04d60f4c1e881b106aa0eb4560402f809a005c00282bb0df200c402c811b0013000437c80410a0a0424855802f024a002423d81b1077606846a741258002141408490ab0df2010401787af208a2c240868f471a563b8c1f586ba823f23d416d88d88063016437c8031023737247b1404d8002005c00282bb004a) (ReplayFast.packedGroup 6 0x140128507015634ec05f825301f60d5408684ed07fe275c7b883c7145a33bc3518fba806b070c0f14033805600740198047002e00f401a89b90a5601a2023c02b000a010600082e1111e34ec05f80fb011900ce00e8033008100d60e6865502d600ea019c0bb00570074015801d006600d4020c9dd007b005c0bd40358002001401e8627006900f6065800105c200143e8807e8067005c00e8033137204a40bd40338002001401985f91e1a00d606b837f224100ce7b8800105c2001407f8d3b015603a420d401d803a078411e808300020014019801d03c20bb401f86330a1612fc43d82bd0092447c225806307b209941a6847d1c6a00d402d401d803a00cc01e80410087265c4b188b312e50106020916700d614ac040803b186101067b8819d002e019201ec033003a00f431984bf0a1600fc22583e10146004402a808e807b01547b84033806600f400b8041019e11e4588806a808300f422a4033807a00cc05b403d803a005c01e8043002e0104028804f03a6011a027c9830ab60f02023c5fd008e3d9a020c01700823dc419084f31306074c3a74047864213cc3a7403d802e3aa200ec005003a078401e8047047a09940418049843e028c15e85c7044900f61108017047a00f40968b10807b088411e84f300662e44112401d802e0074024805f007a265c4b9804f04b100f600b8067019e459c01e874280d701c44b44067802e3dc4032c1311559011e000866d016215d402380a108a6198202fc001003a0bb401f86330a1612fc88f844b0aea0d34026c467092d012605d801c806700041768c1c803b005c00e8033086e3dc406787428067007421b8f7100020bb42fc842922cd007600b8033003a010e4cb804f0559007600080330c660bb401f911f002e097c002804900a2007401b808b083e086c0808c16806f00dc03f401d80020014058804d000a02c400e830d1fbe0c2453b839303fa052432484570c8e010c18f405183a60042024c033002e01040248f70809b085c3558e330ce60e92024c4f301fe0c840e54041802e4652019c0170c66069c06d828b22da3dc401b8033085e1732019c25f006601fa01bcf5b0bfa0bca019c005004a02c400e830906aa0dfc00a845d0f6e07f200ec001000a38cc25d8005004a02c433984530e1607f434b85591cd9005e000872f000a005c00e803300020bac19686e914c60dc47158ae505120a641e480a702b6043a019c001002e00746808005006621a402480b3006e463427b8075137e256201bc96900ca26fa019c001002e0074002826302260004175832d06d60f2c1448306803b0004002838f016a00741008017065100760008005016a005c196801d06e2052c3d380d0803b000400b80b5000a0e3c019801d231a00dc01d805c806f0004002838f016a005c27884f700de0f3410c8344803b00040198017016a4634000800502ce0e3c05a801705d613c427b846700de139c00e821908220d1444a837901de084470d40338002005c05a814a803b00041968033068d005e00e8037008a0f1400b8f70806f00040028dfb00910076000800505d60cb405a88ad012e0004002832d05d622b405a838f08aa045c8b3801d00fe01b440580ec803b0004002832d016a0bac456845522ce045c02581cc802f0004002832d086e059c3d7807903ea02f4417400f800209cc1968a6306e21e94833400780020cb40d5400580021cbc00e8005001e005c0848007043a199401b401d802e003c002824f05b208fa003c007000a003c00b8109003a010489a839080830004003800f002e007400281091e5614441a98b91005d00de007800701c61ba200ec9ad013a372200bc0010e5e003c00386e9000a005c010801d01a614ac198401d800a003c00b89b9000e229400b801d00570f1422a401d800a003c00b8007003a26e200bc00f000e1ba40028017025a00ac0678037000a005c007802b019e04b40038003007601040988f7080830014007812d000e0304374402b800a003c00b812d000e1ba401580a5006f1eec703866501c500ae002800f002e04b400386e90006026c066401780020a1c00b814b002e003c00381a70b7245a200bc01d000d00464b585fd12d1003e000872f000e013400280111a36003c1e2801705fe017a007c001000e013400280111a360ddc02082bb002e1e9c17f800f03e613f46808637079606c47b884b909e242ac2244017800a013400880f3000e005c06383d504560142008c059009a001c0028011024602b4032807509ee00ac01b8bdf21fd00ae01580068023000402680050022012404f8065078a42ca026c059000e1ba4002809500ce03e407e852b1fea01341418bac809b001c062800500ce02547fa80f901fa000c17d82910076013462d806b118d03160028067012a3fd400386e901f203f429589ad17be0f3c5d6406780b2019a041c8b30401019e00080b500ce1fac003814b00bf017c7b84067800202d4003806701061cbc05bc43722d10256000872f0002001c5ce8aa5000a0aec1bb8bbd0a3613c45ac80110706445a008c001115e001e02c8001000a004404a89b90492144400382bb016e0312069c11b12810316010838905ae0f5a04ac0010e5e00040028011012a3cac00380c504f22a4461f84b101d6001400880951e56001c06282bb0a6d031606e838905b2))) (q (q (ReplayFast.packedGroup 5 0x3dc4000801703ca13e479580e4804b0054010800300022504464896f1dca25aa010c0050002012401a807906e2024c03d807100a2011c00d8c6f076a1f2a00dc001142a1f2a00ac01500023dd47b88017800a00cc16580fb000226b428a8dc8802b005c01d8005071e01740028017180a00d40248001002a006c1b583610a72020429181b904c50056002803b00420734002838f006a012400085230a6a03543d7806708ce01342b289f302ca125400a809308a201d2010c03500920dac183811105962ef4034821a803f016c139802902ca27bc12e4017800a0e3c00b805d000a00741f18060803b0db410a807a802f00141c780010caa3dc427c8017207a236200bc9ad0f1e3722000c01d0002005c02c8338802f000400f8017025a301200fc001002e08f400f819d074d007e0108c048003016400b801d0002021401281cd003e007401381d30fd6005c000852b23260e12012c0270002009400e80050caa0bf40488e310a5200b2013c0270002007c0e680170a5643aa013c01d135e000400b859d000200744d7802d05fa19540128507000a00ac2b78026805b007400b80b30cca381a013c027007e0a7c3ea86c71a6e2fe409d8c5e80570074815801d00020ccc4d780171d423cb2000c01f004a141c00e80050056067402080651a7602fc00080fb008a0e0402b80f1021a02642768413023a01bc27b837c803f0094283801d002e001437480bb08ce007c6d684e700e6086420880bd002a12b485d8211007a010c31e880e803f001400b801d004a007c0e6801d004a02ec3748333135e005c13b8467000a141c291804d0aca16ac2d3816308da123c02f8063002a081c4008ea10745007e374865505fa007c107804f0209009602c802d004a005c00e807703a602164dc80c280ef00740a5402d804a00ac00b800500ca34ec05f80fb19b60d541c084ef005a1dba012c059002e0074123800500ee02141b38024810b00740434077803a26bc37480770239000612980008107276c0004081852e000203dce2b000101e6531800080eb0a3c00040719c4a0002034c6ed0001019e41f800080cb223c000405f9c66000202dcabf0001015616e800080a30a64000404f866a0002024c32d0001011e0cc80008087063c000403d852a000201ac2e9000100ce16f800080570b84000402785da000200ec059003a00140428027044200740018005001a005c09681e118ce08944ee807a804f007400186e9004b00ec013401d80b2005c00e802503c200840c64025803a005c01983c50b3a00cc015801d00860f1402280251ee2000417084f11062223c05f82530069009600082e1078a) (ReplayFast.packedGroup 4 0x1ac5e0800a8023003c00080090192036c885400f8002002406480050046003c3a1800b000600047fa82c70071003e002800900460e3c024800101920364007852b00fe14ac26480090002001417c806d0e8603542ad858b038a37ac6f880191861003e00280490012036402581cd000200240028023071e032429a80d50e85002e0018001119e1854463400980b2002400987430006005c2fe80208013000c8b38f0d135e00140048291001d00260018f0d135e09cc0028049002a459c2fc800900221ebc64380830d2e0d5421c800b000500460018015006e0042004c001000a000c78689af001226b4024811101ed005600181e10bfa0892009c003000204242fe802e801b0b6446a400380b2000c000823f076208f2004c7af003a012401a801e800f00040028ed3060e01540498ae500a1000e001800100a5000e003800300020014004800d2039002600380030002006c00a40078006001c60280010026047a003cf71000e000c00089ad00120092003c00700763dc400089ad1b920f8c0544007800200c40018001000e0052012c003000214446024021800201f200bc001054d001e00280070006005c004c001229e3d8c15d8d1b0012372200bc0010f950056288914e8007000400280150042000c0068f74800700540108003004a)) (q (ReplayFast.packedGroup 2 0x14024800680170164007800b0012000c00087eb019200440068009000a000c2fc8001009200d403c837105f6024c64b807b00e2369c44440118012001404481c10092338c200400f80b2003a006c74300060004084860f001a2532007c00b00061fac00480011dc2032405c400b80b2003c00180110232) (ReplayFast.packedGroup 1 0x38003049e0004057400380b2001c00280090002000c15f802301920e72003c0590016002400080c9022a002c00080090192001c68d8742800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437894 : (runProg 6 (evenMask 217) (s2437894,get4 s2437894 0) p2437894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h60 h64 h106 h107 h122 h173
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2437894 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1773,Z2651⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3981,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1234 57),Z1952,Z2790⟩,⟨⟨Z613,Z4054,Z613,Z613⟩,Z1457,(R u60 Z2243 60),Z2901⟩,⟨⟨Z849,Z4139,Z849,Z849⟩,Z1573,(R u107 Z2425 107),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3922,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1077 6),(R Z1823 u164 164),Z2674⟩,⟨⟨Z448,Z3999,Z448,Z448⟩,(R Z1345 u155 155),(R u71 Z2004 71),Z2815⟩,⟨⟨(R u70 Z668 70),Z4072,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1493,(R (R Z2328 u105 105) u125 125),(R u57 Z2924 57)⟩,⟨⟨Z894,Z4158,Z894,Z894⟩,(R (R Z1610 u64 64) u160 160),Z2476,Z3294⟩⟩,⟨⟨⟨Z188,Z3945,Z188,Z188⟩,(R u7 Z1129 7),Z1846,(R Z2721 u181 181)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R u60 Z1379 60),Z2059,Z2843⟩,⟨⟨(R u71 Z721 71),(R Z4091 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,Z2357,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188)⟩,⟨Z937,Z1628,(R (R Z2565 u58 58) u178 178),Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3963,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1190,Z1895,Z2761⟩,⟨⟨Z562,Z4035,Z562,Z562⟩,Z1404,(R u107 Z2203 107),(R Z2882 u184 184)⟩,⟨⟨Z777,Z4111,Z777,Z777⟩,Z1547,Z2398,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z982,Z1693,(R Z2616 u179 179),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,Z1778,(R u60 Z2655 60)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3985,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1968 7),Z2794⟩,⟨⟨Z622,Z4058,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),(R u107 Z2258 107),Z2905⟩,⟨⟨Z863,Z4143,Z863,Z863⟩,Z1579,(R (R Z2456 u64 64) u176 176),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),Z1827,Z2680⟩,⟨⟨(R Z469 u106 106),Z4003,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1353,Z2034,Z2823⟩,⟨⟨(R u70 Z676 70),Z4077,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1502,Z2334,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z898,Z4164,Z898,Z898⟩,Z1616,Z2483,Z3304⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3949,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),Z1850,Z2742⟩,⟨⟨Z521,(R Z4021 u106 106),Z521,Z521⟩,Z1386,(R u57 Z2070 57),Z2847⟩,⟨⟨(R u71 Z729 71),Z4096,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1528,Z2365,(R u57 Z3106 57)⟩,⟨Z947,Z1634,(R u122 Z2581 122),Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3967,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1196,(R u6 Z1918 6),Z2768⟩,⟨⟨Z569,Z4040,Z569,Z569⟩,Z1412,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2888⟩,⟨⟨Z786,(R Z4116 u106 106),Z786,Z786⟩,Z1553,Z2411,(R u122 Z3195 122)⟩,⟨Z986,Z1716,Z2626,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u107 Z1786 107),Z2659⟩,⟨⟨(R u65 Z396 65),Z3989,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u122 Z1310 122),(R u71 Z1991 71),Z2803⟩,⟨⟨(R Z630 u69 69),Z4063,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,Z2304,Z2909⟩,⟨⟨Z875,Z4148,Z875,Z875⟩,Z1584,Z2462,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),Z1832,Z2689⟩,⟨⟨Z474,Z4007,Z474,Z474⟩,(R (R Z1370 u89 89) u123 123),Z2040,Z2834⟩,⟨⟨Z686,Z4082,Z686,Z686⟩,Z1510,Z2339,(R (R u122 (R Z2998 u106 106) 122) u124 124)⟩,⟨Z921,Z1620,Z2487,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3953,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),Z1880,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z549 u140 140),Z4026,(R Z549 u140 140),(R Z549 u140 140)⟩,(R u60 Z1390 60),Z2121,Z2854⟩,⟨⟨Z739,Z4101,Z739,Z739⟩,Z1532,(R Z2377 u106 106),(R u57 Z3116 57)⟩,⟨Z952,Z1638,(R u122 Z2585 122),Z3384⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3971,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1204,(R u70 Z1940 70),Z2781⟩,⟨⟨Z577,Z4044,Z577,Z577⟩,(R Z1423 u124 124),Z2223,Z2892⟩,⟨⟨(R u1 Z795 1),(R Z4121 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1564,(R u107 Z2415 107),Z3200⟩,⟨Z990,Z1731,(R Z2643 u113 113),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3914,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1051 u69 69),Z1800,(R u60 Z2664 60)⟩,⟨⟨Z421,(R Z3993 u106 106),Z421,Z421⟩,(R Z1316 u89 89),(R u71 Z1999 71),Z2807⟩,⟨⟨(R u6 Z651 6),Z4068,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,(R (R Z2323 u105 105) u125 125),(R u57 Z2920 57)⟩,⟨⟨Z882,Z4153,Z882,Z882⟩,Z1593,Z2471,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z162,Z3938,Z162,Z162⟩,Z1110,Z1838,(R Z2697 u124 124)⟩,⟨⟨(R u107 Z504 107),Z4013,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1374 u89 89) u123 123),Z2048,Z2838⟩,⟨⟨(R u7 Z706 7),Z4086,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,Z2345,(R u57 Z3010 57)⟩,⟨Z929,Z1624,(R u57 Z2505 57),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3957 u106 106),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1158,Z1886,Z2755⟩,⟨⟨Z554,Z4031,Z554,Z554⟩,(R u60 Z1394 60),(R (R Z2140 u58 58) u170 170),Z2858⟩,⟨⟨Z769,Z4106,Z769,Z769⟩,Z1538,Z2382,(R u57 Z3123 57)⟩,⟨Z978,(R u65 Z1670 65),Z2594,Z3390⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3977,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1213,(R u70 Z1947 70),Z2785⟩,⟨⟨Z607,Z4049,Z607,Z607⟩,Z1428,(R u60 Z2239 60),Z2897⟩,⟨⟨(R u65 Z824 65),Z4134,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,(R u107 Z2420 107),(R Z3208 u125 125)⟩,⟨Z998,(R Z1744 u106 106),Z2647,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,(R u107 Z1774 107),(R u60 Z2652 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3982,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1235 57),Z1958,Z2791⟩,⟨⟨Z616,Z4055,Z616,Z616⟩,Z1462,(R Z2245 u43 43),Z2902⟩,⟨⟨Z854,Z4140,Z854,Z854⟩,Z1575,(R u107 Z2427 107),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3923,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),(R Z1824 u164 164),Z2676⟩,⟨⟨Z450,Z4000,Z450,Z450⟩,(R Z1346 u155 155),Z2005,Z2817⟩,⟨⟨(R u70 Z670 70),Z4073,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,Z2329,(R u57 Z2925 57)⟩,⟨⟨Z895,Z4160,Z895,Z895⟩,(R (R Z1612 u64 64) u160 160),Z2477,Z3298⟩⟩,⟨⟨⟨Z189,Z3946,Z189,Z189⟩,(R u7 Z1130 7),Z1847,Z2729⟩,⟨⟨(R u107 Z513 107),Z4018,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u60 Z1382 60),Z2060,Z2844⟩,⟨⟨(R u71 Z723 71),Z4093,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1520,Z2358,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩,⟨Z939,Z1629,(R (R Z2567 u58 58) u178 178),Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3964,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1191,(R Z1900 u69 69),Z2762⟩,⟨⟨Z563,Z4036,Z563,Z563⟩,Z1406,(R u107 Z2205 107),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,Z1549,(R Z2404 u43 43),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z983,Z1701,(R Z2618 u179 179),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u107 Z1780 107),(R u60 Z2656 60)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3986,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1976 7),Z2800⟩,⟨⟨Z625,Z4059,Z625,Z625⟩,(R Z1478 u125 125),Z2267,Z2906⟩,⟨⟨Z868,Z4145,Z868,Z868⟩,Z1581,(R (R Z2458 u64 64) u176 176),Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),Z1828,Z2683⟩,⟨⟨(R Z471 u106 106),Z4004,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1354,Z2035,Z2824⟩,⟨⟨(R u70 Z677 70),Z4078,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1505,Z2335,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z907,Z4167,Z907,Z907⟩,Z1617,Z2484,Z3305⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3950,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1146 71),Z1851,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z527,Z4023,Z527,Z527⟩,Z1387,(R u57 Z2072 57),Z2849⟩,⟨⟨(R u71 Z730 71),Z4097,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1529,Z2369,(R u57 Z3110 57)⟩,⟨Z949,Z1635,(R u122 Z2582 122),Z3375⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3968,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1198,(R u6 Z1923 6),Z2770⟩,⟨⟨Z574,Z4041,Z574,Z574⟩,Z1413,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2889⟩,⟨⟨Z787,(R Z4117 u106 106),Z787,Z787⟩,Z1561,Z2412,(R u122 Z3196 122)⟩,⟨Z987,Z1720,Z2639,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3909,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u107 Z1789 107),Z2660⟩,⟨⟨(R u65 Z399 65),Z3990,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R u71 Z1993 71),Z2804⟩,⟨⟨(R Z632 u69 69),Z4064,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1482,Z2306,Z2910⟩,⟨⟨Z876,Z4149,Z876,Z876⟩,Z1585,Z2465,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),Z1833,Z2692⟩,⟨⟨Z477,Z4008,Z477,Z477⟩,(R (R Z1371 u89 89) u123 123),Z2042,Z2835⟩,⟨⟨(R u7 Z694 7),Z4083,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1511,Z2340,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z925,Z1621,(R u57 Z2490 57),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3954,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),Z1881,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z550 u140 140),Z4027,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u60 Z1391 60),Z2130,Z2855⟩,⟨⟨Z752,(R Z4102 u106 106),Z752,Z752⟩,Z1533,(R Z2378 u106 106),(R u57 Z3117 57)⟩,⟨(R Z972 u148 148),Z1639,Z2586,Z3385⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3972,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1207,(R u70 Z1941 70),Z2782⟩,⟨⟨Z578,Z4046,Z578,Z578⟩,(R Z1424 u124 124),(R u60 Z2235 60),Z2893⟩,⟨⟨(R u1 Z806 1),(R Z4122 u106 106),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1565,Z2416,(R u122 Z3201 122)⟩,⟨Z992,(R Z1741 u106 106),(R (R Z2644 u113 113) u123 123),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3916,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1053 u69 69),Z1804,(R u60 Z2665 60)⟩,⟨⟨Z434,(R Z3994 u106 106),Z434,Z434⟩,Z1322,(R u71 Z2000 71),Z2808⟩,⟨⟨(R u70 Z661 70),Z4069,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1490,(R Z2324 u105 105),(R u57 Z2921 57)⟩,⟨⟨Z884,Z4154,Z884,Z884⟩,Z1599,Z2473,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3942,Z163,Z163⟩,(R u7 Z1116 7),Z1839,(R Z2698 u124 124)⟩,⟨⟨Z506,Z4014,Z506,Z506⟩,Z1375,Z2049,Z2839⟩,⟨⟨(R u71 Z714 71),Z4088,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,Z2346,(R u57 Z3012 57)⟩,⟨Z931,Z1625,Z2541,Z3317⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3958 u106 106),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,Z1889,Z2758⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,(R u60 Z1395 60),(R (R Z2141 u58 58) u170 170),Z2859⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,Z1541,Z2385,(R u57 Z3124 57)⟩,⟨Z979,(R u65 Z1673 65),Z2601,Z3472⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3978,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),(R u70 Z1949 70),Z2786⟩,⟨⟨Z609,Z4050,Z609,Z609⟩,(R Z1450 u157 157),(R u60 Z2240 60),Z2898⟩,⟨⟨(R u65 Z830 65),Z4135,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1570,(R u107 Z2421 107),Z3211⟩,⟨Z999,(R Z1745 u106 106),Z2648,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z1775,Z2653⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3983,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R u7 Z1965 7),Z2792⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,Z1468,(R u107 Z2254 107),Z2903⟩,⟨⟨Z858,Z4141,Z858,Z858⟩,Z1576,Z2435,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3924,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),(R Z1825 u164 164),Z2677⟩,⟨⟨Z453,Z4001,Z453,Z453⟩,(R Z1347 u155 155),Z2011,Z2820⟩,⟨⟨(R u70 Z673 70),Z4075,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1499,Z2330,(R u57 Z2927 57)⟩,⟨⟨Z896,Z4161,Z896,Z896⟩,Z1614,Z2480,Z3299⟩⟩,⟨⟨⟨Z190,Z3947,Z190,Z190⟩,(R u71 Z1139 71),Z1848,Z2730⟩,⟨⟨(R u107 Z516 107),Z4019,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u60 Z1384 60),Z2061,Z2845⟩,⟨⟨(R u71 Z726 71),Z4094,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,Z2359,(R (R u60 (R Z3076 u58 58) 60) u188 188)⟩,⟨Z942,Z1632,(R u122 Z2578 122),Z3359⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3965,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1193,(R Z1901 u69 69),Z2764⟩,⟨⟨Z564,(R Z4037 u106 106),Z564,Z564⟩,Z1407,(R u107 Z2214 107),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z781,(R Z4114 u106 106),Z781,Z781⟩,Z1550,(R u107 Z2409 107),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z984,Z1707,(R Z2619 u179 179),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u107 Z1783 107),Z2657⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3987,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1978 7),Z2801⟩,⟨⟨(R Z627 u69 69),Z4061,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2275 u106 106) u124 124),Z2907⟩,⟨⟨Z872,Z4146,Z872,Z872⟩,Z1582,(R (R Z2460 u64 64) u176 176),Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),Z1830,Z2685⟩,⟨⟨(R Z472 u106 106),Z4005,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1356,Z2038,Z2829⟩,⟨⟨(R u70 Z679 70),(R Z4079 u106 106),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1508,Z2336,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z913,Z1618,Z2485,Z3306⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3951,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1148 71),Z1852,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z539,Z4024,Z539,Z539⟩,(R u60 Z1388 60),(R u57 Z2081 57),Z2850⟩,⟨⟨(R u71 Z732 71),Z4098,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1530,Z2371,(R u57 Z3111 57)⟩,⟨Z950,Z1636,Z2583,Z3376⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3969,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1200,(R u70 Z1935 70),Z2771⟩,⟨⟨Z575,Z4042,Z575,Z575⟩,Z1415,(R (R u107 Z2221 107) u123 123),Z2890⟩,⟨⟨Z789,(R Z4118 u106 106),Z789,Z789⟩,Z1562,(R u107 Z2413 107),(R u122 Z3197 122)⟩,⟨Z988,Z1722,(R (R Z2641 u113 113) u123 123),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,Z1795,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z405 65),Z3991,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u122 Z1313 122),(R u71 Z1994 71),Z2805⟩,⟨⟨Z633,Z4065,Z633,Z633⟩,Z1485,Z2311,Z2911⟩,⟨⟨Z878,Z4151,Z878,Z878⟩,Z1586,Z2469,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),Z1835,(R Z2694 u124 124)⟩,⟨⟨Z501,Z4011,Z501,Z501⟩,(R (R Z1372 u89 89) u123 123),Z2043,Z2836⟩,⟨⟨(R u7 Z695 7),Z4084,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2341,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z926,Z1622,(R u57 Z2493 57),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3955,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z1883,Z2753⟩,⟨⟨(R Z551 u140 140),Z4028,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1392,Z2132,Z2856⟩,⟨⟨Z758,Z4104,Z758,Z758⟩,Z1534,(R Z2380 u106 106),(R u57 Z3118 57)⟩,⟨(R Z975 u148 148),Z1640,(R u122 Z2587 122),Z3386⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3975,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1210,(R u70 Z1944 70),Z2783⟩,⟨⟨Z579,Z4047,Z579,Z579⟩,(R Z1425 u124 124),Z2236,Z2895⟩,⟨⟨(R u1 Z808 1),Z4132,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1566,Z2418,(R u122 Z3202 122)⟩,⟨Z995,Z1742,(R Z2645 u123 123),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3917 u106 106),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1054 u69 69),Z1810,Z2666⟩,⟨⟨Z437,Z3997,Z437,Z437⟩,Z1327,(R u71 Z2002 71),Z2811⟩,⟨⟨(R u70 Z664 70),Z4070,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,(R (R Z2325 u105 105) u125 125),(R u57 Z2922 57)⟩,⟨⟨Z886,Z4156,Z886,Z886⟩,(R Z1608 u160 160),Z2474,Z3292⟩⟩,⟨⟨⟨Z164,Z3943,Z164,Z164⟩,(R u7 Z1120 7),Z1841,(R Z2699 u124 124)⟩,⟨⟨(R u107 Z507 107),Z4015,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1376,Z2051,Z2840⟩,⟨⟨(R u71 Z717 71),Z4089,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1517,Z2348,(R u57 Z3014 57)⟩,⟨Z933,Z1626,(R (R Z2562 u58 58) u178 178),Z3318⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3961,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1181,Z1890,Z2759⟩,⟨⟨Z557,Z4033,Z557,Z557⟩,Z1402,(R (R Z2142 u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z772,Z4108,Z772,Z772⟩,Z1543,Z2390,Z3158⟩,⟨Z980,(R u65 Z1679 65),Z2607,Z3488⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3979,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),(R u70 Z1950 70),Z2787⟩,⟨⟨Z610,Z4051,Z610,Z610⟩,(R Z1451 u157 157),Z2241,Z2899⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4136,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1571,Z2422,(R (R Z3232 u64 64) u191 191)⟩,⟨Z1000,Z1746,(R u60 Z2649 60),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,(R u107 Z1777 107),Z2654⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3984,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1281,(R u7 Z1967 7),Z2793⟩,⟨⟨Z619,Z4057,Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2256 107),Z2904⟩,⟨⟨Z860,Z4142,Z860,Z860⟩,Z1578,Z2439,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),Z1826,Z2679⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,(R Z1348 u155 155),Z2028,Z2821⟩,⟨⟨(R u70 Z674 70),Z4076,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1500,Z2332,(R u57 Z2928 57)⟩,⟨⟨Z897,Z4163,Z897,Z897⟩,Z1615,Z2482,Z3300⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3948,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),Z1849,Z2736⟩,⟨⟨(R u107 Z519 107),Z4020,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u60 Z1385 60),Z2062,Z2846⟩,⟨⟨(R u71 Z727 71),Z4095,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,Z2363,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨Z945,Z1633,Z2579,Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3966,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,(R Z1902 u69 69),Z2767⟩,⟨⟨Z568,Z4039,Z568,Z568⟩,Z1409,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2887⟩,⟨⟨Z784,(R Z4115 u106 106),Z784,Z784⟩,Z1552,Z2410,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z985,Z1710,(R Z2620 u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z1784,(R u60 Z2658 60)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3988,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u122 Z1308 122),(R u71 Z1988 71),Z2802⟩,⟨⟨(R Z628 u69 69),Z4062,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2276,Z2908⟩,⟨⟨Z873,Z4147,Z873,Z873⟩,Z1583,(R (R Z2461 u64 64) u176 176),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3929,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),Z1831,Z2686⟩,⟨⟨(R Z473 u106 106),Z4006,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1365,Z2039,Z2833⟩,⟨⟨Z682,Z4081,Z682,Z682⟩,Z1509,Z2337,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z919,Z1619,Z2486,Z3310⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3952,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),Z1879,(R Z2750 u125 125)⟩,⟨⟨Z540,Z4025,Z540,Z540⟩,Z1389,(R u57 Z2083 57),Z2853⟩,⟨⟨Z735,Z4100,Z735,Z735⟩,Z1531,(R Z2376 u106 106),(R u57 Z3112 57)⟩,⟨Z951,Z1637,(R u122 Z2584 122),Z3382⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3970,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1202,(R u70 Z1938 70),Z2780⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,Z1418,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2891⟩,⟨⟨Z790,(R Z4119 u106 106),Z790,Z790⟩,Z1563,(R u107 Z2414 107),Z3198⟩,⟨Z989,Z1725,(R (R Z2642 u113 113) u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3912,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1048,Z1799,(R u60 Z2662 60)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3992,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u122 Z1315 122),(R u71 Z1997 71),Z2806⟩,⟨⟨(R u6 Z650 6),(R Z4066 u106 106),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2317,(R u57 Z2919 57)⟩,⟨⟨Z880,Z4152,Z880,Z880⟩,Z1587,Z2470,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,Z1105,Z1837,(R Z2695 u124 124)⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,(R Z1373 u123 123),Z2045,Z2837⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,Z2343,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z928,Z1623,(R u57 Z2499 57),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3956,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),Z1884,Z2754⟩,⟨⟨(R Z552 u140 140),Z4030,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u60 Z1393 60),(R (R Z2138 u58 58) u170 170),Z2857⟩,⟨⟨Z760,Z4105,Z760,Z760⟩,Z1535,(R Z2381 u106 106),(R u57 Z3122 57)⟩,⟨(R Z977 u148 148),(R u1 Z1644 1),(R Z2590 u113 113),Z3388⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3976,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1212,(R u70 Z1946 70),Z2784⟩,⟨⟨Z580,Z4048,Z580,Z580⟩,(R Z1427 u124 124),(R u60 Z2237 60),Z2896⟩,⟨⟨(R u65 Z821 65),Z4133,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1567,(R u107 Z2419 107),(R u122 Z3203 122)⟩,⟨Z996,(R Z1743 u106 106),(R (R Z2646 u113 113) u123 123),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3918 u106 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),(R Z1820 u164 164),(R u60 Z2667 60)⟩,⟨⟨Z440,Z3998,Z440,Z440⟩,(R Z1344 u155 155),(R u71 Z2003 71),Z2814⟩,⟨⟨(R u70 Z667 70),Z4071,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,(R (R Z2327 u105 105) u125 125),(R u57 Z2923 57)⟩,⟨⟨Z892,Z4157,Z892,Z892⟩,(R (R Z1609 u64 64) u160 160),Z2475,Z3293⟩⟩,⟨⟨⟨Z187,Z3944,Z187,Z187⟩,(R u7 Z1127 7),Z1842,Z2700⟩,⟨⟨(R u107 Z510 107),Z4016,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1377,Z2054,Z2841⟩,⟨⟨(R u71 Z720 71),Z4090,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,Z2351,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨Z935,Z1627,(R (R Z2563 u58 58) u178 178),Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3962,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1186,Z1892,Z2760⟩,⟨⟨Z559,Z4034,Z559,Z559⟩,Z1403,(R (R Z2143 u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z775,Z4109,Z775,Z775⟩,Z1544,Z2396,Z3178⟩,⟨Z981,(R (R Z1687 u105 105) u113 113),(R Z2615 u179 179),Z3498⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3980,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2788⟩,⟨⟨Z612,(R Z4052 u106 106),Z612,Z612⟩,Z1456,(R u60 Z2242 60),Z2900⟩,⟨⟨Z845,Z4138,Z845,Z845⟩,Z1572,Z2424,(R (R Z3233 u64 64) u191 191)⟩,⟨Z1001,(R Z1768 u43 43),Z2650,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437894 ok2437894)
