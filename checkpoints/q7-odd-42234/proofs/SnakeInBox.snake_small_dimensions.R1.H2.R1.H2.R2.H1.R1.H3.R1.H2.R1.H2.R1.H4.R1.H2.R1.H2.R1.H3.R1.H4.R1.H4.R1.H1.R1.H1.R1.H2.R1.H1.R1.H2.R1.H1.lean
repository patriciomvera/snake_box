import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057823949) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 3227973) (lf 15235080355) (lf 15235080355)) (node (lf 35738221977645) (lf 131953610063926) (lf 35738221977645) (lf 35738221977645)) (lf 1540282755513507910)) (node (node (lf 1433745) (lf 8892402629997261095088) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 3539313) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691389089) (lf 136354743648356) (lf 106115691389089) (lf 106115691389089)) (lf 139103322218701)) (node (node (lf 7896026205551422750854) (lf 70927023841401) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226791) (lf 16912523388) (lf 12819226791) (lf 12819226791)) (lf 7896134315035445444742) (lf 15772442787)) (node (node (lf 10805813397) (lf 3375385) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558569) (lf 15704342545) (lf 35737953558569) (lf 35737953558569)) (lf 15906611405) (lf 132506789404841))) (node (node (node (lf 172037) (lf 62129856897071) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 3490127) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1135012671898730652) (lf 109964048269376) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 66526426882073)) (node (node (lf 1450129) (lf 827445) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 3391869) (lf 129204227498147) (lf 129204227498147)) (node (lf 4765294659) (lf 16644030584) (lf 4765294659) (lf 4765294659)) (lf 69825364451407)) (node (node (lf 101715094462613) (lf 70926621089857) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645356941328) (lf 12885426183) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128106595147913) (lf 1044961022799544484)) (node (node (lf 86441664369572614550798358) (lf 3178789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288719529) (lf 117657945423896) (lf 106115288719529) (lf 106115288719529)) (lf 13893198023) (lf 9150634525732254580904))) (node (node (node (lf 1122313) (lf 131407411994831) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 3342685) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216672815) (lf 128656283091016) (lf 69823216672815) (lf 69823216672815)) (lf 138003676373211)) (node (node (lf 29139004497941) (lf 16980598971) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 1187973) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 1004422578034032798)) (node (node (lf 50029859676187) (lf 3187075) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824099) (lf 16107044871) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 1071984270166999238)) (node (node (lf 53330676293663) (lf 3260715) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638710399003) (lf 119858042454056) (lf 34638710399003) (lf 34638710399003)) (lf 101553901350691461298487312) (lf 131407411962027))) (node (node (node (lf 1679505) (lf 111225898279995991999184944) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 3506535) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356260897) (lf 126458467762266) (lf 35738356260897) (lf 35738356260897)) (lf 53332555816989)) (node (node (lf 84022336846697872777953286) (lf 141304224522429) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1433647) (lf 14362386518) (lf 1433647) (lf 1433647)) (lf 47834057990211) (lf 141302345474209)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107957911) (lf 12482723857) (lf 101717107957911) (lf 101717107957911)) (lf 7315497035) (lf 66528037642341)) (node (node (lf 7084274890716363292816) (lf 3391803) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 15301640244) (lf 105015911211163) (lf 105015911211163)) (lf 14698602707) (lf 68727060930661)))) (node (node (node (node (lf 1204357) (lf 139104127590605) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3260743) (lf 1351717) (lf 1351717)) (node (lf 68723839311901) (lf 105565599039546) (lf 68723839311901) (lf 68723839311901)) (lf 1540282755446259734)) (node (node (lf 1695879) (lf 2056419) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 3342709) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197728441) (lf 131956831289446) (lf 141300197728441) (lf 141300197728441)) (lf 9298167940976811278492)) (node (node (lf 18143619768329) (lf 70927023808625) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 1105937) (lf 1450033) (lf 1450033)) (lf 8486466157489704943750) (lf 6778560549)) (node (node (lf 14832345237) (lf 3490073) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136297) (lf 16643981329) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 136905372803301))) (node (node (node (lf 1220741) (lf 61030076833871) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3408215) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 125357211287616) (lf 35738356244535) (lf 35738356244535)) (lf 66526426767385)) (node (node (lf 1234000593027235859) (lf 8121032793) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129205167055019) (lf 3383707) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 105784551419033653416149022)) (node (node (lf 101715631349909) (lf 141304224751841) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 14362001415) (lf 106114751766697) (lf 106114751766697)) (lf 936859236700815496) (lf 61029808136231)) (node (node (lf 14966595743) (lf 3211559) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297257) (lf 126454038577176) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 61030211084363))) (node (node (node (lf 6198790635083801870468) (lf 8855513644349823500462) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 3408225) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405471) (lf 13422805064) (lf 106115691405471) (lf 106115691405471)) (lf 138003542139035)) (node (node (lf 10537345173) (lf 1135045110511911098) (lf 10537345173) (lf 10537345173)) (node (lf 7315365933) (lf 11275378728) (lf 7315365933) (lf 7315365933)) (lf 13758963909) (lf 53332555800657)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557072917) (lf 16912449543) (lf 3557072917) (lf 3557072917)) (lf 129206509461699) (lf 1071983720075411622)) (node (node (lf 53330676293657) (lf 3309873) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371881811994) (lf 128654135607336) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132505178579145) (lf 9224444023324234498218))) (node (node (node (lf 1417373) (lf 111225898279994892218925104) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3441003) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 70922862567457) (lf 138553095848026) (lf 70922862567457) (lf 70922862567457)) (lf 15101305051)) (node (node (lf 118207768879251) (lf 1153060609606779068) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 15033475168) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 1153045214564941984)) (node (node (lf 981886983952621714) (lf 3326221) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 100617327796375) (lf 13422362641) (lf 100617327796375) (lf 100617327796375)) (lf 6241755205) (lf 66527500738601)) (node (node (lf 8265006124671490523280) (lf 3178813) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9224227824150620029098) (lf 16643981364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14698569875) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1335431) (lf 8855504637150434525356) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3424585) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187741) (lf 123157785346106) (lf 106115557187741) (lf 106115557187741)) (lf 118211594469526)) (node (node (lf 927837191354318982) (lf 1859763) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 3424633) (lf 58827831894059) (lf 58827831894059)) (node (lf 141300197630113) (lf 131957099724906) (lf 141300197630113) (lf 141300197630113)) (lf 53332690001999)) (node (node (lf 48932092846103) (lf 70927023743041) (lf 48932092846103) (lf 48932092846103)) (node (lf 62126769446959) (lf 11274616839) (lf 62126769446959) (lf 62126769446959)) (lf 99135164195684672269221896) (lf 130307497681093)) (node (node (lf 2214846491) (lf 3277083) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023605) (lf 1032209) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 136904835899561))) (node (node (node (lf 73735) (lf 69826438291535) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 3539287) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211759) (lf 136352327729216) (lf 35738356211759) (lf 35738356211759)) (lf 52232909840411)) (node (node (lf 10403111059) (lf 141303956185273) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 3506559) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161600707) (lf 123710025162959)) (node (node (lf 720660063086346376) (lf 141304224555201) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7084346957107568115856) (lf 15033171975) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476249731208) (lf 13208364209916567142438)) (node (node (lf 12819095703) (lf 3375401) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184537) (lf 138548666662936) (lf 136902151184537) (lf 136902151184537)) (lf 53331750412361) (lf 1630363545496281162))) (node (node (node (lf 368657) (lf 1974385) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3514795) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015911309471) (lf 126458199326806) (lf 105015911309471) (lf 105015911309471)) (lf 8191345281055680184474)) (node (node (lf 30238247673875) (lf 14020102025498287898684) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 12214902838) (lf 15906218155) (lf 15906218155)) (lf 8412634141899923931268) (lf 106390194929471084095537184)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772698647) (lf 10200743953) (lf 31339772698647) (lf 31339772698647)) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 88521357631641) (lf 3473717) (lf 88521357631641) (lf 88521357631641)) (node (lf 105016045559979) (lf 11275321384) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 9224444022773874507946))) (node (node (node (lf 253969) (lf 132507192074449) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 3285391) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96718788228421268288241712) (lf 128657893703776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 14832853197)) (node (node (lf 100615985488019) (lf 69826438225983) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 15436128358) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 15504023779)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (node (lf 828762948696850582) (lf 14630469649) (lf 828762948696850582) (lf 828762948696850582)) (lf 13758980293) (lf 62129453998121)) (node (node (lf 2886000675) (lf 3408193) (lf 2886000675) (lf 2886000675)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14832672917) (lf 132507057873101)))) (node (node (node (node (lf 1597603) (lf 62129856929895) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3162443) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472877) (lf 131953878499386) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769431)) (node (node (lf 401425) (lf 991333) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 3539321) (lf 96218878664867) (lf 96218878664867)) (node (lf 9445602264933595480224) (lf 136355548954736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69825498701855)) (node (node (lf 84628054252200188107210760) (lf 70926889525345) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62126769446953) (lf 12214255623) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485861384) (lf 128108474179749)) (node (node (lf 2080595991) (lf 3178785) (lf 2080595991) (lf 2080595991)) (node (lf 35737953443865) (lf 100065759117336) (lf 35737953443865) (lf 35737953443865)) (lf 14027448523) (lf 132506789159081))) (node (node (node (lf 1122439) (lf 132507192090831) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 3490139) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823350956063) (lf 119860189937736) (lf 69823350956063) (lf 69823350956063)) (lf 1558296054712582170)) (node (node (lf 14161240211) (lf 16712007864) (lf 14161240211) (lf 14161240211)) (node (lf 3288703019) (lf 1089543) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 1008928926708973774)) (node (node (lf 828750302635262088) (lf 141303419248833) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8855301943827363070096) (lf 15435874311) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 58829979607107) (lf 131407277777095)) (node (node (lf 1318945) (lf 3506473) (lf 1318945) (lf 1318945)) (node (lf 1116998273120780440) (lf 102265856147496) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 62128917192781) (lf 131407546245323))) (node (node (node (lf 630789) (lf 62129722695729) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 3359079) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 864796144030826654) (lf 138552827412566) (lf 864796144030826654) (lf 864796144030826654)) (lf 9224371956382669815962)) (node (node (lf 47832447000599) (lf 139105067180253) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 12885991488) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396146674501730326) (lf 426001) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1679437) (lf 62129454243881)) (node (node (lf 106113677893785) (lf 3473719) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399583387) (lf 13422362676) (lf 103916399583387) (lf 103916399583387)) (lf 1761491) (lf 62129722712141))) (node (node (node (lf 647199) (lf 141303419347153) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 3441009) (lf 128104447402121) (lf 128104447402121)) (node (lf 96718788228420168508112928) (lf 15033417824) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 139103053766813)) (node (node (lf 6715326495144419672198) (lf 14093889002892771967038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 16107217008) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 15772475619)) (node (node (lf 10805813403) (lf 3162391) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558581) (lf 15301640209) (lf 35737953558581) (lf 35737953558581)) (lf 14832771277) (lf 128108608659657)) (node (node (lf 12013838499) (lf 3522881) (lf 12013838499) (lf 12013838499)) (node (lf 35738222026781) (lf 123157516910646) (lf 35738222026781) (lf 35738222026781)) (lf 120960373522580) (lf 130307900350637))))) (node (node (node (node (node (lf 286725) (lf 132507057823917) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 3342661) (lf 12013887651) (lf 12013887651)) (node (lf 35738221977629) (lf 136351656640566) (lf 35738221977629) (lf 35738221977629)) (lf 1540282755513507862)) (node (node (lf 1695889) (lf 9445818464107209818288) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 3195253) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744825) (lf 138553766936676) (lf 141300197744825) (lf 141300197744825)) (lf 139103322218653)) (node (node (lf 1253401) (lf 70927023841393) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 1032197) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 8634112179769926238370)) (node (node (lf 12684894365) (lf 3408153) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558553) (lf 15704662122) (lf 35737953558553) (lf 35737953558553)) (lf 8707854109071898132676) (lf 136904835915977))) (node (node (node (lf 303109) (lf 69826572574799) (lf 303109) (lf 303109)) (node (lf 1026913085091496068) (lf 3178833) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1135011022429847708) (lf 117660629778496) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 66526963769417)) (node (node (lf 1712273) (lf 1675407239156629556) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 3416479) (lf 129205167038635) (lf 129205167038635)) (node (lf 5033730115) (lf 16912466044) (lf 5033730115) (lf 5033730115)) (lf 69825364451359)) (node (node (lf 101715631349911) (lf 70926620958785) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 12886007872) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035269) (lf 1062975421309026468)) (node (node (lf 10805829787) (lf 3227941) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719513) (lf 119856968712216) (lf 106115288719513) (lf 106115288719513)) (lf 14966972619) (lf 9150666052579047833768))) (node (node (node (lf 40134926082057) (lf 131407411994799) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3318163) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216672799) (lf 131954818023496) (lf 69823216672799) (lf 69823216672799)) (lf 122610379350171)) (node (node (lf 86321931657363) (lf 16846250203) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 10200743941) (lf 7315267629) (lf 7315267629)) (lf 13758931139) (lf 1843297)) (node (node (lf 50031738724379) (lf 3195139) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824083) (lf 16107233392) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 1071984270166999206)) (node (node (lf 35736342732825) (lf 3326251) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064422427) (lf 123156577386536) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573321) (lf 131407411765419))) (node (node (node (lf 1286277) (lf 111225344864161882050265136) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 3539303) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356162593) (lf 128657491050586) (lf 35738356162593) (lf 35738356162593)) (lf 68725987057741)) (node (node (lf 84023517546408279781031942) (lf 139104127525053) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719403) (lf 14630469637) (lf 3288719403) (lf 3288719403)) (lf 56630151012419) (lf 141302345375905)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091751) (lf 12483436602) (lf 105015777091751) (lf 105015777091751)) (lf 5436448837) (lf 62129454227529)) (node (node (lf 8264866511433774596240) (lf 3440955) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 102816351084699) (lf 15435874356) (lf 102816351084699) (lf 102816351084699)) (lf 14430134467) (lf 62129722662989)))) (node (node (node (node (lf 1335429) (lf 139104127590573) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3342663) (lf 29139809902627) (lf 29139809902627)) (node (lf 95509714830349899919622172) (lf 109963645616186) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122609976533143)) (node (node (lf 1433759) (lf 2056403) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 3252619) (lf 1400875) (lf 1400875)) (node (lf 141300197728433) (lf 136354877866086) (lf 141300197728433) (lf 141300197728433)) (lf 1826911)) (node (node (lf 31338296188951) (lf 70927023808609) (lf 31338296188951) (lf 31338296188951)) (node (lf 62125695688749) (lf 1187975) (lf 62125695688749) (lf 62125695688749)) (lf 1646665) (lf 13134568226422339960868)) (node (node (lf 14832607389) (lf 3522841) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136281) (lf 16644186232) (lf 66524279136281) (lf 66524279136281)) (lf 6376005711) (lf 132506789388489))) (node (node (node (lf 1351813) (lf 61030076833839) (lf 1351813) (lf 1351813)) (node (lf 25841275035683) (lf 3424599) (lf 25841275035683) (lf 25841275035683)) (node (lf 35738356244527) (lf 126456722931776) (lf 35738356244527) (lf 35738356244527)) (lf 1794139)) (node (node (lf 10134659219) (lf 8121032761) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 3408255) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 123710025195735)) (node (node (lf 101715094446217) (lf 141304224751809) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 14362402902) (lf 132503030833321) (lf 132503030833321)) (lf 8560226109437932765320) (lf 1612349146718330950)) (node (node (lf 10671579287) (lf 3227943) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297241) (lf 128653061865496) (lf 136901614297241) (lf 136901614297241)) (lf 16040845519) (lf 61030211084331))) (node (node (node (lf 7379382255801213173892) (lf 1080995317913600174) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 3440993) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115691372719) (lf 119861129461846) (lf 106115691372719) (lf 106115691372719)) (lf 138003676356811)) (node (node (lf 702645114753925252) (lf 2072701) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686315) (lf 425989) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 53332555800609)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 16912539772) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 1908841)) (node (node (lf 87045020344130017658339344) (lf 3375413) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414163272302936090) (lf 131952670539816) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353741) (lf 8781713157805590528170))) (node (node (node (lf 1679517) (lf 141303419363565) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 3457387) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35737953509409) (lf 14630764634) (lf 35737953509409) (lf 35737953509409)) (lf 123709890977997)) (node (node (lf 100615985504407) (lf 1139548160517701820) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 15301640197) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 9445746397716005126304)) (node (node (lf 1286173) (lf 3162383) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 13422960712) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 57731139051561)) (node (node (lf 1335331) (lf 3277117) (lf 1335331) (lf 1335331)) (node (lf 9224227824150620029082) (lf 16912449588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14832787653) (lf 110016824881924623227781164)))) (node (node (node (node (lf 1597575) (lf 9298240007368015970476) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3457353) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472891) (lf 125356808634426) (lf 139101174472891) (lf 139101174472891)) (lf 122060220711062)) (node (node (lf 1187857) (lf 1728691) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 3449251) (lf 58827831861283) (lf 58827831861283)) (node (lf 7121298999747529801888) (lf 136355146301546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69825498701911)) (node (node (lf 84626873552489231146975240) (lf 70927023611969) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737416605737) (lf 11275395112) (lf 35737416605737) (lf 35737416605737)) (lf 99135754491495030974873608) (lf 125909316706469)) (node (node (lf 2214846487) (lf 3522845) (lf 2214846487) (lf 2214846487)) (node (lf 31339638497305) (lf 1187966) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 128108474212521))) (node (node (node (lf 188423) (lf 69826438291503) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3359067) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356211743) (lf 138551351017536) (lf 35738356211743) (lf 35738356211743)) (lf 1558297154291458122)) (node (node (lf 12013723795) (lf 17181909224) (lf 12013723795) (lf 12013723795)) (node (lf 1053944578930204834) (lf 3539327) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235342531) (lf 123710025162911)) (node (node (lf 828750302635278484) (lf 141303956250849) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8855234388183685070992) (lf 15033491552) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 14966579351) (lf 3408169) (lf 14966579351) (lf 14966579351)) (node (lf 136901614182553) (lf 10201579544) (lf 136901614182553) (lf 136901614182553)) (lf 62128917192783) (lf 1630363545496281130))) (node (node (node (lf 630801) (lf 62129856946257) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 3539297) (lf 127005875298467) (lf 127005875298467)) (node (lf 864796144299327662) (lf 128657222615126) (lf 864796144299327662) (lf 864796144299327662)) (lf 9224371956933029675162)) (node (node (lf 47830433718291) (lf 141304224768237) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 12482723845) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 106390194929471084095471648)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 10201735192) (lf 34638307581975) (lf 34638307581975)) (lf 1053962173398221003) (lf 57731273498665)) (node (node (lf 106113677910169) (lf 3359031) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 12214255668) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 1941613))) (node (node (node (lf 385041) (lf 141303419363537) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 3309935) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241696) (lf 131956428636256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16980353243)) (node (node (lf 118208171532435) (lf 1720445434923434078) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 15704342533) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 15772459235)) (node (node (lf 6241394717) (lf 3293455) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 14630920282) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 66527500509225)) (node (node (lf 1306066984232058915) (lf 3440961) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (lf 14765670596) (lf 132507057873069)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574827) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3195211) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472861) (lf 136351925076026) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348761)) (node (node (lf 663569) (lf 991285) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 3187075) (lf 102816082665643) (lf 102816082665643)) (node (lf 9445602264933327044768) (lf 138554572243056) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 52232909938767)) (node (node (lf 84628054252200188107194376) (lf 70926889525313) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 91880723694654925561987088) (lf 12214919222) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3211553) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023593) (lf 102264782405656) (lf 66524816023593) (lf 66524816023593)) (lf 14027448519) (lf 136904835670185))) (node (node (node (lf 1237127) (lf 132507192090799) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 3539291) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705591) (lf 123158724870216) (lf 69823216705591) (lf 69823216705591)) (lf 1558297154224209946)) (node (node (lf 7748434236364146507923) (lf 140754200363192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3020251173) (lf 139269) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 1008928926708973726)) (node (node (lf 1269787) (lf 1157563658807279808) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 15436144742) (lf 12550856883) (lf 12550856883)) (lf 12175256455500821782594) (lf 131407277777063)) (node (node (lf 53328528793629) (lf 3522857) (lf 53328528793629) (lf 53328528793629)) (node (lf 1116994424628641944) (lf 105564391079976) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 62128917192777) (lf 131407546245291))) (node (node (node (lf 9887797121271134814212) (lf 62129722499121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 3408231) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 860289795624386718) (lf 14362329174) (lf 860289795624386718) (lf 860289795624386718)) (lf 1810525)) (node (node (lf 47830836371475) (lf 139105067049149) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218149) (lf 13422362629) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835849238) (lf 1187892) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448843) (lf 66527500755017)) (node (node (lf 123705863938201) (lf 3506487) (lf 123705863938201) (lf 123705863938201)) (node (lf 138001394393259) (lf 14362001460) (lf 138001394393259) (lf 138001394393259)) (lf 1794259) (lf 62129722712109))) (node (node (node (lf 647215) (lf 141303419314353) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 3457393) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691421881) (lf 126459138850916) (lf 106115691421881) (lf 106115691421881)) (lf 15101305037)) (node (node (lf 7895918115861830975622) (lf 14093889002892771967038) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 16643981317) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 10537361557) (lf 3211543) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813353) (lf 15302008932) (lf 31339772813353) (lf 31339772813353)) (lf 15906513101) (lf 128108608659625)) (node (node (lf 15235063971) (lf 3547567) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311931) (lf 125356540198966) (lf 68723839311931) (lf 68723839311931)) (lf 14765555860) (lf 139104127639757))))) (node (node (node (node (node (lf 548869) (lf 139104396091597) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 3162439) (lf 15235113123) (lf 15235113123)) (node (lf 68723839311925) (lf 138550679928886) (lf 68723839311925) (lf 68723839311925)) (lf 1540279456911376406)) (node (node (lf 1302663) (lf 9445818464106941382832) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 3277173) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744801) (lf 15301853284) (lf 141300197744801) (lf 141300197744801)) (lf 16980353229)) (node (node (lf 18143619768341) (lf 70927023841377) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 1089662) (lf 16040583343) (lf 16040583343)) (lf 8486466154191170060422) (lf 1876069)) (node (node (lf 14832378013) (lf 3424537) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023607) (lf 16107044881) (lf 66524816023607) (lf 66524816023607)) (lf 1695823) (lf 136904835915945))) (node (node (node (lf 565253) (lf 69826572574767) (lf 565253) (lf 565253)) (node (lf 1026915284114751620) (lf 3211601) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1135012671898615964) (lf 119859653066816) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 53332287234073)) (node (node (lf 1204243) (lf 2039929) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 3441021) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 69825364418639)) (node (node (lf 101715094462601) (lf 70926084087873) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783081) (lf 13422362631) (lf 106114751783081) (lf 106114751783081)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 3309861) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184567) (lf 123155503644696) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 9150666052578913616040))) (node (node (node (lf 79790579942186610048679940) (lf 1080995317913796814) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 3342687) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691405495) (lf 136352864600136) (lf 106115691405495) (lf 106115691405495)) (lf 121510733439179)) (node (node (lf 10268876947) (lf 16846250171) (lf 10268876947) (lf 10268876947)) (node (lf 4094009381) (lf 10201636888) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 53332690051161)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (node (lf 837769598262853778) (lf 16643981319) (lf 837769598262853778) (lf 837769598262853778)) (lf 129206375243971) (lf 1044962122311188646)) (node (node (lf 53328528777241) (lf 3178801) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576050203) (lf 125355600674856) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353743) (lf 129207851638955))) (node (node (node (lf 1417349) (lf 111225898279995991998988336) (lf 1417349) (lf 1417349)) (node (lf 57727649128485) (lf 3359083) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738222010401) (lf 131956025983066) (lf 35738222010401) (lf 35738222010401)) (lf 68725987057693)) (node (node (lf 87421443301523) (lf 1153060609606910172) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719399) (lf 14630821978) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 1153045214564942032)) (node (node (lf 981886983952629915) (lf 3260685) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107859607) (lf 12885426193) (lf 101717107859607) (lf 101717107859607)) (lf 6241787981) (lf 62129454227497)) (node (node (lf 8265006124671624773776) (lf 3506491) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 138001260044443) (lf 15704342580) (lf 138001260044443) (lf 138001260044443)) (lf 14430134419) (lf 62129722662957)))) (node (node (node (node (lf 1597573) (lf 9298240007368016167116) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3375433) (lf 55528088969251) (lf 55528088969251)) (node (lf 95509714816837451367415836) (lf 117660227125306) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 122060220809414)) (node (node (lf 1695903) (lf 2056371) (lf 1695903) (lf 1695903)) (node (lf 32438747504683) (lf 3375481) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197728417) (lf 138553901154406) (lf 141300197728417) (lf 141300197728417)) (lf 53332690034775)) (node (node (lf 48930482233367) (lf 70927023808577) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416622121) (lf 10200743943) (lf 35737416622121) (lf 35737416622121)) (lf 57729796874311) (lf 128108474425541)) (node (node (lf 8117414157133615939732) (lf 3162395) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953542185) (lf 16912449553) (lf 35737953542185) (lf 35737953542185)) (lf 7449747535) (lf 132506789388457))) (node (node (node (lf 1613957) (lf 69826438324303) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 3473751) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738356244511) (lf 128655746220096) (lf 35738356244511) (lf 35738356244511)) (lf 52233044189259)) (node (node (lf 10403094675) (lf 8120901689) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 3441023) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235326147) (lf 123710025195727)) (node (node (lf 101715631349897) (lf 141304224686305) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607917) (lf 14630469639) (lf 132504104607917) (lf 132504104607917)) (lf 1044945627757707400) (lf 1612349146718330918)) (node (node (lf 12819095707) (lf 3260711) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 131951596797976) (lf 106115288604825) (lf 106115288604825)) (lf 8781650092566125297862) (lf 59930564976683))) (node (node (node (lf 7379454313395251101828) (lf 1080995317645164718) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 3473761) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691372703) (lf 123159664394326) (lf 106115691372703) (lf 106115691372703)) (lf 122610245001371)) (node (node (lf 1237015) (lf 8389369917) (lf 1237015) (lf 1237015)) (node (lf 11611234469) (lf 1089588) (lf 11611234469) (lf 11611234469)) (lf 15369576645) (lf 53332287299617)) (node (node (lf 87421711769747) (lf 3326211) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 1032199) (lf 1499191) (lf 1499191)) (lf 129207314768067) (lf 62129454243941)) (node (node (lf 87046200935750735069642768) (lf 3391797) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1414164371814563866) (lf 136350717116456) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132506252353737) (lf 9224444023324234301610))) (node (node (node (lf 1679533) (lf 132507192107217) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 3309933) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 70922862469153) (lf 125359358771296) (lf 70922862469153) (lf 70922862469153)) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 1153060608667254972) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 15301910628) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 1153045214564843680)) (node (node (lf 2214830107) (lf 3211535) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552530086) (lf 14362001425) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315628109) (lf 66528037642313)) (node (node (lf 2617548835) (lf 3350935) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150619963546) (lf 1032244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14832787605) (lf 132507057873125)))) (node (node (node (node (lf 1335443) (lf 9298240007367613317292) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3490121) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 126456320278586) (lf 139100906021037) (lf 139100906021037)) (lf 999917328870719638)) (node (node (lf 139273) (lf 137454121795762) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 3473785) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9445602264933595545776) (lf 138554169589866) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 53332690001951)) (node (node (lf 84628054252200188107210772) (lf 70926889590897) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62125695672361) (lf 425991) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527523827993837576) (lf 130307766132933)) (node (node (lf 4228128799) (lf 3408159) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119913) (lf 92369177608216) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 136905372803273))) (node (node (node (lf 319495) (lf 110620845065368920025317422) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3391835) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956087) (lf 12885934144) (lf 69823350956087) (lf 69823350956087)) (lf 1558297154291458074)) (node (node (lf 14161207443) (lf 140754200363192) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064422562) (lf 57349) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235375299) (lf 122610245099727)) (node (node (lf 828746454143238280) (lf 141303956250817) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8855301943827497320592) (lf 15301640199) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979623499) (lf 128108608643271)) (node (node (lf 14966841503) (lf 3424553) (lf 14966841503) (lf 14966841503)) (node (lf 864792845495894168) (lf 11274715176) (lf 864792845495894168) (lf 864792845495894168)) (lf 53331750395977) (lf 1630363545428901930))) (node (node (node (lf 237573) (lf 62129856913457) (lf 237573) (lf 237573)) (node (lf 127005875364007) (lf 3375461) (lf 127005875364007) (lf 127005875364007)) (node (lf 864796144299327646) (lf 131955757547606) (lf 864796144299327646) (lf 864796144299327646)) (lf 9224371956933029609626)) (node (node (lf 30238650343447) (lf 141304224768221) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 12483338298) (lf 12685025453) (lf 12685025453)) (lf 43435608825923) (lf 106390194929471083827036192)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103861798) (lf 11274616849) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1053962173263995074) (lf 66528037642343)) (node (node (lf 123705863954585) (lf 3408183) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648939) (lf 12482723892) (lf 103916399648939) (lf 103916399648939)) (lf 8855446076609906933904) (lf 62129722712165))) (node (node (node (lf 647185) (lf 141303419363505) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 3375473) (lf 101716168335525) (lf 101716168335525)) (node (lf 96718788228421268288176160) (lf 136354475212896) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 14832853149)) (node (node (lf 118209782145171) (lf 1720445434923434046) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702695) (lf 15704563818) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 15369789635)) (node (node (lf 6241361941) (lf 3326223) (lf 6241361941) (lf 6241361941)) (node (lf 855784546461073558) (lf 15033171985) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480331) (lf 132506789404901)) (node (node (lf 11208532131) (lf 3473729) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026805) (lf 117659958689846) (lf 35738222026805) (lf 35738222026805)) (lf 14765670548) (lf 139104127639781)))) (node (node (node (node (lf 1089541) (lf 69826572574823) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3342667) (lf 125905692565667) (lf 125905692565667)) (node (lf 864795044787617948) (lf 138550948364346) (lf 864795044787617948) (lf 864795044787617948)) (lf 66526426882121)) (node (node (lf 1187977) (lf 1024101) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 3219847) (lf 129204361732267) (lf 129204361732267)) (node (lf 9445602263833815416992) (lf 16107159664) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 69825364451415)) (node (node (lf 88520954929301) (lf 70926889394241) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 12482723847) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147973) (lf 1062977070778040516)) (node (node (lf 4228112407) (lf 3277089) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023577) (lf 105563317338136) (lf 66524816023577) (lf 66524816023577)) (lf 14966989007) (lf 9150666052579048063176))) (node (node (node (lf 1368199) (lf 132507192058063) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 3178845) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 125357748158536) (lf 69823216705583) (lf 69823216705583)) (lf 122610379350227)) (node (node (lf 1220629) (lf 16980599019) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 1187845) (lf 7315234859) (lf 7315234859)) (lf 11953940561512599404548) (lf 1008928926708908190)) (node (node (lf 17044376608787) (lf 1157561459784024256) (lf 17044376608787) (lf 17044376608787)) (node (lf 12282388643) (lf 15704342535) (lf 12282388643) (lf 12282388643)) (lf 12175328513094859710530) (lf 127008828350631)) (node (node (lf 35736342749209) (lf 3162411) (lf 35736342749209) (lf 35736342749209)) (node (lf 1116998273120665752) (lf 109962437656616) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 101553310987325458780586000) (lf 138004616011947))) (node (node (node (lf 1286289) (lf 62129454063665) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 3424615) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 123159932829786) (lf 1581121) (lf 1581121)) (lf 53332555817037)) (node (node (lf 47832446984211) (lf 141304224653533) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906349229) (lf 13422862408) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 141302345490593)) (node (node (lf 120409073901723) (lf 3227913) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973036613654) (lf 12214255633) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5167996997) (lf 66527500754985)) (node (node (lf 123708011454621) (lf 3522871) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911276715) (lf 14630469684) (lf 105015911276715) (lf 105015911276715)) (lf 1728707) (lf 68726792478821))) (node (node (node (lf 9961593105864873607174) (lf 9445818464107210014928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 3482023) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691421857) (lf 128658162139236) (lf 106115691421857) (lf 106115691421857)) (lf 16980386013)) (node (node (lf 7896026202252887867526) (lf 1720444884026638398) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226795) (lf 16644087928) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 15504007331)) (node (node (lf 12684861595) (lf 3227927) (lf 12684861595) (lf 12684861595)) (node (lf 31339772813337) (lf 15435874321) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 11476983971) (lf 3424579) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504349) (lf 126456051843126) (lf 33539064504349) (lf 33539064504349)) (lf 1761367) (lf 139104127639725))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104396091565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 3227975) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311917) (lf 12214845494) (lf 68723839311917) (lf 68723839311917)) (lf 12617996333166656798742)) (node (node (lf 1433735) (lf 9445818463007429755056) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 3309941) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115557171361) (lf 128658296356966) (lf 106115557171361) (lf 106115557171361)) (lf 16980353181)) (node (node (lf 13745439023113) (lf 70927023841345) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781505959783715651750) (lf 1187847) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489772093574) (lf 59930162274341)) (node (node (lf 12684861589) (lf 3473689) (lf 12684861589) (lf 12684861589)) (node (lf 31339772715033) (lf 16107315312) (lf 31339772715033) (lf 31339772715033)) (lf 5436465227) (lf 128108608430249))) (node (node (node (lf 1122437) (lf 69826438324327) (lf 1122437) (lf 1122437)) (node (lf 1026915284316102788) (lf 3359063) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (lf 66526963769369)) (node (node (lf 1812127763) (lf 8658034777) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 3359103) (lf 129204361715875) (lf 129204361715875)) (lf 1450199766641705027) (lf 69825364418591)) (node (node (lf 88520954912905) (lf 141304224751857) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 13422878792) (lf 132503030849705) (lf 132503030849705)) (lf 1044949476249747652) (lf 1892455)) (node (node (lf 12819112095) (lf 3162407) (lf 12819112095) (lf 12819112095)) (node (lf 101717107875993) (lf 125354526933016) (lf 101717107875993) (lf 101717107875993)) (lf 14966972615) (lf 1925227))) (node (node (node (lf 110512261243017) (lf 1080995317913796782) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 3375457) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115691405487) (lf 138551887888456) (lf 106115691405487) (lf 106115691405487)) (lf 121510733373595)) (node (node (lf 10537312403) (lf 16846119099) (lf 10537312403) (lf 10537312403)) (node (lf 7315234853) (lf 11274616837) (lf 7315234853) (lf 7315234853)) (lf 15369543875) (lf 53332690051105)) (node (node (lf 50031738707987) (lf 3227907) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 16644104312) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 53330676293661) (lf 3211569) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371881812010) (lf 126455112319016) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085556937) (lf 9224444023324234498250))) (node (node (node (lf 1679493) (lf 111225898279995991730552880) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 3391851) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738221944865) (lf 136354072559706) (lf 35738221944865) (lf 35738221944865)) (lf 12839492372788972978204)) (node (node (lf 100615582834835) (lf 1153060609606910140) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 15033171973) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 1013431976714698912)) (node (node (lf 981886983818403986) (lf 3293453) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642841239) (lf 12886089792) (lf 105015642841239) (lf 105015642841239)) (lf 7315529805) (lf 66527500738633)) (node (node (lf 8265006124671624741008) (lf 3522875) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7010609527555859234970) (lf 16107044916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14698569923) (lf 68727060930605)))) (node (node (node (node (lf 1204359) (lf 9298240007368016167084) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3408201) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 119859250413626) (lf 106115557187757) (lf 106115557187757)) (lf 122060220809366)) (node (node (lf 1695919) (lf 1859795) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 3408249) (lf 58827831877675) (lf 58827831877675)) (node (lf 141300197695649) (lf 15436071014) (lf 141300197695649) (lf 141300197695649)) (lf 69825498701915)) (node (node (lf 48929945346057) (lf 70927023743073) (lf 48929945346057) (lf 48929945346057)) (node (lf 62125695688745) (lf 10201653272) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527527676485877828) (lf 128108474425509)) (node (node (lf 1302559) (lf 3195163) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 16912621692) (lf 35737953542169) (lf 35737953542169)) (lf 5302214727) (lf 136904835899593))) (node (node (node (lf 1105927) (lf 69826438324271) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 3490135) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823350956091) (lf 131954281152576) (lf 69823350956091) (lf 69823350956091)) (lf 51133398212635)) (node (node (lf 12013707411) (lf 13872528070709319761976) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 3473791) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 6789122479188201341064) (lf 141304224686273) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607913) (lf 14630838362) (lf 132504104607913) (lf 132504104607913)) (lf 1044949476249747592) (lf 1612345848116068390)) (node (node (lf 14966579355) (lf 3309863) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184553) (lf 136349643374616) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 61030076604459))) (node (node (node (lf 237585) (lf 1076488969238724782) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 3490145) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911309487) (lf 125358687682646) (lf 105015911309487) (lf 105015911309487)) (lf 9224371956933029675210)) (node (node (lf 17044108140563) (lf 68726792364093) (lf 17044108140563) (lf 17044108140563)) (node (lf 12684992683) (lf 12214255621) (lf 12684992683) (lf 12684992683)) (lf 15369609413) (lf 106390194929471084095537232)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638441930775) (lf 1106046) (lf 34638441930775) (lf 34638441930775)) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 87046201075363972919820304) (lf 3424565) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105016045559987) (lf 138549740404776) (lf 105016045559987) (lf 105016045559987)) (lf 8265082710607389065360) (lf 9224435015574619766954))) (node (node (node (lf 918828892453732484) (lf 141303419363561) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 3342701) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96716463925156082222497824) (lf 126458870415456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 123709890977949)) (node (node (lf 118209782161559) (lf 70927023726655) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 15435874309) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 1153045214430625952)) (node (node (lf 6241361947) (lf 3244303) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552530070) (lf 14362484822) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432139) (lf 66528037642281)) (node (node (lf 2885984291) (lf 3375425) (lf 2885984291) (lf 2885984291)) (node (lf 9224218816401005428890) (lf 102266795671606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14161584277) (lf 139104396091627)))) (node (node (node (node (lf 1597587) (lf 1957999) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 3539273) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100906021021) (lf 128655343566906) (lf 139100906021021) (lf 139100906021021)) (lf 53332287348809)) (node (node (lf 270353) (lf 1024121) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 3506553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9445602264933595545760) (lf 15704506474) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 69825498701903)) (node (node (lf 84628054252196339615170568) (lf 70926889590881) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62126769446957) (lf 1105972) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877768) (lf 130307766132901)) (node (node (lf 6375612447) (lf 3522847) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119897) (lf 10200973336) (lf 66524279119897) (lf 66524279119897)) (lf 100949364644900102929465414) (lf 136905372803241))) (node (node (node (lf 581639) (lf 132507192090855) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 3440987) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823350956079) (lf 117661166649416) (lf 69823350956079) (lf 69823350956079)) (lf 12765570287955624935450)) (node (node (lf 12013756563) (lf 17181909176) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 1105925) (lf 1417261) (lf 1417261)) (lf 8338874188302428700867) (lf 122610245099679)) (node (node (lf 828750302635278472) (lf 141303956119745) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497287824) (lf 15301927012) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829979639883) (lf 128108608643239)) (node (node (lf 8191210140627843104918) (lf 3457321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1116998273120780456) (lf 100066832859176) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 62127843418185) (lf 138004750246123))) (node (node (node (lf 368645) (lf 62129722695761) (lf 368645) (lf 368645)) (node (lf 6715398561535624495238) (lf 3424613) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 864796144299262110) (lf 136353804124246) (lf 864796144299262110) (lf 864796144299262110)) (lf 9224362949183415074970)) (node (node (lf 47830836387863) (lf 141304224768189) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 12885426181) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 106390194929469984315408416)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973103861782) (lf 11275477032) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1053962173398212802) (lf 62129454243913)) (node (node (lf 123708011454623) (lf 3424567) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648923) (lf 12885426228) (lf 103916399648923) (lf 103916399648923)) (lf 8855446076609772716176) (lf 68727060930667))) (node (node (node (lf 385055) (lf 132507057856721) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 3408241) (lf 101716168335497) (lf 101716168335497)) (node (lf 96718788228421268019740704) (lf 138553498501216) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 1720445434923302974) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819243183) (lf 16107044869) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 15369789603)) (node (node (lf 85837127663781805736280084) (lf 3424531) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515577) (lf 15033573472) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 136904835916005)) (node (node (lf 11476967587) (lf 3506497) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026797) (lf 119858981978166) (lf 35738222026797) (lf 35738222026797)) (lf 14094467220) (lf 130307900350669)))) (node (node (node (node (lf 73733) (lf 62129856897103) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3457359) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135012671898730668) (lf 12483280954) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 48934106505241)) (node (node (lf 1319057) (lf 1024053) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 3375485) (lf 102815948431523) (lf 102815948431523)) (node (lf 1597507) (lf 138555109113976) (lf 1597507) (lf 1597507)) (lf 52232909938719)) (node (node (lf 84122774184073) (lf 70926621089889) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645491191824) (lf 12483354682) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 110514274869385) (lf 1062977070778040484)) (node (node (lf 6375596055) (lf 3391779) (lf 6375596055) (lf 6375596055)) (node (lf 66524279021593) (lf 109961363914776) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 8855486620552901755048))) (node (node (node (lf 1630343) (lf 132507192058031) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 3277149) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705567) (lf 126457259802696) (lf 69823216705567) (lf 69823216705567)) (lf 122610379350219)) (node (node (lf 29138736029715) (lf 16980599003) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 1089553) (lf 3288703013) (lf 3288703013)) (lf 13490495683) (lf 1008928926440472734)) (node (node (lf 32437673631771) (lf 3162371) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388627) (lf 15704580202) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 53328528793625) (lf 3195179) (lf 53328528793625) (lf 53328528793625)) (node (lf 1531963) (lf 117659019165736) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 130307900137643))) (node (node (node (lf 1417361) (lf 111225898279995991999184976) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 3457383) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 125358956118106) (lf 35738356260913) (lf 35738356260913)) (lf 68725987057755)) (node (node (lf 47832447049751) (lf 141304224653501) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707709976289488486564) (lf 14362001413) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 141302345474257)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957927) (lf 12215001142) (lf 101717107957927) (lf 101717107957927)) (lf 6241755211) (lf 57731273269289)) (node (node (lf 123708011454617) (lf 3359035) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276699) (lf 15033172020) (lf 105015911276699) (lf 105015911276699)) (lf 1728659) (lf 68726792478797))) (node (node (node (lf 1302673) (lf 9445818464107210014896) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 3506545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744829) (lf 131956697071716) (lf 141300197744829) (lf 141300197744829)) (lf 15101304989)) (node (node (lf 7896026205551489900678) (lf 2105473) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452267) (lf 16912449541) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 15772442819)) (node (node (lf 14832345243) (lf 3277079) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136309) (lf 15436226662) (lf 66524279136309) (lf 66524279136309)) (lf 15906480325) (lf 132506789404873)) (node (node (lf 12013854883) (lf 3178821) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 128655075131446) (lf 68723570860085) (lf 68723570860085)) (lf 48934106488855) (lf 139104396091621))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ad450380d9159e34c457d8acb08ce09c44d889b312b6254455389cd1a7a2b4c0a4833b1a9a263c1b883750b0a25141d2842712da2b5c581807d05de0d2c23488f49a7b2b2c55e802300420d2c1f983f507fe228456b8aff15d60e946b3892b06e222d4047849d111a1e24473880b0665119e1148acf1ab60b9456580551576000455a846700fa25b44a2898f029235646ae8d3c88cf16146a6846715a5353619d8d6506e9119e2c28d6715ae119c2318d3d155235326b3cabd156e0e941b9844d089602426b2cabd156e114422780909abb256c4ef83c6940f0c7c0858199019a0154011801f00022ad45038acf01c625ec4be89451292263c4b781491a622bec5658d63139a25444d98d5d04e1358e01180210696227c1fa8aff15ae35864958d5f874a22da6aec22915962aec55a82e500fa356469e895b1a9a356e213846306e60e9456b4d59861206e41f9846707fe2b5c57f83a5125612726a6c3090372277c55383c707e6119c56b83a51a9a12726abc99115b535562698d2c9aa713342984d518a2a34ae34d89b8940f2b7c18f8229021a042c0cc80cd06a608d41188aef1a5634c457d8d1f15b62bbc02a8abb004a007c0028001156a354c03e896d12de25144a4898f140e05242768515141a256c4ef83c708ce2b5c56583ff15fe22844958d509aa7008c0108d1d141a283c4ad8951154e2734690846715ae353456588a11aa32bac6a7c7771165353647f893516062bdc41188f49a53145434dc95714290f0e3fa88bd11cd0c7e175831f0d360f0c3a587590eba2bdc57d8acb113e2bfc68dc92711650f0e0cc8d1b0786042c6944d378ffe239234dc31f03320bac68d83c3078a08a4086810b00aa2aec01180210006000455a8aef1a6e09044d489ab135a25144a4894b131e25bc4bf814b00fa038c34d8d290e962b2c1a589cb12b6289c69d4d4b95ae07245734d498e961da457586f10e861d1440b84d31606180447e8d4794562a4c5564d298046008400f82711a5226ca69bcaef0452043408580cd0046008406c8adf1a561d2c69a8afb1a3e2b6c3b58aeb0de21d0c40b8b031a862a9c4ad8d369a8723d447f88b29a7f16bc2d88ae712661acc3764d358e961da43b98aeb15b61bc427b87449a572b7c5778abb004a008c00f8005156a09c44dc8957142a264456d8d1d0a2a01f4276896f13832a2c503499189ee34b218fc19905d6346c1e183c502062adc55e801d04be0124086810b00ae015455d80250046008400f800300022ad41318991029634ac69a8adf138234f44ad8a271a7e01f44b68945137e0a5c18f8afb15960d2c450889f139a2bac57f8951141e350c6a2cadb09be14526a1c4cd0f1e14b445984d3125218043468ae6863f2aec55a807d12d6250469e895b154e0c7c5818d41904e23d269fc69b09ce180269ec023004234de4e58d2093830bac1148abb004600840018ab515de09044d389ab128225244b7807d0d36270457d8acb0696272c4e6895b12a2289c5078d370f0634ee30084d30e8a1bc469cc8a115d5270618f88af151a256c55389c09a6b0bac06680571576008c010800300022ad42fe80e312f625f44bf89451292252c4df896f135a0a5c03e824110522b2c1a589cb12b6296469a4d379a3a2b6a69acd2d09a61caa695c19905d6098c114810d0216033406c82351a5634ce57d8d3191362b2a696c5d90c2134ae56f8aef1a360f0c55d80250046008400f8005156a347c56d8d2d00fa25bc4a48a0709da34ac28a4d2f8d163452696c02300423474695ca0f1a5325444e68d2186962b2a68ec025003e34824e0c8f71605264613182eb00ae2aec0018ab5131e26444a2894b12da25ec4d489c100fa0a5c68e8aca9a4f072418c8ae715ee34963be8d23926622ca18fc9c51332015c02a8abb08da073c48f831e9a3b08a4086810b019a00940118021003e0d2c4e589cd12b6254452c8a0f1a3a036411a8adf15de226c57d8d1f15b6348628a85890a31347e27b87830e8a223c3084d1d8006000455a80e30482139c414872a9a37015c02a80030002052414a899114e2270268ccaa914b1345e0c586890ae616043e74cfd8ae633f268ac5d90c1d344e390871f0afe200c0374d098b523422688c2ab0fa1343e3ea87b29a1b091c3c287449a17240447a4a6595522992684c3050121341e2ba8d0585a201ba681c2691a03296467fcaa9136133f62ba88e499f7224c1eb865299f30a6c1f64cf78dee225267ac0df01ba33ba679c9d919e329f452f4cef847208ec660ccc1000d33b61f581b50ca533ae0af865299d303641ab4ce7846a0d52672c6f91129338e391871d0f220882670c67700dd337e20b8cc899bb0d041a1801a99b71f243e882dd0aea01ba66cc96d19af016c4b0c94512c1335640c872c927f24fc0034cd38dfe15343e74cd1800e016c49f8a9b12bd333e5468ccd9552274a665ca590e5533263fe87fb00dd331e4488cb4998b10ec47a4cc389ee1832660c07d12862a744b64cbf92da01f265ecaa9151932ee25684ab0f8d32e62f185e5003532de0778610996b09343a24cb3898e17da658cbe30eaa2f9a657c39117e132b61cd8bb6995732ac6268623186d32ae30c861d187532a66538bf107222f4a653c37f070a2f5a652cca51902322c3a68c98994b329463d875518fd32963a787611911) (ReplayFast.packedGroup 6 0x1ed26e4cb0311fe0e0c55b801d12522b9c3128adb1a5a3454277868b11ee2a9c4ad89ef159611cc1fa83f315a6230466e83ea9b8f189c3148ae715b617646db82638cfa17cc266826290ab2b3c1c180050042007c42a811a9b8b23dc2ca88f490ab26044ad89d310aa2c0c6dfc43506a921560cc835310aa2bfc6df8907160536fe4c2895313e635f62398405159521564c48957152e26144a989f31302256c5538d7d160621546df8afa9b8701f40a5896d1b832a744c74dbf930e25544db88b31aff369c6bf8ac69b4f1d2c011801f046a09c457783190efa2bda42ac90d08ee23d44578309102e1d2c42a889915ee2bac3ff887e9afb23fc23b82e5160623fc02a8abb00022ad447b88f50b2a01f44b68945131e052c3478ae7125224b457d8af710aa22ba002c00501b2369c6be4dbd8676104c1f54d7d95ae2b3c6988d7d15f536ee1d28db9926e22da6dbc89715fd36d641188f29b67256c55388f69b630cbc24d4daf8752099c5634dad86760dba6d5c26d158d36a64db847112aa27d2682c8c1157a00746824da783922b9c0dc8abd1a622bec56588a1113e2bac57f89290cfa22cc37486ef0f1e1e242ce85d1099e20246d2c5f3111623926d1c4cf00dd366646083ea9b2b25544db4d838d6a152c32c4005800a34c457d8a5f15ae2c0c6c18ad308762b3c6bec3a51596227c6be4d83957a007456588a1113e2bac57f892b1182104c47488e70d0a1a1c6bbc80b00dd350e3c283af11692a8647f893511e6208c57b4a5f9606066402a8001156a10bc21a814901c6263c54e897a92ff1a14472485395462a8203dc4351605001603d810b033201540008ab51a622bec0028aef10a62b1c4bf8355159e038c4bd8945131e052452f8ad7074a2b2c4508d989a4f1bc43bb874094bf008c00f8d2704ce26cc504cacb12a227346b1497f90a62b1c011801f13a6275c4ad895313622ab4133826d0612349c3a58ad71606350c40b885515962bdc450889f126a21fc57587ff15fd252e49b88b290a71e146bb44e9925235a2002cd3115f601ec086810b033201540008ab510a62b3c071897b12fa25fc58189451292252c4c7896f141205240a58a5f158e13a457381c90d1e2b5c1d280049a9711a44e544e98046007c5658d63113e273457f8951125226cc459874b04d90016002883111fa2a9c4ad89cb1ac62b2a002cabb000a2ad403e883311fa2ab44a98a5d0e5a1ccc3a584e9116a1d5c6ca4a5f875235fc45c4a558f2234e2429c023003e0d544e9895b1362214c5638d4b04d9214e1aa89d912aa297c4e9895b14aa28340128023003e360c3968da315ae0ebc45c879b0f221e5c56d8aeb15ee1464429870a9b4735fc6b74da18752368267fccff154d3686126878506e226b427e8cc69b3f23fc49988f5103a2bda6ceccb91b371acc3074d9995d6365e3bb88b89b2b24d457b4d4b8e961d6457b88b3126624d46a54d93917e194a6c8c90b1b1f1a3c47b4d8d8d16183a6c5c26d136236264ad89d306a9361e1fa83c69b0b0ebc19782869b071d2c6bb4d81883201ba03dc07b158e34c457d8d771aff1e446b94d7d95fe35ee49588b69af3134c3084d779ade2b5c6bac3af117135ce57588a1159535c62348a0c9adf072457388b31adb24a46b5cacb1ad3227c57f4d65898e17ca6aec5d91a93133433e85f29a7f242440e88af11ea34f6546846995522a9a233ca91152629e218fc4dd0e55098e44c8aea80f708a4086810b0332033412f831f08ce1d2c23480d9159e01ec57d8d3f0b0a08a456581b902762af402a8abb0046008400e8001156a098c56981490676263c1b88375128a0e94213896d15ae2c0c03e81c905de2b9c69e8aa712b6272c1a583f3080a2bfc49488c11a0b23a41f788e70d0616046824d3d91fa23d4345869d11fe24444838ae315ee2bfc33685c50dd5098e56581b91a7a272c4ad89df1a922b5c1fa82629a932b2c1d28373084e22d41e3892b07fe2bfa69fcacb0372359c6a68ad715a60fd469e89cb12b6277c131c3c7085e2c0a03dcacf04c61d2c11481b9157a2adc3b7875d0ed21dcc57b8aef15d62b6c37887450e8613c427a8817107e35340488b0315a601ec4cc82ed135a0dd42268ad70392243457388f50b9a2a9c4ad89ef08e20fec57f892d1a6b19f437749ad956e00744d5c33f067a006a4cccabb00062ad403e824112de073e54589aa80f71d74577876f15ee2b3c3a582290ed22bac378874316061dcc56d874509ea35345698abd156e20fc04885fd037204ec02a8abb0006000455a807b0d4a09044d389a9128225144cc898f029618ac6a48427085e06dc0e786c30d7111a6233874b063e08a40858199019a015455d8001156a2b7c2348afb1a6a2b3c071897b12fa25fc56589451292252c4c7896f135a05246b189cb12b6277c69f807d05da0f1c1ff83f515fe2b5c6adc92b1ab30e9445a4d3f959e08a42348afb0e96000c55a807b0b0a09046b3875915ae2bdc0e48d2315cd34d6114846915f61d2c08681b9019a2af455b80591576009400f8ab506a608d41188aef1a3e2b6c3b5877115d62bdc37887450e86134c27f8817107e2c0c0488d43154e256c50685111a7e01f44b58941144617040e48ad7140f24d445944698eba34d45774467863e097c114810b0372066406680551576008c010801f0002)) (q (ReplayFast.packedGroup 6 0x2c0a6d5cdd51369368647f8acb1b3e13a62748ae69b3f189456d85d91a2a1a2c47b8aab12a228d444f88a115fe2bac26685f30cb619cc31a8ae29b3323fc6cf8933154e2bdc4ad831913de11da6b4c69711f534c62f08ae28007000c6994d05899a1c7252fc805110d01564008886800b20146db4003800a000c4a280d9159e033402a84271596297c56b83a513be0dcc5698d63078222d414b83931a0a2b1c4ad8a591a61358e4958d6894bf109c09d838f052e0fcc1e0840515a62bfc19d8d9880ab2c0c0cc800500060364567894500aa0ddc52f82e315ae34144ad8a5915960e4c56388b51a861d2c3cd879715de2b6c57b84df1a8b20743954d318e9608a4126879b15de2b6c26f872e9a0b0ddc5068acb07262b1c45a874b004a007c6a1879b1a8a2bba52fc05506ee23fc52f8ad7126e24ac49a8ae715fe2bdc34988f7154e256c52386d50b762b6c45c878f12f5297e17180549413137c300497b913a2baa02acb03003e008408d898112b62a9c4c2895313e625ec02a89e99abe2b5a4efc4451b59098e126874280ab007c010811b1302256c553898512a627cc4bd813b00aa241c4898aff15ce098c5698acb07ea0a5a131c33b1a0a0fcc131405580aa11da4bdc8ff12f62b5c49b8ae71606263e34988f692f723fc23b8b0300ab015455d8001156a23dc47a86a50d3a0ba46e149458c42186c30f8afb15ce2b6c6b68d72800734c40014263852e2b2a0a5c4f70e81015e6e38ade800701540cc8001156a098c1a680e312f625144c7814b02922b7c00280cd15f6000c1e08acb00ae0a5c1bb8393071e2b1c56b8da115de22dc47f8937125624d45738aff16062bdc347865f103a1b444d6c8f3081711a452342978046008400f811b069636244c1405784c62bec0018057116e0e9414b4057800201540cc8ab504c60d34071897b128a263c00180cd15f6052c3158adf00ae0a5e52f8ad680072bec02a819900022ad4131834d01c625ec4a2898f029605244be894912de0014001829706ee102c45b498d86020242237c9531495102e14b8abb156a23fc2058937125624d45738aff16062bdc347865f0da2291c4ad8aa711f2208c412807c88172b5c171c38f15950a5e010801f023628244c1400395f601540cc8001156a098c1a680e312f625144c7814b0c5605244be894912de26fc56f8005019a044400183a5116e015e1d289370a362b6c69684ef1a2a169c4d686bd089a0dba001cafb00ae2aec0018ab515ae2b2c6b183f5139627344ad895113be2a9c4f883c708de0b8c03e840b052d25b63be88b288172c0c350882d11f90d466c489f084c72b7c0028199019a2b3c1318ad706a20d3c1a9896d081634ca2c6c58d11e5102e56b80230042007c205811b130e25544db8dab1165102e56b802300422b2c6f689b312a227341a5889f0782015c02a8001029226344a089e9081537b6011801f1bda2b6c3128ae7129636ae45b874b075e36aa6f6c8b31bbf008c00f874b0f3636aa6b9c8b30f1e35ca4b6c96d1a65362655189cc92db23fc09d80551576000455a8937125624d45738aff16062bdc220843b15a605244c7894512da01f434b88230b662a845538aaf12b625545238a1f0da6196c32f8ae30bb234b446384d30cae14cc2cb435186a236246e88d329bbb1aac3074dd99ba2371c57d4dd1916e22cc1d78acb158e08d457787771a7136261a880051ba236241bb838b116e2bea6e8c351019a04445818d8b15f6229c6ec4db7900e01ba6c5c023003e22dc45983af0e96362c5634855999a26c21a8c00503320334010801f11fe36dc1a88855023626044ad8aa71ba22b9c58180551576000455a88f711ea1a5c34782ef1b853746498893715fe225c57d48558a362b6c42a8d759a5a13dc5778235158e37446ba4db7800a36dc6ee498994a226226eecd8906fa2b2a694c8f715b634a45584d898042007c08d8d89130136de06681111bba2c0a42acafb0c4e2b9c4988db68a3718943148ae7126e2bea131c0cd10aa098c52f8acf15be377c581838308ba37a428d8afa9bd71e544594de9956e34542ec88b30d1618442d38dcd11ee379e483891112262bfc57b8ae70f2a1df433e8503095217ca6efcacf1bbe2b7a6f2c4cd0e41378e3128d569bc313dc3094ddf96060e0c6eec8ff1bb1376e41387329bb3345434588f71b9b2ab44a989d706a9372626485f29a5f274c55489ee84c72b7c42a8acf0706001406683531b92098c6e68afb1a5e2bfc58189071aff3454459868b1b6635fa697cd2f160537461148d1f1ba1373622e851b8a3636da6bec9531521098e56f88ff1606373456f813b04c62bfc47f8acf070635f26e9ca9b1319098e47f8acf0706117455b801d1606098c57d892915ce189456d8d2d1a2a13bc34581b511ee115422c8aa71182337417e895b07de27bc1f9847284c7189c3148ae715b617641314dc9870637245818d2f15fe17646e94dd79522375654989f29ba7241c6be860f13de1a2c6d94d2f8706117428d8afb116635fc4ad8aa71b9e2bdc4888d2e9b9f1df43cb8dcf15dd35fe4d88d7e8a37040c55e86270c522b9c56d85d90cfa17cc2fa85d91a5a183c28d86b30dde06040f04dd195de1e6c6e7c235158d37261c1813b11fe2c0c6e38afb1b922bfc6be8dcd93de256c5538d2f9a5e23da6e5c95114ce) (ReplayFast.packedGroup 6 0x2bac36688b69333340439646cd80022b0c06683ab07620ecc5678ad7158e2a8456f88b30e961e3c3bb86cd15b62bbc4d884df13312a862ec88b30c221d2c3bb86cd09a62bbc4d88999846a25264ad8a590e5d1b36011801f0e962662133cafb1596000456188ff1142227c5758aff124e24a44958af716062b9c56b894915be1a4c13386cd1171295638e88dd0be51b363c787910eee2b6c5638aef0c2e137c4be8601136e26c2133c69311fe008c00f83ab076622c45678ac7148a10d418c8aa7155a256c4a989b113de29d4515827112fa099c23b877115de08a456d86f11a761d0c26686cd102e1c743e9886492932b5c0008ac3019a2af455b801d1a2a252445c878f0f22013409b8135030206a40f24949819a345434580011586008c00f83ab07662b3c56389e906322a9c4ad89b104e225f43b88948948b1a4c4f4c43511ed2746349898f139b351c30049bb952628aa4dbcaa9144d26666d3826c92fb008c00f875912f70c641384955837204da4a8c4df0e55253e379889480030004699458d8b1616324a4cd5715dd1446522829780fa253c4ba400180020ddc14b8acb07262b1c52a88b489d30ffc1e444618b761b5214bcacb071e358c56b400394b22aa450640018006033400080d901ae0a5c567846113d2072457381b9159600940118021003e22dc4598d7307521d2c56d8ac709d209c44d989b912a2255c4e68a150696146420285af1a6a2bfa274c31915ee1e2469c4461959e27a400f80210236261c4aa8a13136e2b3c0128023116e22cc6b983a90e962b6c5638d1d0a2a09b4138830d09be266214bc2971ada2b9a14bc29703922b5c4958d6a88bf22443e44297803e008408d898712aa26dc4c28953149626044ad8aa711fe2b3c14b8ad7126a0e945818af71172277c3498ad311ee1b544798aa1087a16ec40e89991bbe2b6a14bc01f0042046c4c38955136e26144a98a4b1302256c55388ff159e008c5658297080a0fd457f8ad3124e0cec57b8b030d2623dc36a88f3084e10dc22f85b3103a0dbc4cc8dae80f717846ee400195be000c0668001021601ec171c377116d01ee47f82e315ae24dc49a8ae715ee0ddc012801f0bb23454308868b1172134c3a5807b15b616ec28a86d508de284203dc79b158e0e4c565400180022b7c00180cd00f62b5c6af8acf08c20d4c0128023003e17646b98611116e22cc56d84d3075e1d2c5638d5104d911866af8acf1ba2362a03dc0cd00062b7c00080230042007c2ec8d150c221a2c2d384e912aa261c4e8811b160601ec2308d2089d322cc3a585d90c22134c012801f14261454274407b89a622cc55b8de700f5038e254850280f722cc3a58025003e35cc694400180f62b7c00180cd00022b5c49a8af7160624ac57f893715ce23fc55e8ab7004a007c2ec8d150c221a2c26985a701c62b6c2dd8511141a28444ad8953154e292c367865b0cbe17cc57184a90d6e140c0488949159e09546b3494991fe2adc00e843b11e62b4c40d8cdd118e339457940e39a2a176430885a709a61a2c27b8d4d15dd0006581807b033a109c47f8adf0006033455b8abb003a000455a842f086a10dc5698acf01c60cec1b7897d06ea2b2c1d4894904522b1c4b78d7f00fa256c2c28d31154e146c5778d9d04a62b9c65c81c90c220a5c39e8405112a230457f451b906223ca03dc8ff15be000c066851b15ae24dc49a8ae716062bdc03d8adb0b76009400f85d91a2a184434584d30a2236cc506410d9186225203dcd151a5a1a2c2d388f7154e2ab44ad89531362275c086807b159d146e28d8b02928b1a2c47b451b91fe2b7c00180cd0042007c2ec8d150c221a2c269851b15b6251408d8025003e23dc553895b141a14543a58d6e928b36cc4c0451b8d16176447f8021003e23dc553895b1302046c0e48ae712521b6457f85f3099a25ea001c9450005015e400806e8007000c02b8afa822325644dd400395be0444066800315ae146c5658d5f159e35d41a98ded1362256c52c88b311422bac2ec87770f1218445778af71606134c399c81d0e6535d606681110a3637646c5451b91fe24dc49a851b15ce2c0c57b8adb1bc634b42798d1515de134c3458d4d903a23cc5538aad12b6254c4d88a5d021a2b3c6ba87311bbe1d6445c83af158d04361d28d67117208a46ef407b9aea0d52001cadf022204340668abb00022ad403d8acf000635345738b031b3e109c0ce8437085e038c569897d067625241ba896f00fa16146cc8d9d957a2adc00e825504a636726cfcd9f12222bdc459877d1b31367e45b83a9158e36644598023003e1d2c3be8af7063211dc6d58270936b2a4c4da4d999a9a2b9c0818ab7003a35cc2ec8d150c221ac42818017095217dc2f9867f0195353631284e99ae62b6a001c07b159e2b7c088810d000603340008ab509d20674071897d129225bc5818427159623fc55d8ab5086e10bc03e8ad30b0a0cec6a6836f04520ea45638d7f12b62a9c6988d9911e536766ce80909b3320c44118aef15ee378c4998ae69a631a2c3508d310c1d35fe0118021003e26c44e5826708be0d2a274cb03159635fc5638d9915de378c2744d99959623fc6cc8d9f15cd35fe1d48a55117101ee56f8da100f62c0c08880cd116635fc4888af71b9e37a26bfc111019a35fc6f44da195be000c066807b1b42))) (q (q (ReplayFast.packedGroup 6 0x185c7164e9f9afa22ba74ec8170f8d3a6e213836c9d331bcc46288949c631ddc3a14e178c5222ba424c8491ca1293e3c78a4e9093212473d4d539036396c7064a4f814602746a9497589a61802424c84916e63924051809f15222e1c4ba8b83149e1d2c3c787770f222dac5bf8b5710323a3c5bb85bb1d3222dc5c3878f16d616ec3c88b570eee2dfc3a58b931aea1a3c4798aad155e2a4c53e8a5d14f638c44338b5f0632385a74cc8ff12562e4c5b3868f11e60c6474bcaaf10ce3a5653e8a7a9d1f24a43764a4f909225d45c18a91170e2dcc724805f1582196c45c88b311fe235446e892917262ddc3478a4f0bd63a3c37887430e3e225413a81ff04413a3e2668b0b01062dfc071860d1c1a3a3c5b74a4f916624a45bb8a91014602745608b0b01061c74298888f0de21bd437b8b6b0bee140c00d860d018a2dbc5a98617149d3a463ab89509c631d2c3c88e309d1f2ab425c84cd15262dac508875719bb185c26f85bb0a1d25d602f8ac10106018445e87f50de61f1c2a780190956338a424c08100be2b04585808300c225d44248e9117163a5474b88bd109a1ddc38e871f1d1e131c2f5854f112a1f3c66e82ac9d2f0204041884a9d2b02040418e949d2325d4424808101063a4474ac7f51095212604080830de61bc44244e9192ea2e1c40b8b731d222dfc5c989090cb619f45bb868f11e62a9c5548a471c8a2dac3bc8d049d2325d404080830e4e2132747c08300c200640fb854f0f9d25d640b8b731c92028c04f865b0ffe3a3c3d388370de62e4c5bf8a9117163a445bb89750c462dac749c78b1a093a4649686ec95231ffc05180a1124e1e2444349758d1e2c1c050809d0126242c4798aad15562a9c5498aa3155229745488a35148e1b3c3688e91115e0ddc396872b0c6618d41148589094a156c0c8853d143a27b44ba807d04662d5c3c682869d231d2c3ad871d099a2daa747c7ff014602847478775110e249c73d4e8f8102020c4274e8d8bb21832745c42f11e93a2645e87c69d0f207426f8e85939a23ca741c0d90706384c21a8e819c420d5a73fc77b0e3925be4b7807c9c731dd438e4cbd954e32f44574e379b062dea527cb930d1a020402f8ac116162e1c6ba85bb0d9e292c5248a4f15262a8c5288a2b146a2ac470986010c6623cc7068b5f09be14cc40b8b8316fe22f437c8e39112a1f4466e8e369cfb1dcc4574e7b9ce62e2a73cc40b0da139de21d88f71ceb38a41ab4e7391362d6a237c1c912461b4423788ae9ce329445274e6f8bb2330a736c8930a9a334c1f186589cd7131c734c71d0e7212da733c1c91c2639963688e63936e291a730c23506b1397e03f8b0b024202ac07c4e5d91e6396e42f8e59954e395e5548a749cab21343e34e53912e2e3a724ce491ca32e3c727c89f16b5393645c83a51275392e1d581369c93020c03f86730cfa1af2723c8190e55391648f85bb0c461b3a721c13b0c69255e4ab8a4e9c83027c04e8377070a0e745af8e2316a538fe0778d2c9c7b1f041f84e3b902e23ca4a9ca5d12a62ab44794e398102017c00c86ff0fa2225419d82ac9c6f0cf41564e358eee2132719c4f70f0614ba718cb571c5f08d43964e2d8b761b3a715c911086a37344f44e29955a275e54989d69c4f2ab4712ca9314b9388e077813692af37c44ab8a7e9c4328bc70fca5113b511be2378a909c3b084c1a54e1b863209ba70cc4d30a51385e1d28b669c2b02e40b14e1381b2180a708c31910c1383e1d48da69c1b206c4794a4592262912705c6730c9d38261d28b5e9c0f0ea41b84e059112380e12987489c03094c3a24dff917e19b44744dfd839211826fdc8ff11e52d8e46088bf16c62dcc6c7c42f1b1d27e6559847312b325644fc4df989be37de413872a9beb1a4c4794df38b76217a6f8c9250b7621a26f7c427087612642098b629bdb209c3964de98d16193a6f3c0d91bc710a41ab4ddf8cb612e42fc4ccf999e0d5a4e9c9d3155226026eec8c107d1250e54e89429bb3072423c4dd5838e336666c807c9ba3137c2dd885f1b9f29d4665caa91995371e4138aa09b87070421984769b0722845ad495f87ea11ca4a0c95f00b524fe4a0893e94e7230c2f08d82906b01f441a8973148629ca6dbc28f052618d43198143028e14e429a8cd09433244421788f888432a6c50c441f884201a420f4daf8bb6194a4bfc92f1b5a3604402897e9b5b23a44738687000901562e580549b5702cc07c4da7849a0a1a6c0c41b1b0136862bd85770e39367e41f82510e8536666cc8d9d8d0220244724d999aee239447386831b01362e67e854e9a5313fc6944d639ac635fc5de8765187935fe3b887631789358e6b18c7e9adf35ac404880b1add35d65c3890f172535ce37887209adf33840378d6d883623a26b5c8e511ce10646704d678726010c08d4d6398861dac5e54d579aae30fc3b58bc69aaf1d443a98bbc9aa322fc650868f18cd338633c8ce09a9b243c6504d3b89ea1d0269ac88f0bed34ce0c285811b6d34c61228370942729f45094d29907a1d02690c7d30e393476129837099731b7409b4abb8876263a55ac2d900dd2a8621a88f485c71be43a0426795f6099c55082e2944f08a41b8495b92b6289c3004aa184ce2bec3668acb1142227c5758aff0f2224ac563838d15ad1b361bb88b884cf2bec56582671142) (ReplayFast.packedGroup 6 0x24200dcb4300352a6e595801a95272c8c00d4a8b9636006a544cb4b00352a1e599801a950b2d1c00d4a83969e006a53ecb3f003529c6593801a94a32c5c00d4a43961e006a51ccb3b003528d659b801a94672c4c00d4a2f963e006a510cb2f0035287e585801a94372c2400d4087810e006a042c085003500fe01f801a807b00f400d40398072006a017c02f003527b655b801a8113022400d403b8076006a02dc9ed00b5001e4f68006938727b44e1407d948601f24b2ca7112c92536538894c928f2a2c4a349a39516268a4aeca8b12b9264e54e899293fb2a7450d49bf953a26fa4deca9b1379269e54d89a692f32a6c4bc44a79526129a054ca93015107ce55181f293f72a8c51a49e1954627824f3caa9146506864fd81a082ef27ec0bb499f93f6279a4c5c9fb131525c65288970932f294451c499594a228ba2cbca7d0b2d228e54288a293272a0c45149779512228a4b9ca871145165e50f859692e328842cb44a793fa129a0f9c99f03e506864cb81a092d326540d04177932605da054c977015101f64b9807c92cb25c403e405b92d2016a4b1c96300b525364b2805a800f25340034947928e001a688c701118a3442793c9051e4d3c164628f049cd71bec7354e698df639a267ac03319e933be01a8cee9dc300fc770445f918a117a76ac9191da93d1e3798f469cdb230c7364dc7921a371a7b9c8c111d13bb63bc8eec9deb0cf477a4dbd87663c8a6cfc6fd1b3d13b64608dbc863b026418e432181320c820e5c0970395073604b81cc8637026418d42178046085a10ac0230429038601980e0847f00d411f423d806a08f2120c035048113ae01b84ec897b00dc2754025804a12f22dec09b0b79343637e8d0c808b007c02245c1813617022dfc09b0b7d33ee4468cfa9ee324ac79940e3807e038a6a6c91f1a9936ae01d8daa8bab028c2ea4509807e1422280c03f0a01141601f85048a0f00fc2834503807e140a026c0390099175e05185d68b9f028c2e745d38146174a2e8c0a30ba1032e01480ca86670284199433181420cc219bc0a1066d0ce6050833883c3027c0f041e7813e079a024c039009107a604f81e8809700e402541e3813e078a684c03f1a1103e601d80f881f700ec07d40ff807603fa07ec03b01f9096e01e825a84af00f412b41018076040219ac0a10669089e015822683cb027c0f2425d807a097212cc03d04b1334e4618cd289a300b4268422580560892111c02b0445088601582209e23027c7884ec58ae23b127b7c79111713db63108e129ed70cec77f4f6983920e3c2394f6780da10927b2c54b0c9d3d8e2a587ce9ec3396447a4d339182104c699849c9ebf21fc2cf88869e6723047994f5d884e23d27adc54b0df221043e34f598df21d227abc37d19d13d56254874494d729f45354f53808e04e27a8c22909a61d127a7c21f05113d361d78f0c939f2a4c4e74a679546299a7a5c179092d3d263498f369e8f1fdc3e385710e393d160d783ea9e87172c3754d3391ce34cc47447f18fe21fcc0374f418fa6218279fc2a307d125ae4b5807c9e7b145c28c84a109790bbe17882ef06a93cee34c88f692cf016c52189669e731a743004a7b94f629f45264f3781b20df41ac8e210c0d250e4a1800692c30c6c02d8961138d117e22f83e894032a2c5004f3585ce0b941aa4f338826239a798c79b11753cbe023812e9e5b134c2974f2b83fe07f41f44f2989a61d02793cdf51e4b39644304f23808e04da790c65b0da13c7e11483589e3b08e43964f1b8b8e1b9a78cc88b0c1d3c5e41388f29e2b0aac1f44f1389de1842754c3431d513c460d1817903c53c3e3cb88b49e1b1e4445a4a2b952628ac3014e5790be296672b8a5894bb2ab440e874d14b93c2e3cd88b89e13152425b4f0790a629da782c3f107d205f466d480f8fea1f2202bc80300ad2036406806d101d3c0e03e896b1389281654d8a049e03230c3e44eff849a0db252eca9314ba1cb277ec7651c213bee21d83c89df3331447a8ef7885e2fc277ac25306e93bce035806910213bc62ed867311d23bbe6d7864f05ba05f467e806e9ddb1bc427a87449d0303647408ee888ab06c40da8d1488a7115404584529dd7396c6624e018dfa3802774c0d90c3e1812773ceb311e93b9652e8a931dc72ab447a4e15867622541f483ef08a23852770c5010b3616a44404edf8d0e1a140374edd8d021a0c037427b84fa09ec2984edb891211fc1b64ed980d601b420e4ed7836a115a76ac5bb10321d5c3eb885e9da70e0421483549da3086c38f4ebd846a3af4395498d807a2632767c029005a17da766c7890e493b2e16a841c9d9317642fa4ec7836218524b5ca9b12d53b1625585509d8700a40c380049d8300a401685f89d7f3a943004ebd99e60d5275dc31910d13a8e5bf874b0eae3a8c5b54eb98676225252bca9314ad3ade556898595262612759ceb3155d387e42486731ca1285670f8a149d6b24d44b64a11952628424eec9fb13b93ace678872a9d631f141f84eaf816e0582756c8bf0fea39b24d5cac1161626aa755c3ad09253aa605883ea9d4f18043958ea599e228b2751c0a3013a2c2c041852f0a6212fc2844e5d9d2a27d2704c5bb1cb92a9e5548aa711e521264248e369bdf028404f84271bde382424d4def8142027c6f74ea18e9a351471388f69c5b)) (q (ReplayFast.packedGroup 6 0x429e509850ea14b004453e50979806425c5d750a393c20f222dac6630b6942863c48d58a13f209c645509d933632fc0e5909b8b621b5284cc0ef06de34b41b9833d067e17cc254803ca12f1a2c349903518ad007e010801f0002045a84ac4cd0e49424e26685f299a3082c6685091814e180a7c5c5e12065163634b858c9ddf22fc33988e511d2176c7c58eeea11f2f9c40e8be2a11b2f9440d8be6a11722fc47488e710163382844c6f10e3d421e0e48b96a10b134c287508398e6206c63850818de61c7a83fcdcd11e941a60fe82ac9b1b2754555835711ee03346c64d6ba0d233246b5507d8372127283dcc350852301a83cc4f70c2141de12984ff20bd41d604a809904e141ce1d184948b1b16343674d6b917e35aa838c81d185541be63f881b18f941b6616881b185d41ae3c788b2a0d322fc33c8d6ca0cf3f445d3426590be099443250658f1222d2831c70105423c02830c3f5038211ca82fc013001e00f282ec7b30ac21ed282dc6f30ff21c8a82cc0430a31415e37887750e3d16e63f185b910bd3e2e20d8d8119fa15fc32b8f8b0bf1290602d8a410ccd3bbe45f88e91dde239282accc911cd414e2d18ec49de3267c1e44ec1917e19cc47488e505ba176c7608ef120a2061c0378cfd0cae3e2e0568f8aa0a3176c33985f4a09f0b64110504d906e1d02825c81b1989267e4cf8ab2a09331bc40e8c72a08f207466250459426261a821c7771ae541066148777185540fe2dd86250d9d40f634580cd1a2940ee25084ea9aa71f542dd8d52a07316ec40d885ea06f2df459c8cd8a06b1764819c0ef0c1d40c6119822f198140be32e85b58b6a1b3a816c7210e3a0b6c110502b9b42173a814c31908e1409e0d486bca04b03bc1b7502384e209bc0f68240a0430c645724d8b917a1fd46c58edf11c9407e11a8dec9fef407c2dd8ff71801407e61083a517e5407664885bb1881362e40586f3117a239c16c82cf0e461f243e784c70b4a362a80dc7770f1240042dd8c88a03339c4367501793c628dc80acdb7078d404e25c82091ae540467318e2ca01f351c479500d931e3da4805c9591565402626f8ea6a00f1e2438f50058876339a801c319071a11c2800c7770f1e30fa7ffc3b111753ff621d83569ff72aac4794ff98b5214027fbc3a5185d3fd66208add16d63f627f9c77517c53fc62ee84c7096d3fbe378871c9fdb166c2e74feb861e219a7f4c43f087a33627f3c89106dd3f963be88b49fc70eac45b4fe1828e33427efc5bb0a2d3f763c188b29fb7026c04b86d49fb322f47e586870d0a33247ebcd8111cd3f566368c4f0d1a317a5b9cb730026003c0088a1a9fa70c645604fd1876222da7e7cdc102913f360c980a702da05227e5c8bd11ca23a420d8cc89f931f4c4724fc7839625344ce44bd806e163c25e8a0b800e282a6e0cdc1197d3f167e2839b07222ed27e2cbbb072a2f5a7e1cfc307120e545e94fc3976a0dfc5db43c1878218d27dfcfbf1f82317434e8c4c9f831a3c3498c4a9f7f31e462d868d18d535466a88c749f7b0a743e64fbb8bee12a43084fb98b3a169c2974fb79f2e12cc3084fb588520fec2384fb397761d946174f0585563c127d8c5b90b6633627d7c89714f93eb606c86069f573eac5db839f17313eae1c5838917293ea60d781629f4f31e432f8c6a9f4b015c03784cf0e453e8e17f8303040d3e8612887489f3f0aac3f887c89f3b1fc43e34f9b811e168c7ccc7d115e20ab27cbc03f007618427cac61f1c253e4e0e486d29b333bdc6cc4f91885e10ec5f84ef791ee3e1c77b4f8f9f0e30047068bfe9f1b20643d84f8b835e05826cccc0913d22fba3eecd9919221f7463f4f8981161af27c3c43b11ed3e162dd80430a2d3e0e35c85ab0d7a022c0d9884d0e7218427c0c5ab109a1aee04586be8d731aec04686b89eff022404286be9efb177437f88949ef738841ac4b4b96963dec311862917493dee61d8627173d2d2e63a8baf0c4a311259dcb4b16753de637d8740809b02740264f779eea2edc1c18b949eeb0e641c08b989b331f5c3f08c7c82d303242fa818d0bbe05a26a2cba301b22fda5a5cb4b189a18845d24d3f8dfe1c0400d4d3396c61a242f94b638bee06242f94b4f81ea0dba5a5c6190c4e2e825a3ca830c322a2a5a1c4ab09862caa59fc7e117c12cee63a8c570c362eba59bcbdf17b618645f44b33868a00ec01e8372965f00fc01e874896571f1c5788814964f07f41b64ac983ee2b22591cb9707562f4a58fc74d178d2c6e5fd83ab174d2c5e2ed854d0a8e18fc589c4d10be52c3e3c188b8961710a41c0847096132fcc19e833f14852c063c788b895e31f1c16887d095cb07241cc847895930b341104ac188520e0411a8355157f34bc2384ab999761bcc267854f0f8d2ade4978d329553244c5b14aa39262366254ec7551a7d2a6e4828df495271d346a2401b95f2006a545cae115352a2656c8a92950f2b445454a8596022a22541cae9150d29f657e8a8494e32c145414a5195ea29f2521cadd14e128e65668a50946b2b145214a3395e228e2517caed146928865648a32943f2b545174a1b95ca2882276c44509d927b65608a1e81232afc50d4039804e00e2017cab9005d007600e89ec809b009c0264049804e0122025c0270095011604a80310089004e009809080230044048400f801e) (q (ReplayFast.packedGroup 6 0x24005800d24064752904c98913ed480e004800d0016480c56a8ad923f62ba4568800d0016002430d920914361a347418b04a42b1e5c1da51ff916e22cc3c883b4a3f70024005800d2296475256ac00d001600248ff8a8522962b54004800b001a47fc54284131182483457e892b11d2196c51c8b0515a200b40148ae91fa228d42fb85d915c2186c34988c123860034005800906fa03649048a1b0c0628a451889dd06ae27ec8fd5213822e274c1ac5211846a137c79b520f926a1e5445d520d91362b32905c82d12d5110e22180d506ad48260168029240f19cc902c5db0bf147ee31a842702760faa4f5c94d13d52b56006800b001247a4004800b001a47fc5428b0515a228e48a58ae923f60df456a9203951648062ec8ecea3f70024005800d23fe2a144958fd115892b5656a843b0d2647ea8ffc00d001600248e551fd93ba0d628fdc61b238147e606f8602a3ef33341ac5061885a41826b4c8231ad147d63468e2ca3e711dc0b88470a3e30f541564e858d4a3a128f7c68d237547b649888e8a3d709242258372a3d329f444d8a38a3cf2a1c217833b143d479615487c8a3c706d40d783eca3c31a6c4fb51df8e821d1441f825680cb0194013802b050a0a2417a8334a3bb243c58251db876622da8ecc89d1509475e18c8b0aa3ab227c54251d389be391a8e8c139026a06940f24aed95da473e4508a38a39b14b48818530a397227c51c51c98fc2006a8e3c88d112607940d191bd0ca547162d18656a387224c76751c181b20d5c4ed89951c2546fe8938472a37b06a40f251bb924a38b28dcc7f90fee01ba8dbc605236b3a9439751b38006145a8d8c4b10b3614228d7c4e509ce330255ac8e711ca1c7c0c58ab4a35b105420b8edf00de15fc47251ab9d8219cc47488e5082a105c2bf806ea35322842668c84a34f055c32b51a58b9a14ba8d1c89f194546861f582cf07e1467e1fd8fd2a33b0bac0f88294962f230c2ed90450cd2432c3298b170cad459e33e88e511d20b748b3806f0af61b943778487233706a40f051678306061c8b3519996ee00440078a82a32f23d41148e9aa09b1be4826519594b221828c9c1ab01f1464637d86fd14a1463e1ab82ed06b1463612683a90509428649a90a09b4717d42fb818b1b45462e023852c8e2f1c5c38c85829f3322344488f98a313132489051878cfa1b928c2c011002600ea8c1c4cd212617ec449812b023e0dba8c0c6110b4e038a8bfc6290c3e315a8bec5a901c521de43b86eea2f7133c71c51798136025428c8b68a2ef1a8447951758d3a313a8b9c5cb0ddd45c605580caa2df222c8b6c92d11d145ae33e866918d13a1641184db1d0945a649b8fd0a2cf24a433e85fb0dde1ba42ce85771166148c2e85137885e44da8b2c2dd0839458e76485f70cf6458628e84a909a141162ed86690be91aa682290588a231444354515f895e1684280515d8d0623a28adc6e90dde16742e8513d871a44f28acce2512a1455e4798e0d103a321a8a3cfcb0d06451a8aac6b30d62417a8a9c031006a2cd4109826ca2a3026c04c8866887b10f48a7c82511e935de4048d769adf45046318af51add45360c086eea28345048a2c6f30fea00ac01687229c9339248a2514b805200b433e85fa9c93027c0518e490ddd452633e8ec8a28f3f2c82a84191db9451604f80a30dd9415645e90549adf22fc6b751438b5e1bba8a0c8bd0786106c551513f911617d2861c6f1218544f621791372277402c47b5139872a0e34618513787ea40a289ac6690bb6424a899c77d117142e61cc90b8a077189481d50cd867a43322dac5bb0c4a40fc2da86d50cca4412500c0251402258a898c399039211da897c22f0e5944b6255912b8ae21342894d0cb0bf142ce21790b2a15f1de48574d358f1e133469a8720a24f2564529512589ae1802891c4cd224317642f9511f8de21e8a860c5db0ce6424a4b2c8bd218107364b281cca23b15c432b4eb38bb2176c7df451b90621374759851aa23713342fb47e7862a1f9c43051198e9622e288bce9510c943fe68a8ec9015643fa88ac9bb0c113ec604d8fb0a227181c4db8a0ca22304d409b818103c9392e0778e4aa21f03344aa49e793ce291a886c42f20070fd4801510b902e206c3a186f91859442621788f6a20f1b548179105837e3362881c59b0ba544062dd9058a1ff176c76485f32196032c2548daf0ca201ac46190fd8b421542868d0d10c9d43ee3f6871ca1f31c8c87bcac90f9d43d62f490f3867e2252878c4d31c7d43be3ba86f10ffe1c7a86dc66121b543b621790eb87ea3da2874c5a70d79439e30b90e58b7638b40b986d4a1c71fd464950e18b6e1f6442f50df867a43763808894a1b7050c31a50d993f618ea86bc0430a2943568658656a1a71afc868c1af0cad26760e5896592ca26722b2c6d50aca1b42867c2550e914336127836ca19705ec05680caa19305ec2fc50c7879243164f089f0a077010c28b903b0a313f7e01b80311fbe2c92861c779029543063fa88eaa17f1fd439150bd930a292a022c0450a2d3fae4128fea887f10fc21e8cbea17716c426d8516a17310bc85a47698e961da43ae877317c22f8c8578bd8a16f15bc2e750b587f642ce0e4847296b72d6c0078013002228e2858c5a9109942be3788d04a15b17642fb50ab87464092854c0111441) (ReplayFast.packedGroup 6 0x247e54d8b8012362a7cfc0091f3d3c160048f04810f00240434f7f80123dfa7cec0091f39021600480848077002401d40898012022201ec00900793e5e0048f96807f002401f4b2f80122cba7dbc0091f6d2ade0048ab69dbf002476f40578012015a76ec0091db91fc600487f09b5b00246d64005801200124bfc00912fd2a8e0048aa29b0300246c04ce180123382683c0091a0d344e0048d1299c70024671406f801201ba66dc00919b533260048cc899bf002466f51cf831605fc1f64fd7830e032a599c57f09a12a0e8e780091fae2ccc4468893112200f401f808913da1ffc3fa8d771012006c528855123ce424c5458a430ba217d42f991e50192060438a864f0dce28d43a28a1b1506186c519868d0eae206480451e58012022459987f5101215444f68d771fae223444980851f2e17d40bd86570d81405634e88f29faf002459989ed1dbe202c8e74b33a3d22ccc33e8a830d0a405400d89ed1fae2a248f3892523ca2a2a8f3c00911263e5a8f2c00916661a1c042867d13da1a147eb81e515122a0c04490150ba619cc50d865b003600ec01f80390d1a479452191c30a5e1e6c5108319026228d40e4861b0da2294c4ac913123ce29c27ebc009111a24ac7eb51e580122ccc3398a1b0cfa2a0c346865b202a006c448803d007e27b430b85bb1c5a292c52689bb1d2a282451987450e921d2c3bb8785102e219c42f8a2f14421f5418c8a51151224ac7ec4b338012405400d888d1126224401d803f11ca23ac47f8b331512480450d91e9125229c48f28a83228a479c30a868f11f22a2c5568ab1137639c49178a430c2e4834300522f9126424c8e7d1cf145d483600488ff112200f401d803f0072137c2dd8a330daa1d140dc81c9116204dc51a52038ae2153a8f8c2cf23e1480644688e5240224a48f452018012021444688eb240247960048893010a02247cb86be9667002423f848908262cca80ac88d202a47944725201911a224c3298cfb23f705f40b051e7886a479a80ac00913da223480a8dad23cb249c8f450158012022434286730a9e286c4f68edf0cb64794541888d12fe2a244498891010a00ec01f802f012200741f98415059e287c3e78a5114e21af4489868f085e1854545898f155627844fd9014a3cb22348eec67d23ab24b447251c38be214a28c6c2cd055945160049144a17f42fc53e514b9182116a8a3c18503c5451640b881d165e28ca85fc899145d3b3e0048ecea0871a4c36746058c0a16443014ecf9262451a766c3a1088a3daa582c0d902292bf62ce85ce95f3231437c884323c92bd60d580fa95db1a747064ae98f02098a570c68d0c012b7607b80278d6e183a006c0cd06e9002e189821104d10026004800d0016009c5764ad981ee0dd2513c0cd144d2b5634e8602959b1a7447b4a398d1a180a033c92b116901963c2918c805b193c2d587c680570bdc19a4029874603bc4ef4027801a002c00491e9004e00a4032800d0016002400d914b23ba2ba2014c00d00160024013801b00ca2a144818b04804f009c032802d001a002c004802b21423b3456c87ff00510196016802b241a2bf456a806515f21ffc7664065801a0024005920d15fa2b845198ad5228a2bd4016802b10a2206451c87250fa62b3445a892b15b201940338a20959b00ac0168a390e4a1f4c56a914515ea0034004800b241a2bf45708a331032009c1d483a514422b64033c7590632019c4304a39a41a2bf45708ad5228a2bd40068009001628cc40c80270e961e443c78a2115ba2b341d28ad90632019c43385bb14712b36005920d15fa2b843c8878f15ba00340048a210e962b548a28af5146620645668ae90b7622dc4958ad90632019c4334acd925222da033c00b001200349068afd15c2019c2138ad5228a2bd4519881914ea11a45664e8f86020962570c02d0056410a033c02d0056019c390888f1d9d28e68a58ae880cf2b548a28af5001a00240058a33217e21449068afd004e470c033874b0f221e3c5108add147209641b68375075628d402191d5011a06cc07b81a50ba23a3c5708ae90c36137c2dd91b31c8d475600491d494732b640048add0e96009c8e1808b14720db41ba83ab23ab480407d4a39801600240068a39071a0c64013822923aa22dc1d58a35008609bc4d88d191bda2c128eac81912522ba458285bb1bda296443350bf95aa009c9068d6115f92b560058009001a2b468ea8a38959b23d458242ed85da0b942384ac58de642fa013c027159917062c485c080c70334114835a80532a144838b04804f2b5456c8ad10052009c006800b00120de49018ac523f62ba45828913086a48cc1ab80cd026206e491a8ab312b2018c4af922f143d48d6568920115c22b5456c8b0523f629145745233a4022b848fd8ae9160a2b5456c8ad12463275c5568a44a45f0034005800911824752916c319244f16ec433406395a247ec9018ac515aa2b641bc80630052009c1ab80cd244e04c215fc2bf08e1489e0dc81e5034e068c56a8ad915a20de48e1800d00160024239895f07e6489a915c2a907e1268e4d18214a4531cd444a522787d6287a912c30508b1488e45e8ce4a44310144838470a43f0abc1f7443386f210cc06f835699a3083c668521d8d4a136c300521b918223aa4afc3790852257a90cc81b11e9485e3c288b8a407))))) (q (q (q (ReplayFast.packedGroup 6 0x8a474a828320722d5a55ccd8316f6024c38a88b2813f024c6c18b7b00be018473d809f25ce4bac38a8813014724ac459409f9cf6360c5bd80a30142027c3c48935110d027e0498b931cf6387c25c8d8316f639245bb808100fe020c5c38d750b76027c5c1881b1c9e2e3c4958def258e22fc7a68fd116e62d5c5a9868f0ee2189447c84239ae2416204fd2db1c6e020402f8083013e2134211888d0f92080c4f683430559108e049850b0106020404f884d17262dfc5c3881d0eae038c7248b771aea01fc211888b11862dcc34788f3155a38944a892c116dd108e6c18b7b1c6e020c55c8894813f018428592db1b062dec73d8e370102017c04187770e3e439400a85df013e3a6444a8423055a230c40b854f0f95027e70f888d013e4b1e49588e48847177c71b8423112a22f45c750e59b062dec3bb8e1f00ba27b48728ec911720ec406544239c922ddc5c385bb1aea2e4c70f8e37010201fc04185df112a230c5b986bd0cbe4b645b786171536102c821409f8142027c040807f00be01744d581f9044227b41d7834308464b1a96dcd8316f6131c0494ab98bb62ae284ec8c111cd15ae347865f0d9d119e7248b770c461f4c9738b870b76247c42f8467115d024e04992e316dd024e28580930bfa15ac5bf8e371b062dec390909d21ca1c7497392eb010640b49728501002e12c496d52e59b062dec04080831096349a872ce37010600640fa85010e89396e5c38e4916ee2e4c6ba8e5aa13b39245bb8e371b062dec049871d25ce2e1c2dd92eb17061f4c5c5891f0eda2e4c72dc81b1cb64bb2583ce370106177c2ee850113da07d43a24abd95920fa22b5c0931b062dec7248b771c6e1c743e992e725d62e1c5c185bb0eae20648e98e2514f24b92049cd8316f61d2c9718b6f1ce62e2c3c487910eee2e1c5ab8b7f1726137c7248b770b76185c5838093157a243c349881d1996291c53a8a0d21ca1b54433885f0a2e143c1878319062a15ac021826119ae1cc484e8cf1032a2abc47d52ed8d263832975cd8316f61fd472852e9802a032a973cd8316f61ffc72852e59aea217a971ce1f22414b8634b882324bd40e63b89038a5bf0fec8eb52dd898e17e296dcd8316f6020c70f92db0bf2131c4f685011a194b6e6c18b7b00ba365c1d980caa5b33b240558d149cbf387c7248b770d161a4c5b78ec91172397c68a52d7886a48ca96ac1ff04ad4b4e263902ca5a31cc4967d1fd14c527ae49a8ffe881b27ac20652cd85561f22965c24506d94b264118866a58f116c24952c58bf617d42ee84d090ab0d6442a826ca5873f4406552c19c9238dc03f8083112a183446186bc8e0f1dac021839903920c642dd86d5149629344da8a111d2a09c482c87071be109064d48240a57f0b0c1648478a57b15b42b386d6a1371a5c84d52bb844e081a95cc68f11e54ade4608eb8a56b1f944a052b387021d4c11a872d2563298c4ee8dbe945728ac5564f6190363d8477e52af92261a3c4f452ad895e140a955c7ef11c94aa652386d49c93392472852a78d3a28225a1c4c716854a964268f00a3570eac45c4311862246aa951c7771169256e26f895b14194a862f388948d4f035c3538602a53f0e8477f529d8bd2057c4638652a5371dc44bdc043073225ea690c4b91a4116561a089ec8b17162c2ca885ea533206c7454e499c9224a473d52978a9a193a65ac77b19694a5618c8478a52710d46745291802e032a947c4b30a0514262598508a51b0b0c238528b84520a0a71bce371cf521263398848a513057c1f7528791220e841b750098c3a4022940ccf1155e2a6a934c3f3069538de71b9281170e223c70f85f3095a17d444480a3013e020403f808300c21bc437986f721262dfc2818b830aa227b45b58757103202b406280ab0cae2d4c3088b7316de4944345868d24d14a0694089271ca14a163ab8df2a507057c32b52819c3e223c4598e370e1a17ca93fc4ad09a149f63ab9250a4f712b4599527991422d6a93bcf2b04ad49d605a80b3112949ce44f8b5aa4e3226c5ad422b861e08ac13744418882209447d526f936e4872936c2290e8949ae09c813701560402934c6e716ed499e03e89af04794996197887ea4c71e5c1d488b4a4c31f543d8525f921223ca895ccbb225549765f78c1f203e305a92dcab312b211c2747c3711d1e0dba92cc4291616431686283c6a4af231415587cea4ab0d041a18a86a29f0b9c8a75253932e2ac2928c61f2011493e37b8722a49b16040c5806ea49705e40b15249907a1ac42d65247a48a23043418edd000a3f3e20a88e6833718ec319819b02de3f3a922c8c111d2239420b8004a487173437252418f0248fe1258742a47b2d7c008800f00262a1a91dce6f132206cc07c5239925e0cbc443523795862d444b352358e861d042788253007d47162ed91c51b5d28d65a980110026003c51a523386f20d528d8c531236214b2917c81917c9483662a8c0d189a308c4929002a4032ed45f18bd317ce2f5c5ea8bdf15830c644928ac0a3cb339c62851ab862e3362004c009235546b600491aca2ab00248aa5185801246126bbc0091aed46e600491b8a0ab002482a4fd980123f6255ac0091569368e0048da2a2cf00248b3508b8012422a84cc009213135ae0048d6aa0ef002483b505f8012417a777c0091ddd3e960048fa49f97) (ReplayFast.packedGroup 6 0x35da6b7c05d1add46e602e91b8a0ab017482a4fd980ba3f628a0c05d22812ad602e8ab49b4701746d1516780ba459a845c05d21153b0602e8ec0a0ef017483b4eef80ba3bba7d2c05d1f493f2e02e8fca9b1701746c54f9f80ba3e7a782c05d1e093e7602e8f9c80230174008400f80ba003a009c05d00252ade02e8ab69dbf017476f405780ba015a76ec05d1db91fc602e87f09d8701747614dad80ba36b2002c05d000925fe02e897e954701745514d8180ba3602670c05d19c1341e02e8d069a270174689404980ba0122025c05d0095342602e8d0880df01740374cdb80ba336a664c05d1991337e02e8cdea66331a45668ca29c470e9c711532f80ba19d4338806ea65b1a34504532b873a18844575329874e4092852c05d00264292702c5a70b563812993c8c30f8d4c9602e8edf10254c8e64e8435185d4c865fc823518dd4c7e21a83569dcf20743ab8ee6a63b1ba437685790ba14c6e7238cf306ad4c6645e8f46a62f1e0c293531580ba33243e450a980ba004c8544e7380ba0dc43a28e730e854c4e0bf9030922f4c4c48a891718e54c4e63a891919314c4605580f89e8b06d47a2530f89ba16c428b530d91221d147bc930b8606095a984c05d0cf619fc03753078c2e2822982c8fb2607389c39653018ce2195a97fc91125fb10d447d52fb8f9e1f1c17f82aca5f31f1c3e6870125ef0bf415652f59812243460d4d6b80ba24ac6b552f380ba1334849871d0e422d8c2c082db00dd4bc61d788b71ede24ac8d752ef94c2265430b869314114bb63498e86a5d708d43af872e9e1f0ebc49a8f0ea5cf137c30f8b771d4a181a972c5a1095e153a971c05d0a8e01bc33781510ca54b7e07a8374a5b7086c7d152c18116023c28092ad802e03ea818c1ab2061492627f85c524914a4e0c081e0a4af1f5c5f252418eea1d0a917c7790e8547c60c086e6a3d713cc30651d3904e2f9272fc7991cbd46be5f0889d17d50e2e1c58bd2a327102c4c749a7934e26828c8cbd90c3a2f6a2dbc5b70976143a375c1b50dd5463635886b316b546160798084a16f166485b517b88760d72876c0e50109439674a8860a17710bc5eb50b983823ec285ac2550e8542ce16c83e8a1331a4c5f650698ae615426f1c3791bc5417e4508c12a06f2f5c5ea83fb240140c60588160a0132f5c5e98b9717aa360e1c184291b053fc602e800f23093eee17e87d09f6f2f9c9178be29f431cac3a9874d17953e6e2cc856f0ba53dce076860e9eb709241b641e783ca079c0c0804702693cb60c384249d470ea41f881fd04b139ee02e80110026003c5424e7383623422735c0470511397e02382869cb70c0c2354e5381ee183a235c05d08d539461c1929288df189c2374e4f921e4bb25a7c33f169d211e02e817b00dd2116422808f108d392601b91ae9c8300d48184e378eb6402270fc81924f937be48990b89bab244c8594d83923a42d24cec09713392d0e2568b429aeb17747dd4d6995de40da237c39d08dd34ee48d92de9727243c6b44801900245ea5c7c5d921312e2e48990ec970f185c85d44bd894a12f25c1c5ab1f352dfe4478fb696f717747354b778eae474a5b7c83f24812dae37e8fa096cf1c0492b4b5f91863d6a5abc3a123d52d4e37a8ff0965f0bec8344b078b424ab257ac71124f52ae610191f0955307dc8c64a918162464a544c6f92321293e02e8011001e004c51949ed80ba004400780131511263669d898c935702c457a498d80ba003c0098011165d21265e6824d1915165602e898c88d7004482f40a184421c8a04fcf2d0c01024e1d58b0080bb360c5bd805d16d639cc5278b8a8107104c7b94081899a17e203fc43b06a9018605e8d6680bb0174728405f886a08d4919405d9b062dec02e8a911cf5017604f8b670126142c7248b7700fe020c5c38b9300ba222c0308b8b00be2dfc0718757103a393c5c788bf15521af45568e2512a218345b7406180ba2e4c7248b77170e16ec04f8b670c461db47298e4916ee2494040807f010622f445f8aa917062dcc5568aaf1562206c3478d7d1d2a39c4457886708d61b5202fc05d1b062dec04984c700c2027c2858e491c6e020403f80831c3e1ddc38f805f127622f445f884b0d7a349c3a1850103ea4b644f6405f80be018470f88ed1ca1017e02e809f1c92028446b893a80bb360c5bd8093098e018404f850b1c9238dc02f805d1ca2212447588e5127a16543bb871f135622540fc841d068627b24d5c5d9160d16565c98e4916ee2e1c2dd809309722dfc3ab881d0b2a17645b78617157116565c38b9316fe20743ab80830a16024c0718e49013e360c5bd80611ca2212447584c716ee16ec25c89ab15722dbc2ca8ec89573137c2878ccb1419165671b805f00ba184444a80ab0b2a10724d5cd8316f6024c263809f1c922ddc71b805f00ba18942fa8b53018a27b420e846786822252050cd831a9e2dea04ec1c11ba901865c3806117161db49758b830fa639245bb85bb013e2d9c5c98e5b10362dbc720846680c34bac040808310962e0c3e98e4916ee2e1c2dd80930a16360c5bd84c700c217645b785011cb6349c751406180be0184975881315722e4c4698b871b062dec04984c725d62e0c38a871b0fa639245bb809f16ce249471b80a1013a020403f8083112a26ac5ad8b5f1cbe0de44f48e2b155e)) (q (ReplayFast.packedGroup 6 0x31bc3498c50a85b327462a869318e550ae805913aa853328c62c8c9518ee32349778b76a84f315464e8c8919225084a12c8271d4d508e64e8c8912a63242a10cc8909be310aa0fc341118e2252a0ec25b040d506e63e895318f55066642941791422fb2a0ad415193a241463954159206246463c5413993a241c61754118bb622529f6d3ed193d503e62b869318e9503664c940b91362f9aa04c32905bd501e37e8894a7fb4cd49fe540591d62394209893ca8071a4c63654019236246461353ff912e2fa248bc9171936327c48f8c76a7fb4fe464f53fb9eae315a9fcc899190545169a790929513451440e881b151228ca9fbd2930dcd4fd66778354a7e7004c73d889d145d3e7603785471f394fc60d881ab07e14fbe1808458a7db226c5f547cd8cea3b223e5c7cd11121f2a9f5c89f17d94a5e09c8f6f00993e7e4628f9ea2bb230c2f3929699d717a46754aa392624574551528f911e1bc4308860f0b4e4a3a9f4c23310561cb29f3c6b30d624e660089398a2e724e48b953e58aee15f437753e3865e1e0414353e18bb647147628656a7bf19cc2ed908b11ca1fd46bb817d030e471432b8ec50bf14eb6378824727594f7637887410e921dec12b4d219d2a284c42f8d210a1d42e685c8476a7b71d243a386f10f494f66378877b0e853f860a18fe0a7af24841cd9028a6ff13dc9bf53d58602095a9e9c0e707794f4619f833d15054f3e378877925e54f360d7833b07e23d1416782aea7972ec464d8f8518ed4f2601e8374a78f0cf404253c58ee6385a9e1c86b0e3d4f0620d8d76a77f03bc1d18372a77b12b42f953bb84920dd29dcc5f716c6032a663c78709e2331a9dbc6d90be54ed698485f52706032a9d9c4fd007d4ec61d3804d02614e6e9cb939aa75f0ef41b84cb58de232d29d6c77b0e894eae37e8749107a20fc00853a9913232129d3c4fd0e914e9637786b10ba14e8e22283eaa7431744377539f9b0223b248ac91519394e7617b8882a73706d42d583052733003c0098a70a72f16ac0da830500210afe15f831304e14e5607a85e50c294e4e19482b0a723210c4208ff0a71f30d44908c9c910b221443e82d706614e362a692faa71713f427f800f007d2a2e009800f00222a2a872c7d721c94e2612a90770c29375e313876f1bae44ea2e0c5150b821462142c287050a0b4c19a538780de4e1626785f2a70701ac0c085d10dcd4e0637e86fb00754dfe3c38746a6fb166c28052e3a61217d26ebcdd7115d0c9e35792e2857720ec1938880842b07b417582bb04294dee4d686d291b307fc0fc82828667195c32781af0d7d0bce2c088d912560bcc24c8495030a0ec403782d107da0fa478881a3068619b40b142f38b02236416b806f02fe473c1f582f306820ccc3f782aea6f30ebc24a849706520614037520b905e482a9bbc78124714dd64138e36a6e709341b853719d9244840c3857f00dd4dbe064806ea6db176c4d3cdaf0c9e055c2a3806e842b08fc4d38214a6d70eac1d480489e7f231420a8f3ea6d31e6c9b3c3a91171466e377919b0dc94d966bb8715030e17ea9b0c8c1112944ee492913a9bab086c39043c18bb2176c9a78c570bbe177454588931116223c6ea8427085e10ec6118bf51b760e941b68fbf045207f40fa824504a62efc62883c126c2254c62987c9102e4d8e98188f292a7209c4a98deca6c31d2c3a9871f189d0f062ec85df0bba2a2c6ea843b17ea109c449842f18464d3c62b83a506da094c62882290bb636ec7df8c4d18962db45948adf0fa60f04629882711e62ab45558e2513f6299c6ed90db0f621ecc2c78535051e3fa21e0c5d90bbe17745458dd508762fd42138893085e308c9a78c57074a0db41298c510bb636ec7df8c4b078231649afc92b1fb10f063e98c4d08762fd42178c230cbe4d7c4798aab10a627ec1e088d0a6bf207462a90a126694d6e1e3920d85161f226eac5d926ba37542ec935b0bb60efc9a78c57117222dc49389291f7e23dc559895917b648349b18bbea2770c648984dd58bb22f6c2ec935b1846176c9a78c5722760fd41bb8927125231546268fbf11ee2acc4ac91371baa2efc1d98ba0a27717649a78c57116644ec3c49360a2770ddc2ec935b1846176c9a78c57111631549af8bf507520eac5df9167226e3efc89d535f8bb24d3c62b88b326b6308c9af93638f224d864508c4ea6bf31541fa8bbf1fa622849af8c50a6b717649a78c5711164d6c626893722d236e45ed889f18b225fc8b3535b8bb24d6c9aed35918b14d6e2ec85db18961a3c47b8aad13ae4d6c9a78c5712564d741d283af17b62fd45df88a123ca4d7e6a78c4e9ff31d0c7fc8744a6bb17649a78d7b18ad4d6e2ec934f18ae0ddc9ad8d7b18b14d6e2ec9359913e2f6a9abc2a700214d561458206a6a71d243a187790a014d4612982450f454d3e2ec889b17b54d36208840f00dd4d2e445888f0e46133c2f5934991d64d1e20b9345882a01ba9a1c8e911ca4d0620b8d76901f222c447880ea67f14d466c5247925a491a946c44506d920d647a8dc510690b16164928c857f0b1415f533d870208b46df533b82c601bc0d6841526730a7c1f45337912e2faa99ac89d2667227c5f0524d818a17d202ec05d2499491e02e9246a48b01749224ecf80ba3b3a004c05d001146b602e91aca2ab01748aa4d7780ba) (ReplayFast.packedGroup 6 0x49362ed94990ca544ae13e86550fba176c461808f060a0bf417b92f9197644ac2a380870a3a148c92685f5272602ac0638daf1a5a01bc35f94c70f36088c16f946b233624a4a3c546b926e51aaa63d48727e732044508be8a5f30c147de92f88cab4fcc32a88c70e1a176c9f083df11293ebe7d78a8494672a1c5428a7114a2006c5108a33120632bca62ce271a81512e9398a84a32b0c6448d88190fae4652973c8c719d652bc3275283801e168c879c8c70bd24a0a32ad0f30caa22fca254655a1e619549f9827d098e176c26684cf27da1e243bb94c508b6023c0438ec50ba2140ca5494c70d7e24dc97388b6a98f3b240558610a98b1ddc2ed844b1b76518ca4e949aa98732546028c8d203e2f3aa60d3eb1945497660a925d177152fe44f8e7aa97b175c2d649019202328c64f8909193542368468beca96f305440e8c18a06340c432851e597ea47945df544598e631bc6388bf9195e2f0a879c65527e61c3413e845308ae023ca228ec5296e22fc475865702fa43cc0b054bb8792306aa5bc65508ae09f4a2282f705fa4fcc38c84c7099e021c2fa9479818e52daa09d41328f2246c61a54b989be3b9aa5bc06f083e0b7aa59cca11926311462b8c8b1a82137c7138df6803f007c56154b1984630846158b77185d19560468ec50ca952b61fa83c8a7e709f42ed87dd295a231c9f0815f07a60f7c47594af0c9e52c422393f3296652dc7bf53f38d6a4fcaa58c5db295a231c13e93e102be52bc32783d311d60f7c3ee94b108b2021ca5bc4ad112952d641388fca963231c22794b129671ab49f954b18bb62254256948ea7f34fe485254af9d8a12ac04454ad8fba50cc45f93e129574e4c82854a98bb652643284b6b96d6327a8e9d1d317c5529e64a8c0517d631646468bb1104e52967ab94a39c5223f2a50cc0706fe2fb2a4fc9351abd527635a8013001e3e5aa4dc60f1d1a3fc407a84f9007d52669c985f4a92f523488447dd811a1f72a4ac4a90a01524e64a882719195006a008c2f123a31caa48c8c70cae057ca47cf971efd522e007801a995f08d466a4ca7994e300c1bc8c30994f329c657547f921631caa3ecc9d18f2247c65054778bce17a4044546b88fa1bbaa2fc17d206124064808ca112063262973c48325cd4e4e0569392a88f326c619892518ed51162f385e9010d4b9e24086ee856350546518c9b121e31da13ec2b10fba004413e88c7288a51fc97354458dee1c64a3e52e784fa231ca2393e0a587328c64d8911186509f615887dd00220bf4182859504fa1bdc38c8f0128bd48466238c95191a316464d8bb12586301248acc891796310c6008bad24223152480c90112294b0e06c92e696d7227c5f447dd836a06b46d7865111863b1213ec27d0e02230ca36427d85fa0c0404585db0562005425c874b1d8a2dac13e944528be0824a35879b0f2a17d49c993e1117e1f7447f88b7044e01a496180cb0756114a3eed4410d16109c47b8aad155e295c74a9477190650fc63f8bc528ea1f74430844b29130c6461454778e162274a3b5481927622daa35c08b002a176ca409488a8bf176c00a948928932224a2f54458bb651ac328427d96d60ac476282f7060a022c00c801509a201ac036857702c24f84328888928925204a2288ff11061e7c13e88b6a88b520434588bf084e1d2ca459445117e1aac113879704fa22dc49d92f11142227c641548da01637baa45c8bf2881521e44c889b17c12dae18294870a3a2daaa44c5f527264f82a43c6fd05623b140458019002a1344035806d289205849f094810f0a089aa42c7dd28ee320aa41c89d1945520645f93fca8ff1c04a36547d86820c04a3dc2a5040d51e64819412a8ef32543ea8c9aa8eb2f1463d8c7d17f63504a39ce27203d51c67e188aea8df23dc47a942d103a50baa36c30505fa1f22a24d4490cab06d40d686518ca2222c32a544980221654a2482fd28bf22341035449802a00442ca816105fa195c44982068563512415884cd011a176c00a945f238a51ae9c985f4a8c322fc9f6539382f60582158c08d2892023c22d84570bb6518437b8719099e514415893930d6a168c35685ab264e4fb4a31c78928d14e4e2ed939311863d929c9c5db011a023c22d86f70562115ca3193ff272636eca34d42928cf227ca32cbe317b62f7c5f68be717b24bbca2b5393867a1e8c9a8939307420dc4025811f0be932ae6558c4518ae185c63a5463811a023c22d903521ff43fc7465393867a1e8c9a883a1040e4e4c13f53ff8f124fb69f68e05913e4ffa158c33d011e023400a8b5f04a622541038e05056201a40b086510b4216947015461811a512400c801509a201ac0b091c528bf22fca19545d97be24145f6545b994632544a98c8ca8b3228463f545797c62f6c5f28b7717b151560ff8894a8a731bc60a8c2b17c643ac5d45321a6422f0aa28c8bf289f3604475544d8a3a1832a25c8eb08fe2392a24c8c70682176c67b88c7238a511e1e988eb2865511647b8aad1c4a4cd46238c59192a37e4646544398fa313c63d8df91879510699a8ca2a7f3225c9fc5433a66a50ca84fd09f192550fe63e882718f550f67e288aea7534ea4650543b994250e644d8beca853311ca148c9aa86f313c63d8b77187950d644e8c7ea867320c4508beaa863328c62c869318ed500ea018c4ea85f))) (q (q (ReplayFast.packedGroup 6 0x556460b55679936323462c8c4729ee52e2ab2d2930dd102c6058803aa4af495c5f355638d3629fa83dd07b183d558660a842f185555760d9955caabf10d4604540fa81e3282aaec1ab0ca1556ea9488f2aab3383460c5557913e33145e9402d918600b2aaac0c90be900b62a5802c86470c8c16f54cba6ae532aaa9cc110d263032aa8cbed072230d2838d071185d542ea859392a8bf1aaca2f4eaf82fa3aba086c5db0219517e2f0865328be184aaa7c5e111860234a8586b70ca55536aa588c30d5e542c32951cb867a0cfc8e5554b9186152c356864ea9973c0472d94cb1099552663789511875551e6288e13175155166298e131755550e6218bad18025084774554190ce0b0c42f553f98564a545e3553d880a30227a5c17d1e9554ee1db812eaa732fcc5048bfcaa6f224c12783749fb73f6c5ba553582620eeaa99cc2f08523002a44d4891789392611d80dd1c9154c64729451127954be055803a855b230ca9685472a2a3c0414e82acaa5b1f1c17f87ceaa570dfc1cb8b98aa5354a440e8c011f0e3062a94cc151f0e2ff2a93c243040d543610c8206aa17022c426950aa49b230c327854b0bea4934a86952581162132a91c15b01094f1e19f93c6aa431aac746551f913a2feaa8ec89f17bd44ae89593e12a0217d2a8dc5a51d895466604843517dd545e30880ab1f2d545638093571e01544e38082a10f9d542e0a8815b2a1601ba959d2b324794f4e1ba836d27a600ea156c06f055a031c04355118c22225407a87010075543e32795010cad54364618653249a211c056950ba0c60212a84ced911d5541e6298c7129ba263aa82c36f06da00ec1278ff0aa0722fc9f090512a0306bc9c954ff9c4e23f2a7ecba10c3a2e7aa7dc25506e953e635a86b70c222d3c7f890cd1f2d53de60e843b180953d629186e4a9e730746468c95180a209c66254f18ca21b9c0d194a8a9df304c2178c28a9db30742178c32a9bb305c2178c2ca257193c926808d1d8928ce2148c2882c30584263912a86cf0d9c40e881b190d0d9e6448827192109f635685ac82c353740b0827d0afa53ac519912b0e1a1ddc1b3932e946709f42be94dd29d6058446384270e9644ac38687770f22176c3398eb9112a0d0c1a08a32a8f3176c74694790c2153ae3c4879509a153a617e82f705bd487e227833b243d539e5fd837f17c1539615187cea9c71e343cc84d0a9b7314c3498c70a8f31ad47f84655836a1952a25c89506860d047cb539d91221c049ce47dd98b22fac6028f5717610d9e463946d05463c043e7854b1099058613e842722561c341b388c328da0584a6e87890eee1e3c33485f10ce64cbc15887dd08b611547b1889f29b53d8e5f68be717c62f64a5c8bda8fbb176c461946d28f222547b187dd067e512a0b0c8c3003205845c181b5002540de81b8bea82c3179c46180170a9a05821b3d12b098e0d9aa6fd4df29c231cc4888c26a9c3243c4898c2ea9bf31e464e892518694ffe4868909185d19be337806e86cf4ffc13e86410c7a44ac3868669099a17c433994dd0eee518c0da86b5112a140c30883671b56114c1d88fd1090a4a5aa6ed4d304f94b0ea0992c2a9b7311c62c8c8d193652e465154d98b2a1d229ffd12b04fa19a433993ff29a61ddc15884cd0bb6109ca31860d09a6535c6238c8d19363b9c65154d7a7d6227ca6acbe717c63b9c5ec4d0b811a342aa69c67327d94ffe13e867327fe44aaa68cc0d01b22e6aa67d45717cd533664a8c4718b232345bb8c9a8903120424186eca997081c04354c9a4e639ea6ebc39d1bad527699a8e7aa8f3230c86f94789ec7230c15080110e023d8aa3cc1b1035a021419f80ba95830fd456043ff87fe0fec5eb539d817602129cdc01700320d12941c305273944ae13e911d8ce650ca71ace3518ee244c6194e35920e24146134d0b811e116a560cc1d18ee30146198c8d19362b045e747dd867a0cfc044416182c2196232ac08d035a3b1432c44e992563f420b0c17f035a058213ec27d0caa230c2748e350e1a51b47b284c70bb61f7488e92830112342c3c48777109a3c041ee8e98a23b176c4618daf07be3a627b2c965082a105c1e8806f0ae21f3a71ac4e90caa230c2ed8e3511d6105420b83d3223a01ba71ac7dd09d244ac71a92830caa09f43a58f65097e47668ec8a2e9ecb1f74941868b0bb6230c213912d1eca195c40b85ab27360f8400987cf14861be452788fd155a38944a88f97151538d62ed84e90caa230c13e830505fa51b471a8f651122057c2a383ef0bea031c037946b882a50ca97bc89f17cd44ae3ee84e90caa230c13e915d19d636bc0438a2f01120f4c475889d1cf53ebe3ca878310993d9646193270f96223c1f086569c6b0c1465d808689d31954461912b0e1a51b43ee84cf28d644ac263827d0fba1954461870d28da13a45c1800f2895342e0078fae89d3176c461946d084e36bc3278f65027605842a58a1f00d205f497b88eb1e022a1440b8a7116b613a44f08aab1a1629f43c48e34a8d7514422b53f98bc252727b2c8c30bd23d9400752f9835a02142f48652a257195446187dd22564be447588e508fe115a97cd12b0caa1f742ed88c3249a4be4007949923894be6895827d0caa1f7422d84570bb64be425f949d01123dfc6dd93f8a5f3230c896865702c201ac034927f25f5) (ReplayFast.packedGroup 6 0x535e44e8c6ca7ef51645f352ed821a50ca8e3d52f1d1d043692c87050e1a1e243bb87910f1e013408688bf0bb619cc9ef88eb099e225496388ff116224a41f985f5226e061c057802d00de471c54180cb2a1604dc19e90631b260334900827d102e1a2c8188bb9182a30646048bef046a4bfc21a90379c5248ca818cf911df22ab455989d712b22b048bd8de320624102560cac1180140c611a8de317752b065db900317e109f660f8c8f193a2f4461a8fd3180d043692c878f0f2201343bb87890e321c3425c874b0bb604342f8932f0cd20ac413e8ac129820ab46e6903107623f4409c8135091a12440e980e905be3e5c14c82a128f20d9c269864a9b9b30746468c9b179e2fac60294f7046a2074662837b1b9940c6a468dcf913e2f9c5f18bb5172e2f4c11a881d070e10ec6e68cc4855b0ac4a60956726b2227c1568bd90c2e2f7a560c7890cd2176c3c787910eee1d2c8e588c30c82518c7c58e8d09a653041b3864b18ee32346238c9b179e2ec439585bb0c4a298434d90588c97227c5ec8be717c62f7c5f28dcf1da909f63c486690f221ddc13e903715820d7644f8c1c84fb19a43c482b10bb61e3c3bb91cb11861904a318e8d09a6530413e8c8d188e326ca768ee684fb5234a6b889f2175043626785db24b21e3c3c887770f121c340b0874b021a09f42fa913725da0d74325959527ee0ac4a8280c920621a2ca6083672b0a53caa82d0cb2b2e19429fbc6ab29e10d762ed85f5017a1e3c3c887770f121d2ca31893722d2432c1ae93f70d162454a828903242154161ae83672afa53ca9fbc6510dca166476252ed911a1e3c3bb8dbb074a518c1b78b4f204a192c07b90cb0ca21ad4a8242ada6b2227c5ec8be717c64bb45ef427d8bb6230c8e5802d0ba217d405e950b1b5e1a2c15688ff05621bbc35581df06ba24544818c8d188e2f3c62c8beb180a09f45d84915988631545f38bad0c3e24521aed3f718b50ab646185db005a542c6d7868b0a060ab4aa786112a2e0334a8a88172b0a32345e78ca3180a53dc11a88f31c520d72ac2d3eb11e62ab4712889f17c655365da8e2f17a50ab646185db005a542c6d7868b017a013415686bf035206ccaa683b1026d5536ac2959918ee32346238c592a9a328aaccd58526b2227c9fb8bd917c62f7caa6c6171d0d0ab646185db005a542c6d7868b017a174449b954d0dde07740ef80cb001e0ab440b957d191a311c5e78c5919462fac60294f71762137c1bd8e80aafb4d649fb88f3155a227c5ec915917c54fde6478bd118922fb46038bb304fb08d4021837b01b2187c909410d899e49643c787910eee1e2438c870d0e964b0c086827d27ee55a6a798ca2a7ef523444f83ff17ce2f8c5da8bd71fa62f4a89bc5db2a1e4f847628fb7811a4e4a13ed2590e1a1e243bb87910bb64b0c8e5888d0e321e3c267810d083e05842fa93f7219609f4ab4893b116e0ddc32586510d163edc60e8c9b179e328c6198beb22ae402c89b4fb79f6e523644f8bd49f6f227c5f68bb517ae2f7c5cb8fb7291a23ca325cb070c963a32ab4c07b01ee55a213ec70d0f121ddc2ed91cb108a1e3ca31850504f94fde06480c5075653f4037803d219a07f4abe427d8bb617d444684cf0f1e1e2486593f72b2a194413e86af25261bbc458836f015654129fbcec50c9602342cc93f6821b176c461802d0a06472c0868ec92a9e54843088895127636ac8cfc121116d04362ed92c31186472c016841f0e9617d4a858daf0d160434057834504063c0440b884d05f20b7c03780c9233e323464d8bcf194630cc60282351eea38aa8cfd359233e366455689d72b32302c8ac8c14ab33227c5f18bb517ae3b4c5e94ac1913e2b028e5c895067a0cfc8e58a84ab2f1adc35a93110a061842acac5d1011a1674a545593985a2ffc6438fd317913956461952d005a39528cfcc1f191e32745e88c35233e301aac8c70d1129563e45883ab233540c6818860eab1b417c5ea558b98f656264508be2ab0f07e444a5585988631cc62a8be70c2e2452ac1cc41195e2ef2abec33705bd511e615842917f95006a00944695832b046195259a9a64962981c23526063312a9ec9592005464e63a8cab18ae464c82154b9903a3a2a769c2351da552ae1ff953d17a9496692c93ed117e176c9f095030c9e3b1404694aaa8bf402c7455259a98e4fb4386945f0eea1deca5c8bcd193255f46508c1b117e23ac1f988e511fe30c418c85db27a2496460154b9a8be531c3bd877527da22fc472870d297224f4abec4cf28a152e645f88eb07e6239447f89310bb650ec9e8889b17ce2f545eb8bb517a60c6492cd1d724b227bc14584691e02205c77c53d1a7a22252a2fd4c727da22fc47288eb099a23fc386957d0f1a176c267802d1b02140c49e945f2b06306c6228c8b194232646188c57085e52e2ac1c5db117e23944758d81127a00b4281945f11fe50e4ac0889b17ae10bc7b1558191362f52abfd10920e223caabec8bf11ca23ac26687190e1a1e8c4378f01059e3e940c39050aaf72a34234889b2af32fb4abbcbd522122f5aa79d4c31c4e53caabac37b17d153f61b6812106e945fea7e917f0c4230daab9cc0b085e3082ab7c8f72ade5372ab8c46b1fe20dcaab7c8272ac155b6307956b8b4e140aab4c6ab29523b142d08e8caab3227c5f14f8f9f1e)) (q (ReplayFast.packedGroup 6 0x152c8fd91a124ce0fb26e3cc33191a32546e38c04ab4300fc01d8612ab3b19648fd91a1068652baacbcc71124a30b2a3cc2cf0f9d4ffe6478bd1192e30d46038c1f195e33cc7694f7f979632246008235284518f67bf86ab0082190c320863d02c24cbca3c84bf27fe0432a3cc0410ce63dfca3c9432ab0b50d464d556fa5ee326aa3cc041265e1ad4a5886430c8218f40b087772b22131c071810d28f247ec1a180869eff01043398f7f2865535e24c88b109253dfea6b80410c8619040b084c7265e04348fd91a106863dfaa6bc6690081534e02094b10f124472a65d4d718ed52ce6058bbd187e2fcc7698c20a8fb51f4a3fc90928fd33e620a8cf8a963534c02053ffa3f646841a1948ea3f70d0414f83f08083010400b85e7095612b49ff88bf11d6195c868889507ae47eaa3cc6b728f152462d5884aa8f752c461653ff898e50ca191d34d064601ba9c7c8c304854d1671a8ca318f2247461a5339913a30a2326c8f3104e1932519ca3318254a96ab788f2a40343cc6508c99122230c2879d3ff271d3a5e74b8ca11862244c63a4e979d2e24344858c269d2f31e44918c3499f723ac261934495a323dc3268e0d2a090c8e14d8322934f300c21a8c308f3b16742d588828c9b30b44f48bfe8487179c868802d2a5a004a020c10d118e176c121804111fe23943268ceb0c9e56842b894eb05621e74a7a92e71d8a44b41a09407053e023c38c89a68f3b0434151857129d6231c0b092c3254a103c78a464d821a231c2ed804111fe23943ce905321e62b441a095912865010612185db021a231c32692010082193c32992e72b4233ec76283d9280e105416c808f2866269e38687912671010690083f30c9a090c2ed810d118e05843a5868b20a643cc32b90d102ae0f5c1ec89a71ee2105447288b1124e24a444a9591237a523ca038201108a0db402086b500220c1c18483390f363a5ca0c541d9142321274bce9706ce23cc5578ab31d2a2564a0e8f2510ce1f5461e85bb18d950765f38c012a0a30bc1bc84709d2f325c638901d19220d9c74b88f280831054037874b097241442648fd728ca49ac020941d1142313c61e8c8528864bbc636541d9912323c6378c51187e53e42dd86171b66283428c53a9a5de25424d3c10d118e176c12192010c9a414c32b83d7134e0f64a19868b0e961c3438c8777040e08a49d4889f28b54ea65f68be312a62f9299cceb92839480632685db021a231c0b088eb24024b9cad083412671480646389a706820fa48f4c2051129269e82990f315a1193612185db021a231c32691e919d6193c32989a72b0a33ec0ae83d905b215c4a75854b021a4a94380920129954a962b894eb0a96021c7d78f010e1a47628f4c64d0486176c08688c702c247a43ce8417082a239403789290ae252423ced2a50c9a058408691e927521e749d48161021a47a412185db118e168c758912d0f06499c44a53a982c204348f482430bb61c343bb802d24ce3a62952c64d0486176c08688c70f121e54896865707b21f2c43780092549193612185db021a231c0b08f15275223ac3268ceb0c9e269c04380890546117c7d7c84d1f5e1ddc896546b87c61f3a326c161021a231c78a946b0f3a231c32683eb06864762a35d3a902c204344638f150486176c3868777005a395432683eb07da0d0c154808529914ea608688c711d64a96121887b8f1250ca3ced0f323b1090e9528161021a090c3ce91e90bb621ea8f4c8c716ce19343d0487b90f647a4758c891118e19347584f1586823c52952c10d118e23ac9f6526786860f5404392a490f742fc2b8887aa17f231c32b83d90f9d21ee9a393ec8f430d04a3d479d848656149f64243821a231c12188ff11ca568a2c2c3311105090e3ce90bf2b3a07acacb85db021a231c0b0874b28d61a2c829865721a2568c3d0825f0f3223ac4bf91ad07b221bc43d82430022161435a93a9290e2d145c48c931862322ca598437087210d493389528487090c18347a1ab46043446385db28d6414c32b8157217e565c3d095a711d5568eacb9432a8d70434ace83412b2e176c463816128d51e76acb810d118e50cc475810d118e176c0b090bf2b2e5674ad190530cae055c3ce94332b4f1054264806eab4b0d9c47955a38682231ca35d46b2b43231c32786530ae2055c037559f97fe10d4616559d8bb60434973905323d343cc8f450bf821a231c0b090bf16be2be4ace8341055600440ae83f0ab3b42fc37c85db021a47a44638343112956162ed810d118e56144d3541f8682501a85fd5970bb6043446393e102be507c85f4f259c1a206c792559b8b4e16ac3a4541f8dfa507aa35c29f28d60fa2accc34124031bf490082510021565e08688c727c2133c0ab806f27da561620a88eaaafb0a7c103556791422f92aa7c8a1145d542e6448903191d54169918c00a9f330ac21a8bfca5db224c44792eca52b32446169295179151ee15583f0a8eb2fec614843528e94bb6008824324014966008824f240149365568e2529994806a3d8010a2574c9c831d52d109904360b09259021a4bb445f867311ca23ac47f88b1124e24a449583f31db2458426885db20a244ac3cd87832a1e061c92685a300de1a2c831827d2402417c7c8957f11422acc63f8bc52a7a30a2831d4f91f021afc83193c703663a3a35dc08f0d75) (q (ReplayFast.packedGroup 6 0x4f7e45f93de90031bc4400514192624502757c3d71d5d492e0d1924aa40712ac901405d85ba0172b49ccd7128232fcb49893e9cd70eb47355697812e026423c50818fea4202b4ac69503821b42b49c821046f08dc3965691903e32fab47c23b0e595a363498f16ab571fb4ad5568b987630845ec8b8b173d5a262178e8b133e52b29ffcc8f27fe1d645e85547aa8e2ff2aebc60f2bae1832ae5cc9d19120d9cae55687910e3d7c2e756859846244c626568397be2f5c4898becad03597c5f3567fa1d634bc7ab567d9c523ff2b3dc1c913f159e6b3c875f0eae2f2ab3ccc430eb22ef2b3bcbf91da62f0a783cc5118aa2efc3ac8f06aceb227c5cb5673876622eab38d66907062e5ab37d52d15521f3ab36cb8b2016263ab35cd2f1bcd3ffe49b8ffe9bcf0e0c6f3566986f20df45ce5667876622e2b32c75f17890ab615688bf0bb619cc2fa8daf0be605ec0208cc9226d598e614892518d9598663789251855597e5eb892517bd597662788a117b5593e5f087d517c956565f08bb51dfa2f5a665cccb14ea219aab4d00b1715479618c87d51e493d863ea8f60a39755646464f8bab2a53c2783c63d19e6479255fc37b07262e622c8cabf24650ab6ae294330f221e3c086964f0e960ab42f0819f1a2a3a3478382b10bee134c46180ab27723e2cab493eb06ce192a156d5c528661e3c086964f0bb6067ca3182ad11861bcc2c891ca833310a40cc565b86020972b2ccc9b103a328ab2bcc7f103a3212a92c08d2a4959561b38819192d3dfea168f7ea9170044a4555cb99222f2c60094732b9546ce8d9872aab53003cad451fd81b247f21adcee901b20e1c1ad8a30aca707d401e49d189be2742783c5e11e0e183ab28c4df0c2e3a9ab27c87b2b89593663d964b913a3232b24c01701f13c1e3068b071e0d591e8e98beca87f50fc6425313901219dc4724f078c9e4c4c32c4ce187f6384478388d08c8b338432287fd2a2529965328a74ac8b202c10e8722ac87321c6168bff1da62f22b20cd7711d61c8cb1fc2d9083958f66298ce9175558ee63881c9175558e6628881918a958de1ce8b96ac6b05f403756338a8e1f1ab18cc2f07ea2f9a2c8c5db0b221fe482d962f859a334a2c8c54d22ba16449c6562d8cea4cbc8dc905b059a3c02b15c54b15e158a62a58b2aac4f069c0d88136a393003c00891c9145d58961948492ac43588464555ab8de656aab11caa90e4558867698c02abdf2df4af78b68ac3f44b432755a98022004c51746438c8656a224dc3ad0935090e37f854d04855876074803a9ddf020c777561baa1e4812b0ccaad13ae39424fcc9f91a81585e6648679117e585666f88e8ab9317d4ae490cb27c1584e7cd85d30b3e1f1ab08cbdf0c4e2e5a1cbcbd5072e2e6ab07ce271525583621b8fb0ac17151c9a3560981924112b03cc2b07222f8ab02ca6724c1580e1bf8356ac030aac10354b9993630cca5c8c1cabff227462c4ec39d862392abec3412af957f61a083eeabf70bf41f5435b93ba0d6a14dc29b07d157e645f86731b5a4aac47280051d8605f49f09204abef201c20c88ecabeb0a2c3da4d7981de35e28ccc013233157ce45f8ce10c7e190caf8c4150546539444883eea5970cf496555ef813602545b684df0a2d57b619d8445269a5772af5c1d52725545638095ab2a2a00429c6c8c300321bfc9c6551590765452af4c3ad03be1272af3c6ff0a9a2bc2af0c54716cd4db6461936ca4d323cc6a59268944b2894af055d9846a4b3aae2d5d92b8a4fca782c70106823c12675c34319d5579641884e70e55578e22384492149578665f85bf03821b4a9b6d32f26d942a600790a8abbb230c1f583e902ae5772aefc23310661cb2aeec2a300dd1cbe01b80350e5d576e2a38582abb35714a435269917e19cc90288eb017a49a28cbc92d11d92a960668118953f209c4468aa5153e389423491970e59575e07a84ef007d4396745831921ca2abaaeacc15104e305aae9cc9118e2407442f55d19c4a573e44d94ceab7b226cade8bb4833352b46f18199014e33baae6ce271c5d4f5e6008bb727ae2fc2ae5cc19198a3002ae4c5db0be5571e5358aaeab8b4fb4ae1c10d2b83176c33985f292bb1ffc33691d48b2319640bf91b881cf039c01d458b8b16164453c8e251bed01164ae8044ab472f641bf8bf2833f176cad14197833e065aadfc0bf1c8156f61ca839f172d065e0cb8118821b1c5408655bba69a4e8aadcc8f711e6541440e94f8ab6f0d9c47a53a386764e8a4d3c9a7194156d69978daeab67311c26f8c58ab632b2478054db882a3382a17c451089e0042958c2352562407a6d9c4691b6650bc6a094daab5f19cc475528986864a22895c5e70a9a12dc99385a9225556b664a8e47193533ae0af95a919d55676564959d0441429600790a4a4ab0044009800f15161874521466f86764952335c66b0cdd42ce8598220ab57152c41c9326ab4719a42f95395a72a568aad4d1a1265d569e5e18c71203e2fe2ad1d4b10c29568616c8424ab3b0b641f654b18dea1bdc01d4041821a52c40208777223954ee2f3801302ba1962a69cf9120f5499e026953a8c7b2efc6288e2f17e9058644f8be4821b010488e94b1008219a4a698673265e176c31e81610e1a1e3c263810d24ce231cace815f28d256841a09590a4cf231ca7282a30c8e) (ReplayFast.packedGroup 6 0x4bf64e692fcaea71d1472d8740aea316942d08740ae8b1d0c2d48744a6835d149a0871cace724cc3cb96729eb70ea47ad5735ae6a2ec2ba7c89d2dc55d363ac8e10ae5f4b0c6468ca3193630cc5e78c05192a5cbc7138caeae9704743735749991e327461a8c0717da2f442028319046a164202fcc8d1946326c602805f179e59644ec8759046a33c43965747adba585aba2c721205a2b24ba25665846a207483f4d579aae599461e5567aace31f2ba2c34107d15996b328c7aae832d6c85489ed0026293cba0923cae8749e4ad4488785aa221aba0d2b114a15cfe16d8224ae7b03645ce573b803240b2b9cc3b103be49aab9bc6f3054646e43e754db9252536ab9ac89d174d5cce3ab94c4a793119c19d8eb90dea52c49e457318e420b6c38e572f86ce2a82b96d53b02ba33ac3d08084aa77022c046953aae570ecc7b7481580d601a440a5729991a2f3c602823528b52bce5798b3d17023362b93caeb166a2de466c42f392560bcc041572581de0eacb749024aae3115cab85677982259dc61357238f2e599ab90c89106e9119e37b8466abf757ec1f7405f991a2fac6198bcf00be3012ad3cc6f17861d7cad3571f81ee3fc2789cf9701f23c4ab8ecc8d18ee2ec46198c05192a07241c1843513f143761a090dcae371934a7c88f6ade31784306860f160e5bc2b8ccb97113e2ec2b8bd647113e524ab8acc052e27227c5e957118a5e14b42bb85d2aabf0d5c7fe955eaa5354a477b951911f558eeb1d8c2cae1f302c9168bb8ae1b11ac1425679acf232245e38771187d5c2e21a907eae130ea478650698cb241a4329563b98e258ec80e86d4ae070d9c63d8c2918fe2fec61e84350eae5c0a7d0c3672dc22ab45578e251d2a3e846158efd9dfa321ab83cc2b12a630b2b82cc71192231045d5870717914fe635a86b700224fe27adc33b089e3d6aa62d4c51bed5c0e63d8c7d1dca37da77ecc89178e1f5477e570186f20e045da56ff91422f4a771c9d71dc55bf64758583268d5beeb278be6adf30de41ab56f797f62ffc3ea8c00adeb087c39256e1adc253e4b708f172b3d5bce10f871eade32a4432c56ef85b2089ab76c2db044d5bae17c8286ac2f0b742124d3181de34c2a6dd61729b55ba62ca8370abe700ec01e83709cdb231c2f0834106863e5c2a68e6d199223748d34e6da6e257cc73656e7990a595c54d5379a6f20bcaa3bc54b28ee195ab72c3b116014a56616963b25295b8e63d8c7f190a2f143ac9474adc30d9c47d56dfa68a23cab6ec06b00d2204ab6dc3191e495b6639180410e3d5b5e14a905ca44f1d5c9135127a24e1b5a022ca13008a25bab6ad1a1055d5b362dd96ccada716ec69056d186760db2b67cc050126311a97ec69325f95b361888866ad971a4c61a56c99892024c603560d89ca1caa7c2c4df1f094c4e3c490fa90bb24941c781c90daa217423c84770802100c845c4392c192a968459313268d0b9e0e48aa4832b0b9c42d8cbf032a1b52b63c1c50da15b0e5568a7914965b0c36a56c583821b52b61c8fb08c6219a703c33b1c0d5b0621a837927e946de01b8033006a46daa6dc8c711ca536c47356bf8f36599aa9dc54d2a755af62a687d09d470cec1b78ea306e95aee1b7837507520962724c37913ae26ec219923306ae392430056b991ee23cc21388171e094a8637f92a0ad6f57fc62756b5aa3e301287dc6f321f55ace06c8f7aad632564b57d13b172d5ab65dd8caf17e15aae7098e211bcd5aa63a68efd14b238ba853ca2d0972429ab53c8c30cda24a43fa88e49e630ebc79856a5990a1fd464b56a398b6240c62a56a19c423d5a907c3b1241d290e00780130022290ab4fc3b31e195a16b428c5aad3b39c4790569b8af6174ab4ccfb10da9595645f8aa2abe310bc650520d902e483252fc5c914bd33863bb8ce0a1cb206c8724f658fea3d9299dc01526751c1e3128706a2cf24a48b354f18ce653c29fcc6b727f1375e48f8dd6a70706d49c142f385e63dc2886c9112219563e3fe95f0a8c71d444a84ceb918e33aa657c759195d4e7637f939ca71f2144b2a53718a9a4e3a96fc05d26e1367619f92de9b174f7c6c54aa392622a8c6ce8d80a7eb0d5c06f80dd27e916d648c85b499c31e3ca31491b92363382872c91b21c916461bc859093a3185c4e85497920a525aa81c3a52b1d3d964628f64a6774cec0b3540591825012383c9250e0d33ee4608cfaa5630e349584faf8b4a3ebaa78d5032b81526e2ec949aa79b19a4a78538381164f3294bc1892705238e580929685e7238c1795039921e40e28e4c013239157c645e95f0ac5b1bccb1646438c82190aaefc7532bbd54ee463953aa26f17c489b52f9836a4be29cec88f2739496619e9258a6cb238c9b24f9d91863e729d8d3b102650c9e46183268b6f1d8c2db530d80324c322b5c9050ad5002645f8008ac57230cb154645917a1912b2ac7272ca94e3e37f938ea9cb2314a725395911e4e5267cc8c119f14dc616e9370a55722f49554e038dfa380a8f5c5d923d548be378922ea64b160499252db8dee4b6a996c61726594c062ed9300a62b22f498a51ad918246b26b7c9311add41de12a90769f3f1c047cf54d3877e534ab38c45d2ce157de49795f6ac8b1bdcb225313917e4c4a4aec8bf12b94a2646392889e2b231478a47a1918a1e828bfc8a522fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42f436a423f847e26a44d7894300fa1a442708600a33b224c6b250f3913e2f72777c1ff111a224c44897450e86210c3dc90d10021371e4969242948322fc89b4a018ce619f4607868f1821270eb17938c92035f5c89045638de2225209fc13f1202158c6508c99121e244463a83851861158e09f890121e60e14a3e413f827e531c2b18c9f2caa19cc45f95c120a253c49f0940502f635da2b1d40b027e158c1c293ec8ac74fb42ed94c72872226c2b1876d0bfe32c22b1c68b0c56270c1b395a5155e2ac474a8e710ac643045ec4563a2a22f94565856317bd270e2ed868b0c562f945658b5917be42347068aaf15623a5473885ff0ac7188c2dd8e4510be1b540b985628bff4f3c5ec45638fb21f6c520453b8ac628021c2c9310cda3bba09fd833027e0e1464f8c99191614ec3ab9773188914ee3458ca12dc22ab471289d71926322c61889a718062e2457d94c50a761aac62b95e509ca5b045f44385827e60cc3458385193a326cb708aad1c4a226c8ce853a870b04fcc1989c3194632546028c33191a371c21a83850eaa2ab4a628a9d13ae134c98f85db019a17fc3088c58aee744d429d49c38d1614ec355889b13865b845568e25233b1aac89a94ce9387323c62d938f1c6e44d4624453b927a4f7a09fd8330d1618ac652948715f62d145c48c931942300c64c89a71862320464588190faa5b84a6293051e4a5dcc5558aaf04760c5c2c784a513c2299c74a8d0f10be156c29d8a1d13860a5c02d919d027e0fe477d5833b06e4fb22c4d1f310ce1624c195837a98e1bc445f85db27be19cc49e93b729e2133c9f097d702ae341aa45c013291507360c8816d039960d610f8d1294a3004c007801114a160ce18c8231039a11da24dc1d309352b065608bd2b06312bc280582f93c252b252cca591c5d41a60ae9068b05b200c440582b8de21dd43a05453985630fc9168bc6a88f511ca295677acee31bac14c1fd04ad609e11a826eb04b39ac0fa825cb04730041bf8be68c0b258c4a089470c0a03748c750b9a3e642e2c10c3170fb62182862c1571aed10ae1fa842b05224314801581f849a4f62c0ec7db062a2182302c96b127e0374302581b8eda1dbc5de57df8dfa091cba24767afba326463f876718855f76bef97dd188949063789240b03330445fc8429184d5f7e3b097dea3f3344c10f806e8d2b1a548fc4cad870a32b2c0bccf3195d605687096cca6a71bc49a958138a021d22c08c7770de25d4ac07c6f90f0a48fac06cc6f0eb630ea7d9cfb31851602eb7f8bfab0132f5cc03c8a1185160164508bdeafdb5fb461f876d1911600e8a38498afef5fdc32c580180ae3a4a3f0c7e117d55ffe63f8c6d174e2f14a448ae5185137666088b9b1bb23022519ca3317c154ae6538ca917d137563c98dd4871754ac1c58b968b8702bc54145a18b86168437381270a515ff67888492aff7087c14057f98ef21bc4b9857f78b4212bc8344f23875a3c8a582c1c907062c122b4c1bf1f61158e2b485630d9d28ce5fd8a332f015fd63799730afe7176c32990cb24095fc6626946318d95fbe0c38d06afdb1d543ad8c42afd35fa464357eb8eb625427a7c3291e9d5fa66298c4128c631f2be8d7d117d55f9e37b821d0e3d341e6bb806f11d60b6438f43d987b2341c475516591ca23a47799164afcb46b447457e398ee307461990eb17d55f869c5874082b7056c83457df8eda30f2beec76319015f6e194849304ea0b7abeccc9b179e384461957d78e2a0102be2d7c50e8d5f5672e91d6afa730845f991d717795f4660e94ad18655f3e1a08a82af9b1bc42638467112a0d0cbb24eab83a63aaabe5c24b27b159aeb358c32af93071c23957c7984e30a461087631be55f1637d8500af870cf4a0357c190c25654bdfc8a129115ef61268284af770e345ca57b9867a33dabdbc1e5030206142fa57b58de64bcab86c01700320d147be56ebae1a396cb75567f8bb659fabd9c0c50bed59fea8785f4acd7307460284292cfd360eb358d82af63398c36a567f983a30cc63b8c0517622facb3f8c58af5f137c2dd8ccaaf5b44b43e5912d15ea1f4252cca5924595eae6158b9d184630845dd97a517e15ea657a804080130024ae057a78f3622ca7c2c61b0eb23e12bd2c4df046a0e1c06c92cf25d548fe421923eac53230c4209628af471404ba957a1849a0ea47398efeaf3f24a4459548da91a3072bcecc0b18321dc45dc54858fa61c74a42579b90861f4201ec03f007a021cbb287470df2212abccd70518595e5e49a8d58af2b275cb7c579388b25b52bc8c08b010a0d0cb6a4d9f9b3e0042bc7cc33086a3012bc6cbeb25ae30cabc5c5a70b561d02b6ad6d507e15e2617c82f50e851b6e36d88b2af0f0bec17f8742af0b1b64459578397c25e066278bfb1eae2e9abbfc4ff0c195d8e2e197628fe70a8c3f987c8aefb310c40d8c40aef741bc64257798e7e22027b3c06b1ecd5dde6138bf924662f7abbac7d517955dce40d95c6aee316942d08e02aedf0a7c1f7576d986a40a45e8576baea616546848742aed30c14425576790361f54ae3c7b12b8e23d2bb2c03d007e1d12bb1c4f5262d5d86179975f9256350abaecc371876310c7278c40810724ac041575b86321642bacc7450e820c0c4255083a10631e2babcbdf2eab228463652fd8d264bf27b5c3a91ed5) (ReplayFast.packedGroup 6 0x5400b80ab015e545c68a889509a64b9434587032b1e3a84a0c451f822a599c45c83a904f26104494892b11fe60dc25f84c90a3e34b468a84d309e61a2c50086bd08aa06bc7548fa991824d1cb6383ea94031a2c13c84c9125224ac47f85d920a2610c35b90cb20a62804754cea123522fb2750d529155a2acc71289591f52534ca238ea917c23a845f34fa99832304c5498c149d53612ca948ab312b2534ca23930518523a846174e6d9f522fe2500c8bf1cda4d1caee95fb08b1147e08a88b90752599c28f90510ce643fc0d993108a3f033408a966711720ea413c84bf06ee6104494892b11fe60dc2ec8ea91d1a147c50080690d0e3b2496c8fd72a5e4c44045833511b23ef445e88c10d8a4a961b392a51df33be4a8c88f49f7b1a1c47588950e023bca500c27909923aa474692e509a647ac54884bf125601bc50092d901e602cc0078fbd11c22354afd845294032a440668279125224ac47f85d91f2e032c2fa88e111aa2374a89976f0d8a0d9ca8489d7155a2804b704fbd9d1a134c8f580cd125224ac47f85d9002a4b6407980b3001e235446e91a1112a1b143818fbd102e54244eb8aad2b72280677c8a00aa13614caaf8bfd17f62fc43a698509d530334494892b11fe176434581b3262203e435e85f5011e238446a84591d521b14a9492a5955a2acc4eb8959210b6154aaf8fa997a62e645f88b8b17dd1b1664e8c3518f22fb46038c1f20f6378c697976c84f355acc1f9180822b6104494892b306e17643c8879b11621e1408a846301de40d465b91810b4e2d8cae091bd0d7a392c22a827906e5118e3a58929125623fc2ec8fa91dbe448476484b92302032406280cd00de15fc26180411f2e1b1423194188d8b22f486e950888c71b1423198528d8b0d9c4ec89d719e22ab4b70868b1d1a134c39594f911e9118e1b3984f30aa5bdc2dd8a7914ea284423496e108c61a2c36290851d193ea63a58929125623fc2ec92a50c22183406680e901da1a2c7d4941906ce5b845568aaf13ae3a54c27985330aa5bdeb7b8c2917c261345fd585597be309cc268bf8b0a754146178be72df23002b7bd6f71be5613e5ec8c2117e6613621a96f8adef5bec3ea96f72b3e5be46164fa980d233247d49703808257027d4c069199222f47d486bd0b46563cc2652a580da1d2c494892b11fe17642698b0722c25ecc89095c10cb6235446e92a5309e5c0c64e8c79190a31246478c970b764e3c39587d51cad613ea8994e509663e5ab81c3672e06613c231c8f311ea118c613868f1849613e5568aaf1c4a3a543958c8918de30fc64385bb0faa217a231c4352a0a567c5fb8bf32dee2fe434785bb1e4a118c9bd576f86825dba952c06d22c2448446e88d5160e134c3a5892b11fe1764a0c984d06ce613c00c85030b4e34540669851181230b49528c2ab0a3614455689d71c4a1caca7c8be32df22ff2c28c8f31d162802c27cf97068a12cc44a584d8bb25c34a898f96822b1e143cd81152ad5612e5d98ba9174e2eb45cd94d31d414a96a6994c4822b1e6c3c291810f2260fc07a81151d1a4584035868501963b2208ac5d90f221e6c89698430f0a4604c1f80f7308222c43a58929125623fcc1b868b1f061af404781150bea196c34288d511ba134493f8cbb256e5064c0492a530932e5cc23c8a1174d5d564508bd6a54b4a945588ab31ce2256447c968b260a2f9c81f8bdea60b2e2cbaa48f99822302c81f8c18822b03d4066804b017a032c035806909a249fc19a8019256e089413f822906d2225445e811506ce5c1c98288f917514c164a994dd260923e6ab08c6f17c6305447c9845a01643aa08acc9d186a31e46248bb317da18942dd838f03920452c21d0510ce622fc86a51818bb24602c20c5d92f4e22cc45b91db0f221e141d4956b307e46068c08d14b07f1764c1c983d811a06ccc1dc0e31d1960e698880f90bea005c34284d0b06f1e5c68d556b8bb217dc9dc80ab002e3454ab58610a6ff036430d8a38a47748ec4c88e6f015603cc82886bd1f7216ac13b937eaf67177cbd952b58fc64ad2c19c8e90ffa3b72812ce4b090a4092c12c0572fce01ba730cc071cc2323abedca0d136e4cb2be7c88900325de60fa8ff8aee71ffc749576d986a0fd4875976d2d7e2ecab63c3432f9d5956104834a862f10043cd838f08f20c5c64e88b3124e468ab17c4d31a4d53c626c84dd1981266e49a8dea86171984b6341cb8b76439c36a8193133a072c4cd8cd70fca0c2c43453e3a69e17ca7a4c52100992c164608b049cd723044948b0591ce239420a8edc93a73d5c30d89d3160929c63c288b48a571be4260c7852f41126e7088e591df10b6e60f8c0d17de30445ea8f49173504beba8855081cb1bc41318cb5089a3422061c047075a42f419793e31cd611ac0e980c305b60b3416c96272fb5030e023832f075a4f8c735824729e2074c03782250186594c27884c10a56039424d849d0362061c09740e590f229c2061c3ad01860392a78c06b00da172411284cb00ae5de4295547d9122224c25b4287875a011cc128286a71b51f464c8d4d18e93d4e0ec8f52a17b092c19282869e5f31946398a3918a93bfe00b810081cb03940e98f2e9a0722344448eff049a39ca538c6f10ef21c724d4c8e50af61bba348c5dd0bbe29c2270c381046a340c7174115822a)) (q (ReplayFast.packedGroup 6 0x1d3c3ad92888a5f1d84527874b0022004c007803f007214bc00d874d0eae4a22297c0110026003c01f8ff11a5a1d4452180110026003c01f80390e9621cc3b08a4f145e1d4c510852f0b9a466454596bf0c3628d2439c75114860044009800f007e1d2c01c92708ea31d8452780130022003c3af8751144256a4c328f0f2e5647fc51a89330c4a46623b0c74b0022004c007803f00723fc4235874727c62a2c3b08a7d11662d1c4998873233214bc30b8a42968f1d2c009800f002200f23b0c00f08d600447f88013007e1d2c9f1803924aa2d1c296801b0ec21334ad453e396fe1d12944d5a9148649c6266852c968f0044009800f007e00e492a8b470b9a1dfc2974f038c3a4f8a4e3d271214926f669e968c8e7b01a415193148c9b5bc445b42c1a86631dcc3685d918662ec40e48c050706328c21a9345171a2bfc5f5873d23fe0efc49d88510f1222e41da825f0582323478189d72f1a5be411c823b019a34543459289192a524cb8e864d1b1a10042018ab314ce256423b831d138a271c4de96d719ad4a263c485d926265ed48c04f03991a2fac5d88c05086a27cc5568f69255e35041f98c69192a4a247814a9389be4bbc54956f191721e5c49d528988aa1adcb964f03918a176478196f121ba39ec154928927723c4c07c9180ade3169c27996f09e07183430886b70d6a2a447f88dab2bf539e62fb857d1d910b063be8377176230147878c3317d63c0c2ec8d2311660b0463b88ff0bea17dc651873d0392196cc388c470a3e1894be688c71cf161c64c88e6f019a61be3458f549cf3328c63498391cf13c0e7879870858330143be986f17d63c3c619987316de097c1bb8bb110a22e345a48d231a5231dc9a28e7b194607240c784350e7a61d44638c6930724abc7aa8aad15622acc06689d71ce225644c88f6908ee311c1608f35063a189484d8f02b0eb176444a944b015e4ee4263851e8e7b4d1439e5873b0de3c3c378851f30e325b4c36893318ed61be50383b4b0db1b0caeecc59268a57721f6c3ed111a0f9a78dc67b1e3561ae07680e91b3e00eac34c60b03665d4abb2d78b2ea606cc308571f8de2349c985d30b0e89367602485308ddb32d427e824d0ef61bc4ba2981f1b3a5d9419e8ef525b65c7a0f0c6e50dda06140f05867a69e17d27ebc67d22923f5c476586587523dba798c9371e61618e02e818b0dfe15f4255947900dd618645e87ceb0bf24d41d888bb0f125072c2ec693180d616e2ec8ec90bee61662678688b0af178489085f5230248ec98886b71d19406680c8ab0b0a711a495ccbfd180e243c40e92b8b0a35f6c7c2472986321d5c2dd804303921b5c5258a4d136a284474a8e1b0a2e1ca4913584f903a1d5c940584d8d3a3a1ac25d7d7033d4a069408950b08301a4344583fa6fe2e9ac1ccca30d1e31a2c1bd2e50f8d5776aee8bb0af2b309c5fc8ba51bce3042aeecc332bba30127d3cfa719455db66268c590cbe312ab7bc88f0bce17a4bb282471ff1577665194312bb95bd660696e9ac322912aeed61913d154a64c58118a91f176ca57948f010a4b9ca5451df8df6477a505c043039226144eb8a1102324cf428b9059207603442508a0aa3bf12a48ef55199422416273cce79255d54261f783e9035a4892a69c42707d241ee83d94d32a31511e6048907183935166a28c4aa60b2fdc21a8c24a5b3534c1aa52a5b05620f4c08523ba302038c0469310a3530eac81a8b8f01de32dc19e85a708aa5ba2893cca32cb223ca2c9c9ff140625ac02d85932a813cb68d08f2d07d53ef6460867d2fc93d564f484351e8b5e545564a01918e36ba47ccbf90d1e2fda39ecca318ee2ec46028beb186630747548b8a8a3f50cc079c5d9306e610447f892b1252045445c966706ee0ea4079923b0a3e1cf432d86850ce6238446a8fbd11221be437d86fd24fe17dca9795171a2a13fc34586bd1e8a28047aa8ad1156239c4c2488f92d164fdc81f8bdf260a309a7dec5d9112a3ef4bc586bd0366184427e84d10bee02bc9dc4fbd8bb23a3468a84fd016613449dc4f5593ee39c47548bf717e62e646008bf90d1e40fa754c9ef08d227cc4eb8d99207a557a500cc9d186a31e46248bb317da301c60f81c90c4a16ec893895e8e7b147c08a9667308222e41d4892901e648ec0258377125623fcc1b85d922423b2489698431402378c25484ff09a201ac03680cb25b202bc34586bd01160cd414182290e7a22549b088bd28323a865688aad1566275c4ac8e6d1b7e0d5421d8c089bc71764308860d036660e2500c2751402134493f8f54940301ac03680cb002a089228fc1152cce610445c83a9125203cc91d804b125660dc2ec8a010de2133c2638de31d92147c68a86110b4e3a8410f821b00de031c7cb4ea1898e1bc42ec90810e3e414c6bb880b11a6610c06385630d7a3e5c46c808b0669378e76f88dd2de5147ea97931104365f7c123808b2102212c9ec40f3822a22e41d483772cce6104494892b306e147c50084cd098e46040798ec91a5f60f498840f39522033447f85d91dbe238446a88dd043e5f9c38f90811f2e22440798d2f2bf65e4a697d2a5186a31e45d98bed180e307c0e4895f1a5e378a500c1153082448476f88dd2de9147e08a88b90752599cc208929125623fcc1b85d90a3e44842fb95c127721a1476f88d52196) (ReplayFast.packedGroup 6 0x1fd445e88e50e3a28be2be8ab4944322f4474868320a9287e49491a494371f2c66d8883096a17142a749eda7fe32724e3c57f0be521ce04784588ec3186c73346d7975232246378dfd187d1a7e2f985f50afe211a337c4f70f0639bc7dc971089633fe425887448b6f072431286d68b1330f43ea8c408a5f0e24802438590325d32165c06d044106563fa86f321f102463bd86f10e8900f601e8b04807f22f43fd963280730b2c141401d999223aa00dc91f08c1004e4e3800f8a5e004c008800f0ec2006c4398a8b003a00bc5279399121e2444481881d233227b454280391e62290c3ab895114c226549538385143500e60088013001e1d8400d801d2732243c8cc891113da42a401c8dbb150d00e6008800f00261d8400d802f149e1d6400e939912062a144879199122227b47678a5116b621cc5458039069a407c11a837b2e72298c8fe8a34807b337cc19402f8022004c007803f032900765ad801d233200bc49494be805f4e6401e89ed003a4664008800f00261d8400d8ff108d616dc854802f150e39ec54480911d16287c3378f5d06e9024654383ab071a006c18c8ab312b2443450f866f06ea109c9108a851182459a017c03d13da16dc854838d0022003c009876100360c644398a8b273200742978091005e10d4544869f11661d2c5108b730d3a2b3453e8079155a2abc55980df13763a544ac85890c0128860078011002600748cc88b33096553a4b4c23520fd16de2db923d2732004400780130ec2006c544869f23b628d234fd399007a27b421a887315163b8c7ab45b7807a0ea473d44bb828a06f4216869f01ae60bc4b441cb9d7e1cc201ec01d233224dc459887315164e6400e9199126e004400780130ec2006c01f8a891b720ddc1d783a5076242a491e8a3501b200f452197a5149e0656c08974280f32b5434e900e807b1d2c7ee8a4f046a4b3c396401d803a290c008800f00262d6caa786c30ec20044009800f007e00e43c79710803b21cc5458011001e004c3b0801b003a293c3ab9399103a4ea200ec011001e004c3b0801d14421e1401e401da73201e40218011001e004c3b0801b007e604451787630b7621cc545852f0122007401786931512072c0ca9059097637d45578ab11d2a39c4aa0886721ce1b541879104832b1a4c3b185bb141a284c5088469149a29e447d90e72a8216e4433885f19ae06520e5d26f141a2e1a03cc0110026003c3b0801b007e604451787630b7621cc545852f012200749cc86931512072c03c926f09b6291c53a8a0d0b6e439c84d922d2a823f1a0e5c87315161a4c0088013001e00fcc08876100362a244798011001e004c3b0801b145e1d8c2dd8873151614bc048801d005e2ab45578ab113763a54738922d2a8216e442f90e70d9e072c8e4894d15aa28fc3334b478d1e26b42b548738026003c0088f968ec3004c008800f0ec2290c3ca8039007e14b42668b468ec3004c008800f24f256a46c28a350ec25cac5104761801e00440098f97151600fc93c95a9254a293c26f8761247a21cc4f69399086a08d49758a6313ba48cc5ad4d858022004c0078f9715164e6443989ed0ec248f429780130022003c06c9273150a249cafc8b730d3a2b54b5589bb143e2ab492392af233121ce23580130022003c01c88730f2e3612541c77d209921ce8548761247a24d40098011001e3e5c7e88a8b146a266c521896d2f4a293a3b0c0130022003c5ad87612142553a3b0cb5b0022004c0078761126622cc3c4954e8ec31d8451a89ed23320724007801100263e5c5458ff108d62d6c2979399122621cc349889f150a2a0c1ba842708ae263c922969d156121ce5ad8927297d1d861d58e7a8a5f3fc4009801108d6003c4e38761291621cc51a852f1fc60eacaf98373126a0cec22b452fa14a14bc9cc50a590e628d43b0948b001e004400989c71f2e2a2c01c920f2e72290c30b91988a5f003c0088013138e3e5c5458761291600fc01c8b5b0a5e466430b8a430f2a14b4266954e8a5f271c8528873146a2d6c1d9800f0022004c3b0948b0a5e24cc4b69741113e2a148d2c67d255542964398a350ec2522c4e3852f0026004400780391fe244cc09b813524e6060454281e5125a19f4b3992ab2e8121ce3b0948b001e004400989c71f2e2a2c01f80390c3e186c521887323311d8600780110026271c7cb8a8b214a290c3b08617233224a4a644e7b8026004400795f3067655c23b0c761116e271a3b0ce7b214a290c42880130022003c01c8ff11f2e2a2c30b861f233228d43b08b5b24e62a1433e91a5111623946bb954ea34b19f43a885f302524f949d04e7ba14a290c0098011001e3e5c54586170c3e466473d8a349f2f17647cb4e7b938e4e64458801100262144007803d149e24dc4f689291cf623fc8d583b3247a2d6c8548235086a1014bad50a590a2271c0088013001e00fc01c90a5234a22c429697112f3e1334a4e51a5938e004c008800f20d647644e380091fba293c42890a52f4e42a40098011001e41ac51788b31fe200fc6968a8b27321b0440e91a52332186c51a8fd11fc64acc4f651a58cfa1ba4a7a85f30bf6222c0949166a14b004c008800f138e2c045a3d279145d29f634e8e2a90e71e548d247618192076c09847518cfa17d2297c0110026003c01f80390e961d84527852f214a))) (q (q (ReplayFast.packedGroup 6 0xeac58cbff185a31c49578c62a96b10eca5a51e598a21a746305175a2ea317a7b0cbb51bd322845e24cc391422fea517ca2f11c9295e5f68b9717ae2f745ea8bdb17a626fe34e96aa8e171e2468d42958f0613dc66185ab24e508464888f60841b1d943ea8e1114ee299c930853314ea11a4450870517aa08345ee88c70bb650cc70686731bd108364508f61086e10e458a8b590eca1f547088a7914ee299c687926114ae1c1429b8cbf137e08348f2889d0e161a3c5f584b92eae19f434e912117b50836108820d052962be21c9726b15b22845da58ab83be24e424e58a991362ed2c53cc9d1832319462a869d22113b5e76b84570dce02342e851978cfa465a00ec8bd00394c2e40d8eeaa3df4c2c3a05131885e363c805913092af255c2db51bf83920e0c8df4e678d1a399a53dd1ef14f648b22b4c6d10ad21b3ac52c93111d9406680c9108a13342645ed589f81b20e1c7098e211ff961ce269989e929f22f44a756778ee261ca679d67719e65112c51c72b28a5494e9298632b1431cb4a29589f902e349a733c9251ccd627626f8a4eb13724447454f7b81b23dec9bf589993a23162c4bc6f7044162566798ce69c731bc471c58938fb60a3c3d9446f8d1611bac48c31909c1623e3478e0cb11b239c474880b1db9622e1149652a45b1dc4916588989a632d2c43c7d30f6562167278e592071620e0668078ab7f0e4c08c8117037e56fa35fc5ab0d7d6206483907eb0ff1a7447e587d8b6e072431686d4b0f73964706587992563d32b0cd61911e936a6481877107320c641fd842f1b5225eac3bce2126fd401e37987ed200d61d69a38964b0e748b472c8e8ab0e31e14b33586d99fa15f40ca51bfa37e16dac08c6332fdf494c4794e2792a2389c80a578d879218ec4f2c99713c90d0e1a18084aeb7006437e8ff88d231c143d398110d221bcc38e84cf113e328c45e98330ce64144bf789648d231a44379975b0e3a1c7c26784c7043e086c0378085018e17d434391a2aeb71c143d398108d231a44bad85db2f1a468ac19c6f30e3a1c7cb378ac9305f480c2d287c8af1b222c37987f521021c74b378ac9240616944074a8b8f4e321454597530bb61a44bc69811913e5a94651578d85561bcc38e967324062d9a545c8c5190a5cacbc690dd1d320d0c5458084af1b1a44badc21b2102468aba9c8c50de6437474c902d0686131c0425743af9a40b2b9dc8b9116e1e5449d5653ae8a1d147fc94952e7521c6438886f0dde06a4372473b80320054b29873b0e3d20e641c883b00255d0619390d0ae7324a47f1572d917a065291ac0151c0248d42d4884aae3b24ac83557118bca158ab78c92911c921ce0468872adaf1794307569d8fda1fbca19569999e638bab39c88b111e58ce3e485a50f9d58a63e487d10aea153a2f2c5e50bc60212b0dc1b5002557f62be85f6a4572314227922aabe703240c585f4a48b4d1c4938685248956a627f978b1d19404642886c3186a537c9164e55811a023c22b49d39caa15c4683912c8d8b404499643178f3622e45f69369180e1e6c459892b186a0de44938c9d11fe03cc62d979f18f20ecc5d980d90d8a0c5cae09051099212fc05e90cb13a6566e2138fa8862f31e40e48c5b01b2186c1bc8b4d160631ac7df937f1cce28c44dd866113ba2564525918f08660c5cb4c5571988e227461e554f87de0fa40d68458aa1b207480a54f5955a4abaa64ca7b0d9d16de49285b6a97f2f9c5cb8bdf2d022f5c5ec85b78b7616da9bcd34d12564de2a58c17f00dd527693894918bea3594a45c0c7010937762098ddca84b02ac9dc53ff8cd2280294ed15d253a0212893d12719194f8e6478c35180e2f447698c1ea753231415595fca7433c0497287caa7330a1404596eaa70f177c2ee8085111e37562668dd48433086401c950ca59f06940c652b3993232046508c311836324c5e687d50935210e009825126ae210c1834fa38dfa09447d18742a5131bec27e92798c1a1ac4939c61130d218328bfd17f18ae2ebc30f8c44a4e34c249c352558d663c64925c1a50dcd49267d19491109616a4306523d9766206c5d5520f8026095cacd51fd8de21de48e451d98b561af28e4d78b2ea5466653d8864a29b091c103510588920fa287cc8430025435622480128dd74ecc3a486eb0b2942a66508c5700f2319a852c7432e8a212a763c5e90bce0212375c1b51d8d125e49881d70dd6125a044c81b1931021e461950e810b021404480870025054646181510cad403e0ef8f22a00b20fc41e80129fe31a746344b7f8dee52c45bf4fb99262360424b43e787d20f9c463924a9f2f227c64d402d918644b432790d10d7e00b42bf96289ee7176c8908ec9225a43527aec88b1ee53d464c88e6f0efe4924c344f31911234a44458e8d0c1e03a40768d9f27653b8e445850301c63afe00b93b89cf745348cd4e239c422b526fac1f504ad36e65668d4715a9273634e89cd159936c60c586888a5f407c679852e83cf011c81980ef1c4606a40f34d85b03e1bb41268cb51a1206c41b884fd278d336e997961a96e7131c38e4b5b8f222f5cbcf8b05913e30ca545c893098e4ee2544c67d11d10bc647982f111ed2a1e1d68db0950b1e4c6824a5191822c146bb8683082e23a2527c69d2849290e3b88d951426386c7a88514947f24dc45d4a358de6) (ReplayFast.packedGroup 6 0x5692c24c68b308b134c74657c5a00a1d1a19ac335011e0be4be29788844b1e141d482249437286c5cc8bd3071e2fc2c02cbd7086a2fb2a57cbf930ba2fd29dcc4632865056e2ed815b0cb252bc9dc5069918e41a2013c5e101da009a14ac29502955eee3c283a92f53340c78597c3009608960328da705a608920adc5e9002e02340ad570b893a12540d39146adb732746008f5517cd58fe30791bd0261572660b8c11183230245dc8c0b1036486472c922ca91f4864a83544d8752485aa1bd78905053de637d86fd010936f627e8f789483061cb1f446388c65704520905088c75704339808308c622fc5eb93e102ae5c2cc034463917e19cc2ed846317ca36f42f9905101925c2c4508c7c88c709e42318be728b219cc2ed88bf1b7a17cc82880c92e1536f633985db117e5722292c0d91ea9118ec0288bf001224a447f867301060efc2ed82790be641449f0815702be057486581e52e16523cb6d84630a4a51340798dbd225a193c34595a5155a38944509436a89b2284b714525917e0eac75c88b9026e1494bd44463877e22fc00488ff1252601433985db0be64f840af815d20a2432c041815703ca5c2ca4796db04f2048408f846304be0c644508c7b2dc61d6472588b9280601043e98f2488c7414433988bf0bb617cc9f090cb023e048406683bf001223fc494980502be0574041815703ca5c2ca4796db08c63ae445c97a90f3637a2231c8ff04f249ac07988b908c62edcc37944cadb7206c13c8be1041a2ed407997bb28c9523e45f86730bb617cc9f081572e16057404180091252079482890cb02be601440d88ff077e507c973948f0d161bec25f8cfb09523ae43e991c90e9622c43c2804d026e0334b6d8bb5041a2f82b6dd6db1eaa2edac02c8bf0ce6176c5f685f327c2055cb85941caf7736f49b48100ae17133c6bb9348adff0ecc53856c798a62eacc3b963cad071b547318e129f9f201476f880b1f9d59ee4948a5094b3249452c56718602096ab34c27918e65ce460055f9903a5c2aac4c72717ae2ed45f6908f263b10d44b441d7811a075c359931caa1723cc5f653a5aa1632329a1c89f21194cfe5f28bd717ce08445f044c19126223c2605245a48a2e74bdd8b96a48b49141c9838f177549165eb839917690786281859b011a078290ad0eb20062e528f3c8b3242a22da8dacc9b18662ec463b85b7188d45f69d286e89f5f1fd437988bd160e06548be87c69f07183430881b31f061af42d187c69e27170c3bb87f5117a09e42ec894f2ad61ddc37984c7230202cc8f3833d040603e43e787c901163eba2e1c7f5117a03cc8408f130bb2253c0fc85c32d8e4144c194f138de61fd45b94d1b8bc6006400b8f0b09de0ea4306861103663c4a50dd6712cd22f5a493c68f1e2d201646093428f2b2314a25470b8a6e4cfa2c2c27922ce22da186d4df1fb232444878c7084f309e44938d5f06190d865cb8bdb2c8e4942186cd1b0f2a1c2cc5c8d1b0efa1c2cac59245124e09e41868fe31a361e543be87970e16176445b956b06ee460406680f501ee0d84c5e88bd0b0a3a3440291b50d16286a8dacc7d17c2304c5d38c2918da32141fa842f122659ea50dd8ad236a286a8f2cb9b0c4a30428dad8490c4a601250dd417116e0ddcc248043300a22845eb96832aee0724556898502310c3692295f90e1621dc68d877d0e16562c3858d1b0f2e1df450d965d124e09e47f195f90f2a1d2ca0c869d061a19f4955984924a250fc45096469cdb22845cb430d861a185c30f8ba4861b4a9c4dd8aad061a53bc7364a1f89be46d45044a1b9a361e5438598b884f309e43858a1f143657e4b2e94190d3a21da7ebcbc10d3a2f4213cc279124e3f4250fc2790bb2562213cd5f91a361e543be870b1fae2f8c13c8a1f23ca323a7ebcfd72dfe346c7eb8797315a346c3ca8fd7308a346c3ca877d0e1609e4c5f8b9731835e945ed58bf91423f5e68d87950efa1e5c3858bc5187a31ec5fd8ba704f25e9462746818d02360243bcc5f11422f72402c67d22923f5c94988768b0b3b8c8b0808f0b52166c03688050b0962f66d688951db249fac5dcc5112a6314aac4cd1b0e16249c45b8a1b0d16345474681210bea17dc34291609bc718343088de303664c442fb4a1f9142286c3858be117f632143858d1b0efa31ec3cb8bc506f608d450f8355084e10ec1798c12943f1c2c68d874b0efa31ec3cb8bc5124e2764678901f1fb231f250dd5f91a361df43cb874b0e16249c50f8be1178a2fec6148c5f18f6321411a92b1086a48cc63e89d725561fbc45e8aad11ce4abc47e818b18da205c76e8681059e0b5450d4a1f9a361df4ac48a1f1142346c3cb8bed176a2f4c5eb84352e02339a50fcd1b0efa57e43cb874b13b2275c6788aad11422fb45ee8bd317ae553495791d3143e2f7ac5ccc3d308b22845ec55f9924e57e2761cdad0cfa3b0c3a85245924e23049228dacad0b41ec6068c4d17425a145ed8c2317ea61144f4430d9f7e22845da8b59162a2b2c5ee8bdb17be2f545eb9683172e2f64abb913100861dac5568aab15620c341898a11137627ec7388b870d4e436c8178cd8b16f10ec67458b5811a022c42758b3984a10bc6074e6d98da313c6148913131d37e65e48bbd1bf22efa05dc0bb010928ce7368c0681e328cc4508bdb17ae379c5cb403b81e2)) (q (ReplayFast.packedGroup 6 0x3a42ba0d5591186176c3fc96690bd246e499790930fea1fb4aad82b10fa658240aa93eaac13307c6058c11309e30323e6c5db11861f34c2b90df2a2d055640e85db212605545578e95113e54749428bd882ab176c4798cc50d1636bc87f8155295e5ee4042555b8bce5b6aaa5c66b11865d02a93c15501091ee610d9526864f0a9cbcd40118f721fe433588c323721bcc2ed954b064e0544aad8010864f1fe433585db2a961ee419387bf002209442f986f32fae1c6c77782068f731fe43359669118646e437985db226a552c2f4808502aa031c32b92051d920c9cbeb97a28bd3176c461854d098e336a2f3c7f90cd6179c00a85e92939179e3fc866b0f7202142f3949c8f731ee43fc87f7108e41123dcc5db0f71556e9ab979a8f731fe433588c32372195c32987b90d161aacbdc9609208a46e40c087f90cd6552cb3487f70fea1fb4849819f30961744a4a86ef1a4e23fc49b869120f63d8caad907b155a227c4eb87dc8d231a445f658cb8f424e5c6885669a372055c46187f92cd15b6e3fa93ecacd3176c99786570a9a595674c834386820d0a9eec8eb0e4a4f261f99654931b004c420898c9f2f4eb49ee4d3f91220dc41008e8e99c31a1c6bb49d39012133c3428582822b33845f39669022a31944e9810d28b1274e5f38f97022a31942ed97b32cd24f246709051117e118c3398cc9018a34fc4e951878ae2341a08ad18717ce045460098d5185e0de4670966711662f2cc658f96a30f3274c6a8c2f2cd22f9c08a8c01279233848c388ff2586476c3a58c8917961e7c9588d8b1921461e6178c0117ce0de48c38c550d3a633c5e5879128b1461e5f385d923020334b6d889f0d161a3c64d860d18e6038c2cd8929230d63565f384e91f2d5ece06486750be959a697b8c9b09d24bdc64d95c118ca2f9c08a8c012cd22f2c1bd8ce12f6622dcc65c8ff125231cc64e868f319d5eceb348bcb17ce045460093c91886338464497b313b233c497584d3284231542ec90ad02421842bd9cc2f18022f2c64482352f65629e2ee888b0d0a3b7c3fe9513054259cc2a757b3a64648cab34c3b317ce3dbca2c411597ce59a4bd98c550bb22d8c7f198cb20660eac45c93c9314e46f449d8e4b022a0132c53c3ab314d5ece1d597b3314f35ec7cb57b3a7923384b3497b3075622e43a58fe3314e5ce47cb58a7985e327464485fd11fe310c639893b285a185cae08c65265a2744a1389bb085e22f469f8aad18323ae4b5c85dd010959a65f38f9719c20eac45c93f7021a319438687190e2a32249e498d318aa3f8c47f834d188624acb348c2f265a26ec55698a706764d2c9b058d381de460288ad115155963464628eb8b19717649db9032a1631a242b985810f8e3e0ca9690b0a7932dfc1d88b011af656125bfd2f717ce326c9e48c55319623fc64e98d118320f044508c7f0f1e133452a97b316fd634664d98cb125231cc64e8ce1319a319434788ff2d7e2f2c617838d319e024ca2c58cf993a322460095052b725c967148ce69e93176407783ab067632dcb928f4911716336ae0954d09924d1ac65d06b27ed4f2664d903797ce17f481b9458a463230482a841519be3b7c472505591d21a1c82a5037985e3384644878f20d65cac049979f11fe2f2c6009505193a50b411a903711ed33866708c55279248c497b8c9b125231cc30b8c4317ce228463f985da15e133446e8d7725fb03242fd523197ce4f24918892b1f2d48c64508c7f0eee30bc9e488ff193a33846cb83ab180248c4639979f1f2d48c66cb837718aa4bf411492311b7d4bf637887771c621d1440b84d325f95c961b78137026a589c06481e4aa9b118c33990512853032400e53c99a9e4fda9c0c5a31a2103a63c19079052a03a49c04ce199c24efe1d88d7b1b2e50ca670cbe719c2365ca2c4f799ef21cd4074861099c32f9c67086f128b133863758be70bb233846a7945899c32f9c4588ce118ca227c4508c9b18fe4ece2e184629a3b231cad4944b1a1313f49394ce197ce30bca2c8c9d0c5623fc6008be706f256a444f8c9b1252170c639868f255e5b6c55680cd13ae183c6df86bd0452022c8524b4f803213f4b8f46eb875603bc37588931a3a1792375c3ab206632dc27f8b4f036a1bac4489724969f2d3c67046eb996e13fc81981b52e4a342419e833f0dd533aebb597452f160dac9c44ce1a766182c77a4647836a5daa292cc9d0d860ecc1d783a9175a53846178c0101963274361942d0a4a3152065c0f3317902ae23194c10bb622e4beb85f708c622dcc25878912762c047b788ff0e960d9c06580ab055a338434593f92ad6112c65b93bf09a608a4325945a8157176c463844513be02ac9e440cb88c6032c1f3d51d18ed032e2ed97d70be617dc5b18463019605860b08c9481971e241b3932f2fae1d2c23191cb2a9a61746788ac905b20b4c10e8aaf2b4a23d43458427055a33ac1f694d701960214323811d07ce51f468a84d30c9650a2c2ec78906ce5f5c3a585db08c655346788e25155e29e4c2e95a511ea1a2c21382ad19d6231c20784670196021437a872305ae535c08e8d15285230dc76a942caa9b0d9c23194c3113e5532c64c5db265e17cc2fa93e10992211ac63c1c70da9631678b98491bed630e44f91aeb17f19a4355966721fd62f645988b930ef0ebc49d585d8d26) (q (ReplayFast.packedGroup 6 0x206c347987bb0f637cac7fc5d10b361ac474658499c8e612470658fd9836638646093ecb1b33e8c85247378e6e094cc53c1631129610e63b85bb19355a4e3979692b02b2494c0a495b8c2e256ab66c9252d993a8650d8ea086c30d845f14ea9869a3aa285cc9252171126e488849aad87244cb615741a5866382b87d741194503c61df80f0a10b286c8425683924a5c3a9e9c15327a505a6aad8168aa7317f4a9c55f98c365a0aa88c9112bf148564929214a263244c8985019922640628dfc925237d29ee4928a7a8e5324943944dd18eae3742a4ec1532a214b660b1949c99b7176c66d523b869a4b628efc01923bd245e91d8916af23058cc6c56f7a7725712297c75d0a5d5a9e2ed98429b1f244c6c7401b8c46006aaebc5e12ded34c619e8d30aa2f0564bc8522d924a48b2a6dc5e52a2d4b9e76392e6a2cf09e48b34ead9d5a0d0a2efc5df314d4de69bc8082a513178c9444dc78cfa371a915d4db08c535ae2f295d69acb0cec9154cc78bba3592322d6a708c5177e3228ec6867f331c0a941679ad6118a0b1c5dd02cd054e19e8162810b054c042414d829a02120acc159010903d607a8084818b0314042415f82be021205bc0b7010902be0578084817302e404240b3816602120b3c5df010902b6056808482c70cfc04240b5816a0212052c0a50109005e00b816281fb005c07e4015802a059ac7dc01502c503e600a80f881f7005407d4101802a0402394c3990e5125ee64d8bcf186625ec62358f7a37259cac79d6db2ce563be5d68b9d172a400c5cd58e199465964bc788f4b1bf39646f9517d8cfe3b240c0917cadb71a44b6d58d5819219fc26685faa76b3194634890318d54a166348c770d1a316245dc8bb18d5449ec1c9126a47723fc7a69400917731946308c5d1872207494246919c121e448dc87ed26ae1a44b33956b30ca4604065867f1d9248ec98886b31d191a46c6a8e0926ae1e443fc91b90fea1fb4348811501920ecc97188bb12764bc444f8d8399465d046464691b1aa38249ab8791018e1fe48dc87f70fea1fb46c198ef0cfe63642fa869f30ca061c9d492c329724ed43484d839c1261946c158dd97ba5db644f8c68acd731946358c611872613c6254d839c124d5c06387f50fda360c97882b1113e52e26c1c7f507ce1fb43fa80c72ade5004c6a91b916c6131c70493572caa59aca558d8317ea5db461b8ba11846303421491be9b0759d47338d832e25399e44f8bd69b07360c60787cd1736197c73358d59c121e4445988ff1ede0ebcc32972b0bb24d5c06387f50fda1c14a5c93b517da2a2e5458690a76b4d649da95b9155a26eca9c96750c3e5f6644f8bd8a973326c6518c8d18d2311c5d88c592703187cc2653578f2246a69c397b49c1346e470498d50cfe46a489198dca3536354c7087ed0fea1fdc8dc8e0931ee63cc06387d30de659e49c091a9191a5964a5c8e592fb146a637987ed0fee46e40638e0931aa4e04c7087f531ee63cc3fc98df0bb263649ab91a8b1bf4d64c7d93b58d3a43ca8d4c0150cfe176476491a91d1a4ed40c0859b0dcd4d5e704833d0de61fb43fb91b9018e63549c0867f31c21fd4c7b98f30d1663ecc6f91210d661ac438d918126ae0d9410358fbacf24d64a5b8aad1c4a227c5f1908f12a22f62a5bc8f32afe52da9c0c67f118a0cec75c8f7d0bb2177c04298f927021b9c2e885990b3e34429c0c2ab06762314c7d817d029e0fa43609397270163ee3d098cb0b4650bac7cc18302f24ea2c6ad8e10fda1fd48dc8e09018e24ec83598d4b1c31fb43fa87f723723824c7b98f3018e1f4c1d28dbb31e259e4c6f98e1191a31a4b2c8c4731d7389c62c58e1acf263aac6fc5d916c61c5445c58d59fc66354c6f9359113e63845ef58f791fe0ac4961906b31dd63d608a8bacb1e71fd4a6056659782599463058dfb1be3162704d7491c1263c63c784cd2f6a5b942ec8049236138263f687f723725d24c7780c70fea1f4c70458ef926e19fcc76c1dd22b53826b3c82b131da326c6518c8d18d259646238e0918ed63b6158967927d663ae44f8be717ba423c5ec8bdf1c131a3c70457498fea1fb4ba4978f113e63a2ba4d2c300be5d24c75907118562f5c5dd8bf106f625a2c75d7132e02227cac48be2af1f5e3c65158e9b00a2f4ac73cc510eb22efac72cc77186607245d858e39be6384461058e197ce2f745f18bb5172e61445ec58df993632346348bcf18ee311cc288bb0b1bb024c3c784cd009246c4bda58dba956234293ad27501f9551e0648130aa73551ca9c8603141203645cf58d98cfe52727bbcf77173a2eec1c38bf0ad5730445fc8c27174a5aac62658d78d3a2fd421a8c22b1ab1764459871516c53bbe6448c1518c22f1c5d48c2b18de0c6489845e997861a3c5e04345903a38ba063c7f527da1bcc0aa85db0ff259a42f490f5265e230c8dc8777112a3bbc1a280c70be943d646190f521be0212c3bd21730ee353ac67d23f1319615eba29398af6722949f641558fea1fb4ab791b902aa556e2ed97b2a3cb53dc3ee47cda3ca302a0aac7f50fda556cb3488c30ff246e43e9932f0bd21f340aa93f921fd05568e594c10bb6424c158974102aa5822ba0c81d30ae31da3e6c7f92cd217a499785db0fea1fb4aad91b9011e424c28187cd2e82328c63b8c8d2cb2615e62c8c4725de) (ReplayFast.packedGroup 6 0x10c18c81c9131604444ac811b25362b9495f8347119e103287fd09b182216ec48788510cb62b4c5b08b1d14ea29fc54084691ce22564937901306224aa45cd81c90daa1a2c3478693181e43fc60652a98a16148c91083ab1b2e5632910c52330e22ee422e8c110cb62fbc83d8381255e2f54ae48471181e48841f9955b003a3072937c50b08ba304448785230f9a1b2c30b9871181a2ee4375831917de41ecb808476a137142c4288c110a461a5c41192a9256a5e74b418c1314ea29fc2348e7125fe2fbc84d87cd0756365a84dc8230d2e11a497f8bef121e148c937909b181a07243758b9aa56b2ee441186970a16148c3b196830e0e29d45cd846925fe2fbc3758c0d0c2e49ba954cc110d2e16ec285890f10a2148c3c2987101962e6c3e68c0d039249bc95450138d325b1272bc7630b760c44b668869104a25ac95a4db58f06178414a433f867e14aa60ac39900861bc46ca8a4320264a6a352c6a51b692d1e27b95208a47563460a8e570a4636ec1d290a118222c0460c990318161f342dd99252aca357c6bd8c1f11fe307440e97e1168e303ac92ce570a460e9445c59238f1e3412b0cc9292919472615082df28920bd419b4523983e148cac68e572c32647460491c9291964763c48d22b1e355ac6ecc4c72ba921e60dc8e4a8a473024b0c8bb93232306418c8bd5071a305443c8c0b0ebe30442918e572b1a307c40e91c92d06307449d8a8129563f8c4ac8dd8abab03d48c048799822148c72b96192b1a024c83584cd0f1e2e6c02485310a5a07242d7859b2d364c4c43c8c1f2baa341444786f70a12424c6b5865b312f1a2c9bd569b899a5a6c2e98d050e4a01b4c4b4e57982a58645dc991918321d645f7958d17aa307c40e931d1812640c024991d1822243cc91906b099a1e3cc78892b0a62305c92e8c1d0b5e1f5c72b5923b23a304460a961917722fbcc8c8c1917aa307c98e8c0932062e6c1bd8759046a302cab287cd0b7655ac25c91813243416406691f71419647660a961917722fbcc8c8c1917aa307c98e8c0932062e6cac6893720d6302cbd28c0d2ad6075c8c0931122920d7298ec81d12224c72c8cd91b17a958665ea9619181a03cc1ae5619b23264745ea83b317360ebc6048c1517de646c60c8c1f20f6244440e9618b23f5ba460f591d9ede5632c8dc27906b96466c32958c944f3c5c55689bb1c4a181c5138ddab22f046408d80cd017a64568c085f69ccb1a34732932c8a4724744928522b21f12e4ab5590987521932c82d6f51735148e2918c1cb20713a4a4657e181560ab448088c30d221bcc31f9609acde5b62ab2cc1f121e302c3618c0d2c12185c60e984d02ce303aaaec7571c4d0a26aad83b3117e118caa686732b824144b3f8cc91482107402082d521020a24023912ca39311740aa91c9182224a433e8fe3116e22cc8358585111617cc3a895038e2a133c47681872a0654c62e8808d0b3a55928e4cc0f182a30645dc8759063220748e4845d2a622abc74a88672d0616bc3c78093099a36720aac8bf08c6055433985db0486054c4a7531d871a4c72a98c68f296d511e3399530a7af25ac51e8666a75723b410f8edca5eb209421b88f4a53f1dec072929e83cf0e9c0f352b39812307c8e4c45d288e4bd4488852384f23062193c7650632370c8f990b912d64ad475d427f8bb2452491f88952aba02cc0fc81ff2896033433e85f30d161aac35886b30c16472400992031b561d249d5874b064e0484064811d023e205cbb482f904fe4f5c3d284c90a463ee437788ff290e4aca9ebc67d1aee2a8c47288eb20f623fc1f988f7155a2acc4eb89592eca226c7e193d7263e2f5abb2cbe918063d54618555d8bb2452491f88950cfa17cc00c939b233a12fc25484c32512491c7de8e8d1bc64d1c49486b10d660484064811f11d61e94009806f2e7e092c16b827ea47f1bec37e952e9a1301ec35586692aba52a25b5c889019235dc38e84cf098e2dac03747bd8ef6222491f87bd1a1105960b28ca0a29b2234444821b22994b6e445888925e505963a58c99111a222c4449909188a1d9c3ab877119162f3496d816504c62124c818d030b523fe41d39495095e39a43db92c1a14a5da4960837482cb63f41df8c99180610ec0b284d3321a324c40d88f5155a26ecc828c57188a222c63388c90d3a3ba43008baf19564eb63a8867d0192331c6bb927116d75f9c0624165b1fa10ec62b88890e8a1d049d68229102e331455689d717d245ec7ab80cd175e643cc7e83bf111a222c444975916d60234ba888bf16a603142fa80bb0d0e059296dcc99321231143b88bcd0eae322c3b3874b11162224c8797e118064b6cbb28e8ca5b73264649881b31fa331455689d70876223444584ff09fa4b6c9ec97cb0452091c0098355230a3c640d78be901760df40628baea5b7223442592db0116222c4448be916d622fcc8a8f190d7a4524a458d772de649c2c8ac0cd2c3a0d5c1be8baeafc332646228771179a1d5c64587670e96222413199030dda16a4bb44d09911234249c897e09a13222c444808d1a1246123dec88d1112086c123871f0f7a081ac89c1b327216446649990f917a2daac86c8bd27d900ee01d814d829a02eac85c3a11a0564263a5888b11124bcc9f9590798ce641645f8b6ab207322c444874b0ee221243a259018fae))))) (q (q (q (ReplayFast.packedGroup 6 0x550c09490acaacb275c67355439fc61ddc377867d29a154862e8857b00da338aa8acfd12e561ddc7f188b7024222dc1bb914929a34b0c02f889f17c656245e94f0798a658e47835195a32a2ddaa46c8212d214f5e5e98bd9172e63045da49a9825226a29dfcda10ba10e163eb8384a5ff550c62a4abf957e2e5c1c38bd2a56b12a481652b3845238c2954c78504c52be637c833b31a2231457c816316ce0aacbb8942f00264fc477a526f9c22488672c9014a3d7241c6034d55819a35528d2c0c102ed461eb0e963e9e7710e479d515d8d6247aa729c6b31ca543fe2be927ea1a701ac2e5857d2335426e45c908b875655aa82fc041033d3f2e02088b29ee716bc9bd417382e6046a794c6b10d66004a75dc2552e42433a739d0050b2a1d1a726c15907d92b664468ad8909f21fc7af884e9a3f38a455d4c178cf63b22609c5790b9d303e27e84ff30d5112e225844d0025302e60581ab31f5302e05881ab002d027636786d10ace0272604c92d23492fbe45e897e977339cc1b64b9baa2a587258ec77b2b892b4e5ea802d1136306a418c831063d2a1e351843911ed28fe0ef8939150d233e4948fdc8f9b0eac58746a98f0639347ee45b587523612291c0c70d52270c38f4087874a28fa016cbd53236148cac68777005a3044bcf948c805b306404388cf00922ee4291958d0eee16d46048b9b005a1b0c1ae8c0b0f9a2a9e2db8a0b982a2932467c5232b1a1bc43bb85b51812021c5cd948d04f203ccbcf8c0d1822647c5f786c7a6d20934c0f83a90096615a354c6f921e9198e49485848b6b2f5482f8523291a24ac6a7435d8eee1334296853109ea5a6a043cbd50a46021c1d58d9720bd021e5ea808706b916ce1048d34810f148c043958d0a7761747ee4087810e23fc7e892b2810f148c9df8bd506ba307c13c808718122fbc2919871086a572437c88bd2b1a1ddc84087f5306659bc38e86732ab6461a250ca0b13e511d60d880fa888341dc1ba402d805a021eb0c8086881b1aa408b42db8aee63fa043c5231a9e5632016c02d32323062016cc110cb6148c60f8087005a198c32e8c1d181e176c45f84630df20b6c5f793d10a9a59fa16dcc11183e021c016865d181e198c60e8ec1081a237caa68b9b08c6031c0b38c09117e214432d82db2dd22ee460685b31ee510362918c11183e243c043802d0cc6307432e8c0f117e176c23186f9112a059c60488510cb6090c475815307e62f545f7907b05b62ee418c88a10b22304c11487772126170cb2942db983e3044291878530e2032cc8240878cb6148c0b586650cc23074607816708c61be400e8cc917aa107416c96d920bd00b6291840d181200b460e892b1fba1034604802d183a24ac7e88b9b1822059c607868f0cb63f2c60b88cf1772243c4288ad316c2302cbce87cd0b76010c04390590a2e12e42509121181a621472787d50fb62ac4738853a810f206c607868f121e2a9c506402d881a30244288c110cb6148c465865f181e176c043802d076217d479485f2810f232c32d9093286500b65cd8c110cbe303c2ed88cf1772103460488510cb6148c5698b61163a302cbce87cd00863aec5f7838708823034a688d1f08ea305c40b86f9005a481405e8087242615342a58229302500b62918c110cbe303c2ed86f90f9a232c428865b005a1ddc16d4441870e010c2dd890f0cb63b2489080bd097241645068a17142611a44c58111149a046c08b86c7088223cc47b882306a616d418a826e9d77302c608865f181e176c46588510cb6148c1d28ebb1d924484794cd97117244b4020808710193aee608865f181e176c32d8523181a347c60b86f9118643d486f915d0a9a2e0c8694d1f8fae62125c9c8c321ea45742a6978b21a5233e2068c090a461e141d78067291911d63498a2b15350b6e29188171036305c37c87410e86134c11482da881b2144608852308ba10346058783116624ec23a8b9b0b662ee49b480cb2dea2fba2d9cc111736072442885230f06243c5698b1d04be0c64024866f181a186c3498bd50b66233c2d786d51a3e292c40b881b1376305c37c8f290c01233e2918bd50f0614c4266905e8b670c640e4890f14fe2a0473889590daa2b9489d8401211511d62918b0f06ee1174487987107562ee45ea8bef20f60c6423a88cf0b66208c5c98aaf1d2a347e43388650eca1f4c8578c12919f148cc388bb90632232c4878ad316c22c74467847708e21b1c2008cd7197e08c471548cf93e627bc4eb84691b7e4abc11893d688eb11742918dc313e6275c6df955f086608a40668d1f1819103622e8c11121e148c2dd909b21fe1034c388475119e404c30b926f181a1bac5f797011d51233e291850b10a25e74b41881b182e1be448785bb17723aec3e98825102e2b4c5b08b1d1cae32fc6098cd70eee38c438f82b70b2707d411044758a1630444288523081a61c4bce90ff2d06206c60b890f0b762ee475d87d30632426c22e865b15a62d8458e8a4714a611a44ac922107563f8c6cb893b182622f472b88eb087207041f98474881b43fc84d8c110b76142c22e890f10a2148c5cd804b0f9a072420687850196303434996e90daa2fbc52383a908d25ef4727980f182d10362dd850b121e21445698b61163a2ee4bce96831d76010c412840d14a6285c80985171cae164c79e440d8732) (ReplayFast.packedGroup 6 0x359432b91c500264be4758403d917a24a401e45e38bc6183430886b32c912d3e3bb8b4ea2ef2fe463c908319893fbe3bb8fee972716d4bdd4a718752340c26097c314e2093449d90bd044a1bc45c990a499db33b4afd86530cae168c0094ced82ba33b26e0c8930be51a86543896b241645da31cc70b0c7218cc0a486a11b814f1630f92a69b37432c7964b058bb2232c6cd8b05198e54bc2fa4d9b8bb2183c30885a7278a133426384cf2302012c94787771a9e191ca0885f5291602bc037893b1b36004ca7d95c8a8231ddcbc2893aa78b176430785f316c64cf445c97850d1201b42c0857919c61c94947827b04414cf63bb878f2ad52c162ec8b050bee2d8c948952e960b131c07a8b050f2249b644f807a960b131c07a91ff099e15544658b05127548ee73894be960b131c26685d9261219fcbc294d11d191c3e5eb91fd18621bdc37a86f1111e17dc5b180c52a5e1c3c58287250f221e3c94797aa960b35dc582470fa3fa30c437a86f7111e17dc06285f317ae1c3c45c83b5043e3b7c58251fd91362f5a52eca5d2a1945ee266878f0a6214b42cd969aa0f3416428b84b909a62d8cacc85f69edb231ca084de1959a1a7483d96b915a132a61bb8ec9198e32a469880c4999f18744848e86968f137c30f8fac934b0364269926d22f520d63c1814b111e03a23d2d02d0e421c740fa886b1c61189e26387228c432edc5f9922d17e102860368809014117fe46383f085cf41e407691fd0c190afe114923a84ff349424d41978d7a06a409887771002551cc1280c480f72fb40cb8bdd00f62fac03184a117d22e5c5e98bd72e022ed49e285ff211e474c6048bde832f01ec5f5806309422fa45e98bd72e022ed4ae28bed278a423c8e988170fde521c84086f32b6101ee2508e0480c712849f6807b09422fa45cb8bd717a6018c5ed862101b22fb4c74890d1b71018e5eb84a117d2189c5f38921176a1dbc173807b172e2f4cb808b59162a2fb4c7493c5267a17fc40b908d104a208c5ef86f9117a09fc0cb8a95151a2a646ca846912b223dc543868b00fa26940318bd900864a6c15f8e1b042e08a438287a50e85018e27b8de100c61d2213fcbe90c522f64737827f1321189e173807b09422fa45cb8bd317ae5c045da8bed278a17fc5e9881717be521c496924114a208a491d8bd4832f39f40cb45ff97ae24345da8627255e2ab46be943d113214445f042e789422fa45eb82e7121a2fb2173cbd3172e12845f4807b05ce2f6c4ee8a9917ae5c045da889917c24fb42ec85111c2e17fa288c76f0ed21ffc5f342e793b626547b6869d17d901ee2508be9172e2f4c5eb9701176a2f745f6890d00f61884b748bdf05ce277454c88991cfa2f8489a8bd885cf2f4c5cb8bed1ca22f5a03dcbdb09422fa45da8bd317ae5c045f693c5102e63a45cb807b032f2f64861948680f72f5c5ee8bdb00f621442f08bed121a2d6458a80430ee6385c3148a8d152e11a44c4883517ca20bc41688f70d16065c30782e70a2120d6666846917ae2fb4486872716b22c543d382ef088620d203dcbed121a2f9c6eb876f17be2d1c03d8bd9019a333c70b44a189422fb2b1cd6e917d947de70d91f7136112861da84a12c3209e4a6ad4330fc31e2445c44a1876a2e5c5e98bd72e0263a45da8acb162a1c9c5878bd922c62f7cb7486250fc2365c8998d6317ce208c89d85bb0941458e6cb9163116d4f165cb98e917ae2f4c486896917c623d455689d71afa4c7c67480cd17b626449e28bd88fc30ed45cb98e917ae2ed4b1c94d517ce244447a8aaf15663a544ac913b17be365c45b8be12b2a24a43f0563997a62f5cb8098e9176a2f8cb1c8beb04f25862b1ccbd3046a6202b0ccbd717ce2444aa154d5876a44ca10cc21d0dee012c07c808d01c61ddc6cb871f076a0b5c46c824704315346025918501ea02cc50d95c929820334a6884d32c323a6444f907b29a95866269889f17b22f9cc748be52e662f8aae4c7770de2365c9c59789076a092ca8ac21f0505534664d978f180a0d5c4eb8aad2e8223d490c8c8d102e32549c591b9053a1f2a60bcc1722c724a4a194c178bb20b6c8b1860d0c221acca8a94d12622305aa8ac5d922c618343598dbb2a2a5622accd29125d2536aac4c2db22423b2494986ef27ca63fa8b1c8b32b1217648b15589916e22cc16d9589095217c48b08b3300d64f942bb919b090e23b4a1955898bb217cca8ac67d286553462ec860d0c221acc65cd3112c9213442fb42db997224a445b8929229219f409486ef05b6448265cd4330937176408a972b1972252cbcf88b9116646ac961837729a21bc493c928909fe4efc24d865b0db24c2430780ed2c3a004cbf3821d04a21f4cacc8e31005a205cac4891b97b22f5c5da8beb0ee2246a24dd79f11721bc494485d924f213fc1bb91ab12965cac764951501920314359927100265f9c10e82510fa65664718802d102e56245ec8bd7176a2fb43b8849aab1341ec016889f194630cc5e78c051d52400aa8ac60f0247048c37354d191720ddcbcf894b29a132e6b95804d0bb2545447f8929126e22c465c80ef2b11563616883ecab131ddc02f889f2a872f5c5f18bd32e025622a90cbd717c62ed45e99701046a544265cccb90c1d54563bb972b0bb222dc7e883772a2a183c308928f0d62038c28180192a42)) (q (ReplayFast.packedGroup 6 0x118c5d9927d009239829c7d06d193a118c5d9927d00922f446358c7930a23124730ce6117d949f618b80f31892316c7df927c9cc345eca0e4da797662fb41c9892b191e316c4598d61180e32bc53188a113ba3214730906b267a03348c04b0381ae034c66042f985f21ddca0c42f988c641b405194df186a31e464e8b03062e032cc388c490096316c7df8bb30b760724afc8c07075201960328da705f25ef2581cc79193a2f4458191ab176601249c793e7111e17740b1825317da3fe4450835d19094f9e8d58bb3268631249e79418a6874d0c61a538f986a31e464e85d90cde31249a1c771202243fe3b08a7e9607327445990ff16054ace3b089f6a1ff176445c8bed076a22840748c85009a1bc45a78a552b5243fcb0e81210bea2374bf38edea1ff133c68a86bd035204c4aa38b6b0be2341a581cc0718d631e47df8bed114232145818b0f0a760ed2581c6f117da316c61a8bd107020c645c88b03169a3124b2987712022185c53d822914f2198432e89b513ae26ec1348433224a082c1078604a14f12e47f7506d80c24fac695c27f00c2328ca7d979e8d43118c651427f9a5609fc35094fb102e3aee9178ddfa79e13340b181f51ae51d861cc80430ee2072431285bb13121a6c738811b20b216dc05e8dde8b7f1dc43a0874309a608a43b0427f8b7e01846248ebb17a21dc4841827f18b6185c2dd8a150d4253ec40b88b3211a24ec4508463190a3efc3788d272ca6134c79790a70c013aee0308c49210609fc2df85bb142a537c61a86a129f6205cc38804b176607240328c071ed6118c75d4f6b98b63efcafc406580ca4aa412683a91b4e22441b682d30055285603094fb142a0ebc0338ebb97da01848d14a15a9f61a846de827f0b7e018440b8d2b0de2349c3a184d304523aec1bb83a514293cbe39081f520592856624908317662f4462d8c070b7618943b8804301b20d6450a85169d771a846cb8d2a9b7b0ec445c4d2b80c22fb4030941c84ff53ec13f80a300c2530213fd4fb04fe22e2582cc2d188231c42db8baa9417176476490ff0bed20d621491be84ff20d413f86a129f6205c6de806119464b0c4d788b30bb2282c60b86f11a4e1d0cad493bf1a5634541b28ebb208a3b249848b05043217da75dc3652a5e4c440fa81a51ae617c43734d2b8d664f9c83b824b0769282e0a589911cde48fc36c8ec8935f24ec4594835902e53ec03086a104fe5e7c1bb85bf17da30d45d990832c7603cc37890c31a4e2f443a18c4909a608a43128771008616ec3b0c5171a56386a13fc6a129f6205c6de80610dd60ecc13f84632f3e22cc5f685d9114232143788d270e8613fc3b0808b25aa37d444a88d30e3d1d8635e80131a2a0944b0e427f902e1a8441a8061288209fc3a3c93b1a9d1a862df8061271d16fe0308c9c820f1a343b04061a9f60d9c50598f52686326c231972100c2300408385bf18aa036434e860314622774bcf90832dd241b40338377211a3ff47ab8c19084e5d822dfca0b2686326ca7d979f00c2045445988b90196143649583b4820f282c9a18c9b31ea04541b394fb2f3e420c312861b1886315406580490cdd018650593431936118cb9098f506ce53ec40b92b31ab641b4bcf908303921a3c8469569183201840838427089e114447b8013156239c445c86d106c6186c3a384ff18a9041e0308a0b2686326cc7a84632e4253ec1b38d5b20da5e7c841908d2ad23064460868f03924acc40b850d18aa186c3688a4b149226ec4fd81068a1b0cec6de85d9280e03d4a8b84410c21041e19d8c551e5e3ce4066863509a63bd409d8ebb2da9018650598f52686326c231972129f60d9c6ad906d2f3e420c846956918320e3c34781c925660d34648882d105e2e1457b8b410e4e196c330865d00c21a8454388f71446250403e8427080226bc7b58bcb0626083c57289f313ee26d44e789bb1ce20d2c05e8ec918aa186c79c8ad50daa041c2df850d204501861b394fb14164d0c64d979f210663d408a944d00920184312861b188619bc62a406194160d9ca268bcb022a012455689bb130a53ec9a18c9b2f3e420c32d908d31ea356c83681c92b9231543378ec900c25df2ae4ca0b2686326c231972106ce205c79c84d31a4e58eaab4d5691b1d4ace5059343193653ec47f8d592f3e537a7dec8c70059282e40d8a0b26863252505c81b06ce53ec40b84631f7a41b4bcf9083256648f4ae48a0b26d24aa4c0f804b0dfa0892505d4fb08c63ef41b3979f21064accb90868f0092282c846835d2c772284bbd4a0b90362f2491e908320da24441b3977d2e0a18948378a0b2c755726c588bff2b3e2accb74895918a644ec0658bc8a567118cb90836729f65e7c841868f1f7a41b440d881711720ddc1d58bff211a22848378e2b0de24aca7ded4fb014526a649488b70cfa23047de8a890b0a17ec4d49346a9f75724a7d8366ae43319440d8c62ad4363d46328c732d423152b7ad8f518ca31cc62a8be72d433004b50937ead8f5edc0628130ad8b2f945e48c6317fe0decb63569197ba2e5c5e99683a6fe388467455c9993a4e3ca7dc7772ef6228484654d18c3e36e2883c6250d1a439c8835411913a2f12394c6250e514e3e9c78c8ea5f31c342fb505fa0be22e2758c8c306764a84758529dacb23232758c5db1186634486f929d02be) (ReplayFast.packedGroup 6 0x530476f8fa6808b587c647976305f232740aa825f0e0a1d34a41831726be22f462480452982176cae0912d0c9e195cb3f8f8102ae344467d815e808b316c26f8c9d18f216ec30b8c35169a2e446358fbf08c24cb475381c1039228b4410881f0089587ebb18155019603cc3c894409d8348c47604e638d16587cbf9446198f231ac7df932d1cc61182c96c54d06853e9e63c8c6b1f4e47d2734c4af10d612a473459198ebe6462c95c6f32db133065a28afb198164a6a4585f8b24f133cb434647af16191a74dc28b03fa3a6c1e352f9911e4be2c92c3af1edd647e55f8bb706fa2e5273bc37d1ced43d637990f4b237240c5c8591989be209c8d95905918e4cbc32191a115223452c81c4bf252217daa60c673298160d699786753069635e1a183eeb1a73b1c46392e720a6195ac60c7752b8962c67378991036603e2c45c71d2e62204ac40c7792b8961ae2fa85f730c61342b0ac8c52c2a239285fc5470ff619dc85f41519d8e062c0c381510a9a02ea6d7d3ed290e19f466346af918e19a40ae86af1b5d60be4799015198a1a2c5ed903317a55df6c4d8cff25355d2606285f6ad4b006438095c8ab5f22fcad7560b9b9e3732aefc2d9030e01baa0eca4111d5506637988c32db2270c7e5c5db112a07e405790510bee24ec7e553eb82a62252853c8bf2a4e522c9f092069f3b22fc763815f0cae582c676483b90763c0414e8f9c9dcb23cc85388f49067577c41984371dc94c1649b8fdca3470a5427b8e010bc92eb65d68c2f1802379c62a50a7b1ae4c12265c5c7099614c2831cbbb17e230ac8388968a023418c3e34f85b03a10041078a79139e0d2a66cc759155a2abc7128e9527d2607466c4e158de642043fa8ac90e3a60bc3e74bd18f1e5e7a0a6d18502990556bbd815528325d8c17c8a838de61e3c4f687f51a09256e45e86871dbe105419d82a31efa53ec70a83ef2ce61c04287c0ad0bed0d1e4628343112909f63c185d9052905565f6815523460be2134c6f1311505565e8815517660e4c62480432ef631e49f58c5b0c2e507444f8ca304f24d7c3fa8c9d186a537c13481c9142e262c088895902364a6c1a3902084d305545d9977b18f231249f58c5b0c2e2f441348c9d0ee216ec7c2827d20b109a63798bd1189205545d980432ef631e49f58c5b0c2e09a43c4900726262b2425c84cf0a2a1d7c64788372742413213ed0a7191d09a626984df1506323a0aad7632ef605546038bed17a20decb5293eb18f2312462d8617193a0be43b885bb2efa61ac647827d046a137c46288a1190a1bccba482690e465b6425c8fbf12b6143a134cbd1186a0c643b88209159209a43e489b5102e29e4808585f8bba17d42f980c919f7332467d58138df219cc2ed955b2a9a3db4ae08cc9217e12ac1a1577d85f24d7ca6056a591fe5a9417c977d29bd5a9613c985f2689332eb52934482ab46ac0aa82790f1251020aad77b302630d48d5874b1fc623fc63c8c4927d6316c30b8bd1193a0be449d85bb063222f4c358c8f0f3e5b6c26f81550de631ac9968ccb145a205c50987c90a1e2b2425c8ac4b0d70be4c358becb04b23fcc1b8fd12d4b09e4a6f53eb97da5dec9f58ca304f20be43d388a1190a5a942e19703304909f661a802d07ea09f2c35c8a1151561760909180b06f23fc7e89344b04b170c3bb86f30fea22f413c8faf0bb23e0a230cc79193a537c23058139abe24aca6057e183920e6408c57bb874a365abd5cd971d6a0ed2bceceb52ad532e62ec8e8d0c2206cc65c577d9fb20ac2bbdd417193a09e4c8e9440ad93172cb64576384f253028d1c27923455d0640b8e30a82f214417c9417190a5c84a604a8b97da32143bb8a8aae4b03142fa4741918a634419d8f7d02c60aacae496730e815c864948d8aae0b12e40cf56c98cf6466ab3dc1ad31f558ee19d8f6cabf3227c6e655c98f921f3c2d2854e8e833d9ca7d4061902e0184c1b8740a4434884433550987d25424aa783010e8553ee1f48451089e004a9f3c69128654e3e44f9618a68724cc6f5527d811e022c3604d3b869a2f5c5f18bdb17ba63a45da89072e4a2b3255ec2f9022a41b4049878f13da3ffc69d8c3325865e3c58084cd11ea2fac1d98ab3179e017c4ac90af279e3aec6b99763221a2af269dc78f13da3ffc17c811520da024c4818b01099a0ecc44f8bd317ae63a4b0c8bb511ea42bc9e78ebb1ae65d8c55997471116224cbb48ac912b20fa469d802c957b00b4ba3888b11265da455e4e61b1ce18f26d3c9371e9927b68358a592dca24ea17cd41905f25304494906b0cfa22cc4f697391ac2161444587510be61c5426788ed030e54c48cd49ed85f2530449488b30f222f44b3d8d4f191e41ac6248c97193a301c4f6916917665e946d34a59a0d62c0449d83af09c301248bd42f9a98231e464e906d08c60be4647927d09c22f4418b80f31892316c7df85b38eae5942270cc8f08c631e464e906d0eb2296462d8fbf09c2594462444e1a0da13a42858c9d0eb230d47308319282e321458096c9025616cc2704a59993a13a452c8e61283246f63c784cd117204ac8564e6184be398252ccc350bb2323c3ac825f18f231240268a59180e634c81a8e4b16c646f293ecc9705f2323c2318c79193a41b45d9927d17a24e3c62d85d927ce31246d39342a7cf0be4647906d193a))) (q (q (ReplayFast.packedGroup 6 0x179427b82e69e4f1ffc6c091969cbf13349c38b6280ab0cbc55187ff00aa22246c093ab0e3d33ee37e974899bb19ec8b944b1911e12c25c0d387279d2df69c3909296c30cbc1d68e5e9333169c22549498d262e4204ace951426454440b826b16aa025404d881b103a2e045be824d0df21d2413184d30f0e145c5b4439b82a612fc6e0438986764a32135cb5919ba01c4039805100ea013c029826b1ad241345c68279170a1d641cd8b75172220744a48dbb16ba2d6411a8999071125268268b8d07362dd4494826b00122dc4038807300a201d402780531ad209e45c28b91103a19f44a487590132026c5b297f3244251045b68b7905b64484ac491ff01ee46021cdc94916d241345c68279170a01c4039805100ea013c029826b1ad20e6c5b88b9102ce118c2ed8673103a243ca208b652cee2de45b089650de642fc9a3439b96b233ec5a88393073533ee361825f129201345b4807100e6014403a804f00a609ac6b4904d171a09e45c28cfb0c2e2db42748b651e4e392e2ec90351c9606a4bdb4cfb92922da4038807300a201d4027805304d635a48268b8d04f22e143ac8cfb16da5f6caf74cfb92922da4038807300a201d4027805304d635a48268b8d04f22e143ac8095013613a45b297f319f6145c2698e3f1e4f2d7498e8b9099f7025c04d8a171426044452683890daa2d74635c68b20690e6e4a48b6900e201cc0288075009e014c1358d69209a2e3413c8b850eb2025404b8b510c4a61445b6956b0736460450b80cd2a5125265c8894916ea01c4039805100ea013c029826b1ad241345c68279170a1d6440e890f22a229d4234944116f243045418b7115e71a3cad24949a09a2e345e8807100e6014403a804f00a6520a431c81d24410e6e8bc990f2bdd0e26038807300a201d4027805304d635a404c809506f6609a14ac949141909ae5ac8c8517120e6c67d8c8517120a545b28b5904d62234448825f012e026c5c2906d2fe622841c48b7903f21ddc81682210e3601b4034904d171a118c5178d0716e224a432d8b9116ea1a3c9bd4389990a2e2467d8b85052a2d945ac838904d62234449889104be22848448b7915021ddc4ac969707ea2d84a0f8eb918d60d0a27ac1f904450a565ac8cdd16b20e2413588931122014403a805300e6013c0388cfb15e6026404d8fe516a24c1427a8b8520da64d43bb8f2716da252c14a8b7516d264ec3129075041235cc38f84b90fa645e4ab188629e4f02646a7892b126e2e445c68b750fae3c9a982c4f504be3f940248b850ee21d945b48b79260a45ea7f2c3b116b2365cc9a4fa7926a3f9263cc4bf0be51b3627e85e287132d641c48b89071a2d94366892b325d1b361c48b8906ee64e445a426b80a2014c038807300ea013c13597271f4e33ec028805300e201cc03a804f04d65c9cb0f82090d9a31e43b28b8504f24c3263cc05100ea014c039804f00e22bcc04c809b20ea26d453c889d171a09e45c2906d0faa218a366c6cd32722d62135d61f041233ec1358b69190a2e243bb8c79170a41b43b8993b0d9a41d2c9dc099013626d453c88672ef723fc6a74c79990a2e2427acb59073709e4c974389872a2d62135c26b0ef21bc46ef874484d731e45c284f716da1de43788cfb0132026c26690af2e621f4c992826b171241b47ee909311fe176c4328b7114ea11a480a8b9084d742bc3e98c79170a13d4b0f82090132026c3b7826b136a29e4bbd886884d7026404a907504d60ddc1c4839b04522d745b2844b06d931e663c8b89326f1de47ee8ebb10d642ba63cc6f12ee631e2b0fcb592c3e3372c9ac07500e601c4029804f00a264dab0fd04d171a2d64c9c961f2f3e2dd2b0fd04d171a09e45c2961f326964e6028807500a601cc02780710eee64de4509726b26b41345c68279170a33ec2318b7116b2014403a805300e6013c0388af3211229d423488a116f21bc43bb871f326a2db45768b90b26b1ddc37885d9112a234c459508980a201d40298073009e01c4579885120da026404d886522a21f4c3ea874b21122de27a5cf4b181564ce4838b90b2630e3423c592f913e2e3267dccfb32272e34826c89f16b13dae3f690fb0df220dc78087cb0ae24b948264cfb9ed651045bc8a3532262d944958cfab227117412f8f6b28822de467d8fcb8fea420445e86f904f25c8470a8ac919a63f2abf9c91117215dee4848b90ac3f243c5c854c1921e01127b5c05100a601c40398075009e3daca41d727288322845ac530d913a2e3295ac6f909fa1d2430699130c213e9e44c8b889ed71ddc67dcc851711337644d8b88990b226c5ac4c79912e2e32635d2b526190c6e8a7831a989331a479c8c588cd71bfc2a6937129ca19aa410c6f3018e6204682481f865201ba2f3c06f2612372218bc92911690be638e871f099e086c10f979100dd0116bbd804482ab011418b8c8502aa179c17c415582aa0114334846132560be6c8e82f888c3086c10f92d8862f01140cf86690e0a4ee489688c32cfe48aca20404582aa31e4bb18c9d05f20114c388785289a485c54588b31766032c60383af0e0a23fc61a893b03920c5c62485bb1ed6570489696a6808b5d8c17c8c9d18f20554647961f18b6011464287910d221bcc9ab871f0e3a312410d821f0972131c26788b30eae058c0378cdd11fe522c50985f5149a) (ReplayFast.packedGroup 6 0x26a4004907b1b722cb2109cb4d12ba2144285811916520a5459c8031006600dc08182130d161a743498b2d1662067c33485db208a12e405e86070a2a285c4c5811706ee432c82f8d971b262c5c40646078e960e0ebcf894884272c5401b8119165200cc3038a2d1b2a257414a8b39006a00c479b8b1904262cc46dd8b21289a0e3c58887711c35084e01b811916522d34019860713762ab45168a1312ba142c14a8b39121e3f7c3b18771166a2c4471d981e82330e0c5908213161a2d245888399052a2ce408c8fdd164a2d1459a876b006a00c42ec896d1682305c70d8b310ec226e25a4c295167204643c288b287070a5459c81191a862c4408c8b150706357c58c4383968a0a5459c81191fba2c9459a876b04262c341c991531362333401a803306b1084e14a8b3902323f745928b45166a00d401880330dd62c6458a96ff16220dec3b5821310a904665a28b35052a2ce401a803100662d2413c892b16822c845b88b2d08c61be46da8b250ec60464375987116322c441c091f682332d2413c8b41168a2cd414a8b3916e22cb423186f91b6a2c943b185e112562c845a88b31006200cc586862503923f7c50b898b2fc20464588838317262c625b8cb4912562c845a6827916a22cc447f8295167200cc3478b71164a1e0c45c8b151eaa2c649b5866e96e32d244958b21169a09e45a08b5116622d1459a8295167200d4018876316e22c34375987116322c441c092af19fe386a5b8cb49169a2d44598868f12562c8413c8b41168a2cd438380f316212d565aa8b3496d3117449d4b5192522d265a48b45113a2cd25a2cb1516e22d1459889290e9d2d165a28b69074a2c8458a829516721bac58685b516221ddc37891a3164a00c401986252fc2261c60a8b5116812dc614a8d4f16712da614a8b390eee22cc14a8b390eee2da45a4979f16622dc45968b19006623fc4958b4d16421a3c7aa8b1496e30a5459c8777276625225a2c2951b2e2ce2397cac90f950a565958295006a00c401988b3116e1d2c1bb872f14c604444ee835916320e941d48b21162a2c4470d91530f122d02595cb2b16892db6358903296cb0e9c6984295962a0a5444d8b4496a309e43a74295969a2c543a78b15052a2c4401a8031006e09e44958b41164220743ac838d0e622cf66808e1a852b2c5414a8b2901e61d3e44f8b48852b0a545a64733a12a1a6e10f8ede852b1a6c14a8b2d006a00cc01b869d0c1228b46788ddb167a1ccc5a287550eb61d3c5a08b25166a1bcc3f68e928e670a545968033006e1a743048a2d19e21ccc4aecb4104f225265b48b4890434454a86469b852a2cb4019803716a21cba14ac295168a1a6c5988619236e0a545a2869b166218645a6803700661a4c3038899166a00d45168cf11bb62cf43ad882116491a6e14a8b450d362d244ae8949164a18748db4949852a2d1489a894892bb1d543a78b4112ba2cd234dc295112e2d1214acb4d052a00d401880370bb62d940cf86690972348c5a0881d16da2c345b8873114c21a6c5ba8b49113a2cd48498b250c3e14525bac92900112dc63a68757166a424c5924b6d852a00d48d58fff162a2c6459083792a212da644f8b1496cb2d3414a8035006e2cc43498b65145a26ec6788a4b155a376c59e8733168209e45a48b69120a2c3430d8b6d16325e5c5909109039200b4368865b1d612db601a80371e6e2c525b4d1ab163227ac5228b208e6700d401b873296cb2d345988b5d8d2600cc01b860896ab22745a44295852a2d5458a4b59921e23ca14acb2b168a1d2c01a80370f121e3c5a08b5d16620a545ac4b5d96562d143c48b410e9600d40198037282e20743988a61132a612c596869d0c112d6659286171fbd2d564508b3496a329844ca86090d3a2d32595c89b1629252644c8b348a4f1bdc37a974882971de437884f702961d142938d7303ea167c2f2927290c742645ef452b8e961c74652426b81160234a7d954e81371e64932409998ca09e46334097a5ca2caa04ac02d00e62ab44eb889f23c901d67f88c5880e73314a5788f280e3287429e40678c363cda029c33b0a5501466138f0f18e5013e5ac992f190a2e241358b5501322dc40b384630ce63b040278b512a9a0a249a388df20a2617caf080c4809f2e345b68c85171202645b884631d8224a45ba894902ce2d945c88279170a025c038807300a201d4027805300ce35a41358b550c365ba47ed8b5d149a02549b4875716d102665c8809b16a232145c48279170a2e345b6809700e201cc0288075009e014c0338d6904d62d549c0869d01322da43a6936916f22d74c9280d916ca3d545ac409b990a2e2413c8b8504d62d541d98b91223202665c68b6d012e01c4039805100ea013c02980671ad2026404d8862971b32145c4826b16aa41340798b8c8c9b03cc3264097990a2e241358b55012e2e3413c8b852fe62d9418bc3af1af5025e6428b8904d60c5c5aa4067990a2e241358b5500ce025c5c68317b266646c5b28f0f1709025e03388ff172232145c4826b16aa09e46a18b8512222d92033d913190a2e2413c809704d62d543c2831700ce2d945ba8b9104d62d546428b890f0a61c40658b0f16a22db402596e900ca2d7204bcb9104d62d546428b890132025c1bb83b3075e0ea45a88b6516ba10d423b89f313ae39440798b6c85cf)) (q (ReplayFast.packedGroup 6 0x176c46386af098e0d0cb2a865523411abe2ed88c708ce057435791a111225cc43c890c1ab3a1c8c16e958c8d5f1abc0ae85db036a114422484551402430433987770f1e1e243c895252c5a519cb97415b8bb6056c2fb88c702ba06d4ada81b10bb65f5c32a84c72cd20d0cbf380ba82b705742288449036a280446395b50bb617c486095c50ef2056c58e804d076e589a0adc5db118e0574500867525d24a44b2a815aa1830234b9897f50dea41a26c9c07b076e04ca552c37106de08a46c941fb954a430446f8be903f6422285fcec7154a237c4709347217e1c74c6984c502bd434e4638ec702be195a0fdd8c1082630c455288df11c24d1c10488ff1942133c40092070e3a43ec64586f503f6324c413815f018a28045d7868b071e49a2860caa511c2237cb6c86f30de21bd437b95c502be634c3925089a7da42242ed8673280a42e620b841524e14226ad793ec829b2234445814ca0eb2234445803b20ed414665088c118361b0c6a88c6710a2059457d89e114ce41443d9905d0f6a31143ed853711e62abc5588e951ce241d4330862f16f20f3283ac5bb207e1b4c0b881450286417e65f8cd882e30f2c1e6817116f141465338d0f19021b0c6a88ca10b3a322cc4390ae8b3b4fcc4288c751a9a059478b8aad1c4a391c4a9859d20a22f343c992daa0a331d46a68f17155a389440d885102ca315cb068c67155e3a54897981d1a9a3c5c55589fb15f6222c849865b0c6a18cc29a8b8931f9413662b8afb175e2cec58190a88b3b134c4458889099a4bcc69687931d1a06cc5e686bd046a167460185291c7e012280bc1cf12dd3f0e7e18bcd2aea300a7f8cc9919262fa490c8fe99a960d2a676c8c70bb633b27f2c0d9184e30ec21a94d09fc330a4b748c6c935b20744d6903e9fbf23fc83282b080e312942c7805b00e13f6e4a3896e96572cac61b4fc7a60e2f627d8c4032f91364e2138d929ad32f6c5ec97a5172d072e12f8e49008a59e40e5891584be59e448a881d1ad13d76b05802c9e6f24fc4a04c8398fe09e46414ebd8702339a72bcc7b18522f1498e8be09c43524c58a4b47977e3f5c5da8b95177a3d5c7108b469c9336dc5e74e4197b62f745cb93c517b138ee1f7802c9bb7586444f805e9b6f316462397a5176133065df8cc117822f1c5e58b9527022ef2477cc3f18a231845d480d90c3e01e20e5c045276a4e940e58cc086b701d490841cb846a0114b5189030d3a63d462194210c3e0d6c47781ca9b2753fc3964d69846a4d8a660cbcb12062f3a027c04f198133660278fc6806300c40278cd88c73013c0188638960700c40278b02813b00c4027809c9a6300c402791069a0300c4027948c8e17013c018870a99ff00c40278e56864f013c018832699eb013cadf4569806215a2668c04f00623342677c031009e53c211fc031009e08fa0e6c031009e0732302c031009e181266bc031217132fe018804f3029329602793f4990b013c7244b938062013cb664b91809e5a4a4b0c04f12c12e3602796c090bb00c442e43118062013c1884199809e0662512c031009e28925c4c031009e3f825c2c031009e482a0cdc031009e066a21fc031009e10fa5bcc04f00623fa24cec03113392dd60188fb0800f00c400349438062250a5b8c04f0062405a4a3c031128d24fe018893e96bb00c40278cbe92df00c4027896e92d7013c018896a852f00c4027829680fb00c4027807c929b013c4a64967809e259a02dc04f00b5258e027896296ab013c66b4941809e25025a8c04f1c812d36018804f1b6d2d260278cf4968b013c6774b4185a65a1a59cd6e9172d2cd61c394109663309cb658c22965b574c643875718812ca65948aac96573084b748b9e965338944dd8b4728c62e9a592caad156226ec7388e2d19122d1cc7a4b218ebe254258cc89f17692c565e78c05191a311cad9875f1d792c461bb889f1a762c8a586c279286526e65ec889f188d25764628b670ae65a9223ac37108ea0db23b5c76b0be525269848ec88ed7434c268474f99963a5a35fc1af0d7d1cee5fc8bf1124a2474600827918091aa62348ccd1b324f8a303c7d10b4658a228ac7870df2633a1c1c6fb0dfa46121a7c1d301da04ca14acc0b0c21084e0da8f5c82332b541a78acc806f5a1c476832d1dbd00d63b68df2806300c459540338e761d12018cb4d07062cc401889b702322d745944031852a2ce41098b250f0600c4590894b162a00c4590811916522cc45a68693052a2ce41098b250f0600d401b8fdd133636f449586a9161a019c58c403182322ca401a803300622c641c18b31162a0de41ac89d7155a29145a64383852a2ce41098b250f060e0a018c981052a2ce41098b250f060464594803100664da48d58b11161a2c5428a8b310c365f8228ac213164a0a5459c88cf0e9d084e08c8b29052a2ce401a803112ba084c30b861f16622c348b4860730e22c8458885151362386c1c68b148a2b046459482130c3e2c3414a8b390c2e2cc48b48b21169a00d46668b1525ae2c641d597391b2e2d52109c11916522d344ae850b052a2ce4019803704262c34c388b110ee21454598869322263f7a28ac95d052a2ce41098b0d30e22c443b88035006200cc8b48b210a2a1ddc6cb91ab06ee47dc58c451596aa25745a68213161a45a4590891102322ca401997391252) (q (ReplayFast.packedGroup 6 0x36049a38bd70b1a3b7c16c96450e4a1c8c3a586f50bee196ca9780c50c1e11bc5cb458d91ca17e444482f194821c8a0c9c6850be5042e6949005216a004a01ac533290e3e3434682f1137618042698b53094a163c3018d7d1c4a226c565803517da242c2c68be7231611745a486f1215e3f1c5ec855f0cc21db4457810b102e3a24846410b8b761db448588f3155e2ac474a8e712a82006c0c9810b19b12d2644d8acb019a2f8c658908f115e1cb41bb822916922f4c0a983709f8f1a3437890af17b247d452384691c1a23cc5f288171d11163644d94871f1a1a3417889bb006a2fb436185331f8e16346c0897f125e2fbc44488ed17ca3a4c76f8bd9065a4dd47f996868b1b226ca438f8d0d1a0bc44dd8d7d006a2fb448585330c02134c5a992e1261a3b7c2c68be3260e2f643c58733176a1444a1e458d9136415c2c6821f0ed22ed2986c89b17ae23ac4b2888911822f947498bd517b210bc9ba8be30eea60ac2c68745102e22ac3b48229176a41fc65a8bd29f8f133c3428fc6a5c3226c5f6890b1f1a1a34a43853325c24c142678fc78b0620042e48fc717c54c161f9889b17ae2fb456594871f1a18ac9a38bd52af210bc55589e113f60f241e3862f05162d345f286f3117a5722970c3f317ae2fb4565865b0d0a23849a38d8b17aa55e45f2842f15564a364f089fb24d32d341e352658f164252908c6851b01462e48f860109a6226c8c590af0b1a482e3b68bd8a317226c5eb891f10a218042698be319624c1ca1e932b23162f6201ad4871f1a1a3417889bb0c02180c252858f113635dc40487f50ffe05ac5f3891f006a0fcc6c0841711362f545eb8be717ca2b2c7c68bed211a55e42178aab13c227ec53391f7078d00d644d94870ffe2f9c48f87f517ca35dc343816b101620243e98acb0a663e3434682f1137618042698b53094a163c3018bed211a2bb45558aaf13c227ec5338e950f6600d41458bd9099a47dc5ea88c106860fbc42385faa3ef14d4c498b4d23d318bc8a8518b899a1e4c8c58b968b1b2294a1e88af196a54aa178cf8d0d1a521c44d8aad05e21fd43ff8be517ce247c7068bec85e314cca438f8d0d1a2ab417891fd1496278c44d858d07e6104c6c08bd5099e1a142c185af17da242c82188f30c5e205c1e5828b0f5e1f2c5f2458da90e3e343468aad05e247f45258a37113616345f391e9123e482a2c6c89b15963e344bf892f17de23044768bed17ca2f5432d8edf121623dc2c6853521b60adc5bc51e98d1a226c5f3891f23ea196c4b28bed211a23ca178d1e91f1a248c22e8aad0d1a521c44d853323ee0bc4abc8bed11824d1c4798801102e591c5c9c6f30f8d0bc6178855f1f1a19848f491f712462ab4a43889b17ce2e4c905cbd9215e2f8ca868bec9be313343798a8503292e4e5568f8d0d1a521c44d8b9325c22fb25c9ca4b003607043b68acb14f214cc6f88b93102e1ea45f286f31d1147de44d892308ba2ab47c6868d23ee521a8f4cf8d05e2196c4918aad0d1a521c44d896523d21ffc903cbe517ce45ce5768bec9be329e4525876d003645cc6f851e988ba226c47588c12af10bc64918a4b1f1a1a34a43889b0a661b4436781c90ab6161c1788b96a36f133c404858285e3248c525868d0d9e16bc51b863502761174556889b05e246dc8f491f79aee105cabc51e99dbe11745568bed2aee23049a384cf2df947960c3841ca36f117455684152af10bc644d8a4b12461b440dc8acb0d9e16bc0e39695155a46dc15b8b5516ba0bc45f651b79dbe468c6bb806f099e160a8d1c0c9031915a65468a9708d239c4178830b0ad145e65578e95006941be40b965720de344463d86f902c63ae28b9c1c10621454e1488293160545464a08b79079a0a44149896b01b624fa88ec3c922330f1c3178b4ca22b1c043e74f8d913614ccbd991151f1a521c2ed8673117e195c09d864f0d16446426795c0a2332fb433988bf11ca23fcad783f328a24d1c5eb957717aa3bc62178ef0a22b5ecc44d8bdd112e229429985db117e19cc3278657290e35dc06387ff02f604fc9028711098e4f427c6c89b17b900962ae80248b1720742c588f3155a2aac7128a670e56163c7c6448f8cd23e2c2a88599011a1b94373848f25253e2e3348f8aa227311c64d8c8d0eae3254ad994c529da53dc6dd93eca20f057cc6950698de25b62044d06d01112c7640b981f06cd28063c9873301034e1c0404655867619540094151963a054400c815d0bb6231c83488cb0ce6118c8688a0131a6150c9c1813f22264d1c40388eaa183176c9fc97f71d1941a60ad9432963b05442ed88c72a76153437f90d1265e0a8ca7282dd23c5195622896d48c87324c5f2837f17fd06ce09085f682a3056c0ae8151223a28020a8c6550686176c46381b50366190c0a890d08cab176c4638343011a41a40da815d0bfe47a4a8b40898112324a0adc5db118e19540ad8b1d220d0546463815d07d646842a387a102a201ba58ec8c7163a59a4669824305464cba58ec4c70dea006432a815b02ba231c58e91132b692c764639731163a4302889c0190116176c463932f055e43442fc91e30a864d1c0c3934d084919560ae808b0bb6231c2338655265e56d486881b50d5e17e488385430a9a01bc157818723c5441e23396552a2d1abe2ed88c7098e59549f0465582ba) (ReplayFast.packedGroup 6 0x40b456485110bf61634c4596dd0af64ba409585308b1b4f3c2ed8c691d76205c449888b0de209f462c8d051936353c47f8beb0e0a46e45458a83030e05ec80a894b07de2acc61994ed2a7a3072288c6f11a0a4c245419324806b229401a93ec85df0bbcb47446f8b1e161c28b4003988e3164ad98b210006435a1cfcb89079909de391911f0e4905c626784c700de02940b58f36806b3e3444d88a50a66521c01a8171099a2f7c33e8d49111e222c2ee934f270e5dcc5518bb5032a2f9c8468bd72402144418c8bed202a48849378aab0b5e1f4c4f091b708de23aa0b8c171006a521c44d8bd917be19f413b8b97073e25945f6858d11d623b48cb88c111fe24c45f3908d17aa2f5c3b68e8b073a32f22c6c89b290e00d45ef867d073e25945f28bed04ee2e5c5ec8acb02e235dc40487ff02d62f9c846876d0b1a47f449898ec8eab27844fd8a6723ee1eca2c6c9091f1a0e744578a95151a3a54234982125ea2a1c385439f913609dc5cb803517be2f640b894871f1a0e7c6bb87f50ffe106c0c38be517ce2f5c8a4876d12420e745ed88af151a11a48b9439f913600d45ef867d290e3e345f6839f1116230446b87550ed22f5c486858c8ed319f430c8d808b1b226c01a8bdf0cfa521c76c858d098e4c123aac68b0d3a2f6c7648f19030e45c21cfc89b006a2f7c5f68b970cfa521c7c688a5154647745eb8be724020e743b688af151e2a344f084690c324d1c5ea839f2aed1866267806d00d649c42b4c5fb25d2058a237c89b17da3e349a3930517aa0e7e318839e84ef226c01a8bdf0cfa2f640b894871f1a22946d7846f111e222c0b185d9269e2a8c13b856923ba2f9c3b692011f1a226c01a8bdf17da1a745eb867d290e14cc98284cf0b063b64391871d0b5e2d9c10d8b4924420c645da45699aee20243ff88df03b6456a13bcaa30cfa2f644b288e911d645b484688ff1aee2fb45f380790192076cc2680cd0bf604c45f181332762364c38a82771ff111be44d803517be22946d7867d159605c4a438f8d0ea24eb42f980c9018a1c54267806f17da07ac15b85690c3225944758be5118214e429a9581171211ba30cc89b006a2f7c33e94870be64eb438a84cf0ea22fb42b480c900de1c344528daf02e23e342998d81268e0b3c982863130c211ba2b4c8ff121a23b46c091fc88df560444d93ad16922fb433e85f3099e1c543a5982f155a2aac7128d7d13c222bc1cf88ed126250f4654877b232e533a1cfc3f31b0242ec1e44171a90e226c5ec861d269e00d45ef867d0be6133c3148b970bea032403782b717da331c06281eb275a1c543868bdb159622b44538f8d073e22544a7817111822f945a491971e4e560429c8535305e0fcc5eb8b891de10e7e44d803517be521c33e8bed0be64eb438a84cf198e3e34446834302a623ac551958117a60fcc98298e90c62428c6c64171a90e226c5ec861d269e00d45ef867d0be6133c3148b970bea032403782b717da331c06281eb275a1c643868bdb159622a445688a71f1a229444a894f11822f945a495810a7214d4c178b89155a2aac4eb8e2513c205c41cf8bd3206a094c8c6829928910e7e21d907f079a08a4145944882e32f9c5f187a31c8e2d942698bd30c2203347fe4035a90e226c29986c3006a18643118bd9269e226c26690930bee3b7cb22961117b611bc0624035a90e3e3444d88a50a6600d49a78bdb073e05c42669123279e17dc76f88dd11aa2f8cb228df117ca11bc06280af2a5e15a45f3892f0f161ccc03d83bd1d1d15a644d80c5172e54bc0578edf056e196c47f8acb0eaa2fb4347856912a622bc114837706e20e2a237c4ef16a505c644d8f8d0ed2226c2998f8d290e00d45ec846f073e23fc5ed817117ca1bcc45e87c7102e225c5f3892f10ae20dc5f68be311e61d6c65e489791362f6447f8acb1132225ca8584658b761db45578ab11d2a39c442f95411c8a40bc3f4866100b629ba0b8c89b1f1a00d45ec846f073e23fc5ed8acb269e1b0c45287a70a6e14d45f6891f125e2f9c2328e0d0fb61eb45558ab113c239c4722801b0cb618bca02817117a9247e44d8bed17b223fca4388a5127a215c48f8be30de236143ba871d176a39f454684692aee3a2646097cc9b0b521c40090570de21e34694871d043e086c0378b6f098e3b7ca458013260a0534475491f8eb632f478b485791362f5c4528377073a54ac7e28d85172e03bc71f878d206a4a3c2d380e30e3911be44d8f8d290e1f4c3fa87ff08dd0e7e44d80351f1a521c5ed8d8b073e1f4c6bb87ff0d0e448c5ec846f88de1da63478bec88df226c232cbe7123e2f945f6908d22f238321cfcf8d290e226c6c58be50a6a2b2c23788ed11ce196c3428edf1112230415b8bd517da242c347846508ba1da442b8b4911e62ab4558839f1afa39c45da88af0da20ca41bb907c96932fb4846877523a50e7e5568aab156235f44fd8e71115e436c31a86d1073e051466c485792161b0c44d8d050e3e2f64169968717ce38342058e448ed3226c3a587690e3e087c5da44658d1e242c44d8bd51596226444b8bd72aee10bc80c8aad15562ac46be89e113f6299c73890db0c6a2d34368894100b605141e38b8514de11943d988af10ae1faa237c89b006a3e34a438bdb269e11bc26784c71b022f5c4918bed0d1e4c12237c89b0326))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x597475b8c3d0eae31ecc3888ad174e012c1128bfb2ebe123a75bd79f26d25afcbd38bfb174e24ac2474e0b8e965e7c13c88a117ce2f7c3b1876517b22ed49b496bf01e64bc45e98b972cba0114b748bd6963f31d4345868f1aa2382c63347538ea61d9458f475397961d4c644414b829650ca740c9fd16b9123e7f080448297123c0a58e049a6b058c2ec82530961289627e8b52919b0d541ab822d04621ef606e80df009d10264568162880f137c740414b891e052cc92874b0f7a0ba6b95889f172e2f5cc8e8bdf039224744288acb04be22e4c32837717a663a4bb196e917b60ba44eb931f019a345434589e915622acc738895908ee11cc79a8407081223340e48f930da2156c2c3862516aa2892174c91d13e62ab423b84731e7623d46e282e9080e01f44e4831c8f7b052cb95848f113e2e5cc928bd70e9600d4a098be71d6e011445c986506ee2f4cc748ef117b617647b9867f26125e1410f860f1d1a03348b883571a6a17dc4eb8bd90432131c5568757016623d45f185630f7a02227b9c5d917ce5cac3a5909308c23b240258bd90eae2f8c37895a91e3e463412594369e3f183c94b91709de300d42998e5113ae2ab44f48acd11ea1a2c5ee80890bb619a4461864e9d6f1d2cc5e4107ae562e5c0e48bdb2132041c3688bd314964da44dd8bd9265a1804c448be29c8b2f7c5ed8be7213216ec70989bb14962ab42b58a9b17ba205c13f80c7264d36bebcb8bb517be2f6c5cb8bd3157e4f5c84c80d91c262f8c51886f12ca6277478f4d859b0a30ea541cc210ee230ba0a5c48f113e1d2c45988b911fe2a0c4a5991d008a36bc2669135176a2f9c5eb8bdd0eb20c645f190af02963aecbfc87d317b6205c28890150bf62abc74a88650b5e14c471dc12b009136be541991d091e2d2644f8a8a9507123c44f853315062d245454d9398762f0c3b88c72969314cc2478a83113e2d226c2c75f18dd32f6a7c835717f92d263a59763116624d45a484c7099e22e41bb8bb517be2f645eb875f17c61bc408d864930561d0c7f68229107e01bc65e81630bb6094c5ee8ca917a532f611483770bea19d40bf8bdd19522f4c12988a899534abc7148dbe82371bc4459893517ae2f645ef8bb52ec6131c26788b906ee23fc3d285ef20ae215c40b9005023607d410e81f92ca601bca03845501922b64bd5411b817a0314a978b9703921894021811b130211a4479868b0c1e42625a4c74b11662a2c5da8bd90ed22bf63af8be295172ed45ec877117cd2a0e3a588b9113e13345418be3326e2a1e1ae97f90092144409585fa9507227c3a58bdf176a133445c83770e4e1d645f3899b17da1e5416585d9236234ec9b58bd28f2b227c5f6899b17ae2ed426685db21264bcc2fb8b63265e222444886f50dee02b402b8659018a42543458b9715920b64a4b8e3a891f1d2c01a8533193e123c6469433116623fc3ca8bcf0ebe1d646238c9b099a24cc4cd90fb194631dca498a830bb6424c97985f70cb6222437a86f7015a1964062868b009263947b985309507311c26690fb192a00d464f899b186622cc4998c7719462fac47f8c8d15fe31a429c8537124e2ab44eb82cb0bb246c462c8049171a5b3a165c4cd21264bcc5b186f700ae1a2416590948f2b1d2c45c88b3191a50ccb959865324a301461982c119361d5c62384cd26ae4e1c2fb85f316c64bcc865917125d22224448857b00de087c84a974705a20fbc60e842914b244d49db8ca32dae01d4a53457b899a16042bc827b21290b0645989330581123ea198035193e1d2c2bd972b289a0416c928011323a0b02008c533006a327c5f58b81188e64946198d9706ee51346028d4f11fe5cac5d886f1194624ecbc782f9020a316445680d90c3e3a046dc8f5509a631a48b5868b16a64114008819f220e186424741058de200d464f99251a9e5cac47f8d9706ee2e0464d893b05f25134bc78ca3009630145d8825f0e0a1c9cc5f85d9251236346348d8913c204143ca80892dba41fc938822912430b5ca8a410598662fac60e8ea92fa20fd41e3895f0c623d547158105042a0d2a48fcc5901b20df43788ca32862384c51889bb13ba2ab41ac88f304525d0243ac04b0de23c3caee8e0f255221d493148ad848e5d6a2bdcbeb0de21d2c6a78d9711fe15ecc8e8eb5100264dc63b8c33194601343b484c7112e1924c15874304523fb441f88ad00de094c60283b525ae556c4eb94f518d122b66518c33323a31dc5f581630bea08847d2932f02fe0614c1c88a9180a0ed47aa80cd2a8d22a60a98365017520fe034982d05a6344a324cd4f0ed2131cc9b8801323a365c378886b107e401441b905711523fe40fa8df502c608849f5815306ca17d403480bb0c921a22454cac90bb23b2422a88a9044246140348d150d6e1a22454c1f92fce501c0378da3265e05fc1f688c8912f353c3b484c7326e311c4008eb5323a23fc6cb8bcf17d61bc42f787a520ae215c80288972ca6115445381f92fce501c0378ad901920ed2453d52f018a02bc1ba97aa912f205c05e8ca318ee07d439f952f018a18445d898e5286218946b38eb711e5215e82b86f130561d0c0fa82212a5e02bc1698895305a3b8457e8f188f4b353c378805710d60324a45874304a65eaa3b4c6f10f4915ee6cb8bcf0de21d2c64d8771188e133468297f90e42) (ReplayFast.packedGroup 6 0x52c3a580350146097428788891b5a23948ee86851dbe0b6416a90952d0d143e01a814b0c7200e4051825d0e96341438f871d099e143c76f867d1681143e0a5874b0c72028c38e8a2f1116133c38f88ed2bbe17d212ec74b1932097438e84cf145e05949c692010cfa4e7a12ec74b11121bc447288e719163b7c3ab82d9212a3112051c0390c72052c3a5803504ba1c943788c8b014632643ab8759188a1ccc5e640a3806a00e431c87250de6324c2878c1b0296097433e8c750ce6319c46a80a317d11c9601a80390a1e306c0a5825d0cfa31d43398c6711aa3b7c5f486390e9614cc682871f188a59bc10f8c93179a1dc464c80a392fe30c465083f50145143e3a586390296097476f97e702c600d401c88d511c21a1c47f85332e6e324c85d867d18ea1d2c76f97e70ce6319c37a86f11916143c84a8c450eae32644bf8ca10d1e249c55689bb260e315c94780cd01ea5d92287c6f51122058c38982cd0a1e0fba12ec63902961d2c12e88c111d61b5e9a384cf0e3a223c2f9425d8c72052c3a5853304ba1bcc45e966f2101097601a8039183623fc5f48639029614cc649825d11d61b5c44786f119161c9463386572a1e328409d9205104e133cb448d8118611c9636b888f0be600d401c86390dae1bc4645814b1926097447583f3099a133c6228d810eae30c464c892d1942028c63a46d7829600d401c8c9304ba23ac1f98c1b11fe2fa457d86390e961c7c38e84cf1a0e3604aef817d18624f8463386d718ea45244968ca118ae3264044842f0d3a2bb4b448aab0c5e4a3236bc035007230c40518ca08a4b0a3c1498170814700d401c8c1b15f610bc6c7868f0145097601a8039183623fc5f48afb029622fc46b816518ce32844979197186231d46a8842f07ea363c051caab13c227ec88c94ba807318e40a5874b014600e48359387212623743994039829618e405198792e5603cc3a5979f04f235fc0228ccb007200b429287f520da118c7458fbf155a2acc4eb89592d160974c3296850c2e421212ec14b0e965e7c0228039005a18e405198792e56332c6bf82790a4a1fd48368e8b15662564b458ab11ce22aac4f08aad1376275c07984631f7e012c52b825d07521b5c3788e0f2f125ef2292cff302961d2c31c80a30a4a222444588d50e3e1c7410f821b099e131c037869ba91617d2292c039005a052c3a5979f0c72028cc3c8ccb008a35fcb9580f304f214cc7578fbf22122ab45558ab11566275c4f08e7112b25a2cc329685210a185c52b425d8eae282462a40398c72028cc32814b04f214cc3a58639216a41b4bcf80a301e623047578fbf0d723fccc3c8ccb008a35fcb95804b214622e45568aab155e275c5338e95210a2ce42928039111e224c0b185dd0812086c28288450e421c7c26787d311be175c59685ad0f664bb4145826a8073230423380391aee2374a4840399182119c85d80390be61a6c39240398de2224446084cf0e264d1c4758edf0536097401c954e853753a414d50bb8e3a22542638342a16b1bcc3fa871d16ce131c0b183469d5f176c339846321a2195c4a78eaf12c9428e460987901e609e4adc8ad10de210243fa97cd0e392ce65e98b3917b542165d28c4d17f20364c2a507daa0a5a827f9c74b11653fb64608fce94af3efc6658045005a41ecb428a572d5642147e3968b295a351431791f49f8f2f9ca9996a09f67466436a4d7fb0f25cac079874b2f3e09e45ce8c27185e308c5988c210c4a1d5c6158045185e5cac5ce94e130ca286c5f880d91c2628c44dd89dd155a0d6447982292215028e0a5874b0146052c3a5979f04f218e46bf804922f659e45458a831f1a22e27c9c02d085e2e2cc774f8d84f23f2c836979f009245ec92283b51a6a1bc4bcf88b314aa011466584c702a64f449b088d311aa00b438f85f5041202f474583f51fd12a0e5418bba9aff052c3a5979f04f218e48d5811511720ddc0228ccb1afe17f47c496791b261bc47e586932ca641b45688229155e3a543108e2b1f1a2eea7c4c279099a45ec0958f738bf617dc76f964502c535fe0a586391f121d2cbcf82791ee63e4c6bf8d9310ba31327c9c11518462eec42e8f8d8ee230827c4c74b008a09e408a91ab151614eca904f73822a1d2c8d58bb717ea1dc442e8bf29aff052c3a5979f1996011445c837704f2045431c84351afe142c3b89679177e1bc47e593b32b5241b42f4907f1eaa08a40668e0ba14a3e2468a4d7f82961d2cbcf82790c72382c42e8d7f1779382e13c811531ce14ec61b4d7f829609e408a83190e96011421a88b906ee5e7c31c885d0b864ecc56d906d188230e447a907f156608c44ac8fb11b8611c4200870a90bb46f48bd46398296232c3a580350a664fcc13c979f1c16320c6368be1091e358c5e28d7f0eb222cc45c8c7b008a23fc49583771f66522442e8103163612f462785d901d112f621a88cb19062bac2998693148a3d547158aad15562acc06e80df045a08c44dd89fb12b212f48868fb108ee11c4300802d03720fcc20086cb2a9a317c31c863518fa04ecac78edf2346007242ec279091e1d2c6b188b312563ecc47f80451c16232c6418bc50eb231ec45c8be12f3e31b45758049174e5a9c1da866f18be3f54b2e95690c3600b4460906f202a2ac45598e7112b22172247c74b2f3e382c4658c8301e6)) (q (ReplayFast.packedGroup 6 0x12c5a9902d019e13ec1d4824d2731028e01a93ed27e62fa437880a9186204b438e97310e4235dc40487f50ffe3b7c10480a3016e17e475c80bd2bbe032460d88e9175e0fd447f838f194210bc7f840b7814600d49f993ed0de204b438e87ff19321fd464997311dbe20246bb8721015230c45f4889302c6176c2ec8d350436094c0fb8c6718ae48bc5e68817227202da051c03527e64fb4378812d0e3a1ffc64c87f519265cc476f88091aee1c840548c3117d2329c051889302c6176c2ec821b03ea07dc6338c57179a1d0c40b80b78bf605ac76f803515f600e405e88472bbe032447483ef175e23fc60d84bb08563e1438540a3a7da00d49f986f1025a5cc476f871d0ffe35dc0548533112a17e405b80c9144a2ebc0518c56825b00d40548c3127e61bc45f493ed0072133426784c7031a300c0b485f10bde341c44a97cd030e522c60d896511d623a40ff81f907ea1f4c3ff88ff025a1d0c64c8bcd102e0c645858e5d1c21063669a93d082d300d49f993ed099a02a46188be91806329c0b481630bb617642588c6718ae08a40fa90ef193229f465041698bea00d49f984cd188a131c26784b9015230c43788be927da00e43438edf0cfa17ac6bb8c75112a5f349e8871f156a5f9c60d8c03043e23fc0598429179a0edc8f7804d026a134c5d78b4b21d6478486b40a9806a4fcc37893ed0a6625fc5518c9918ea02a42ec92f30ac631142dd8a2527a20d0c6018c1b016e133c6c0814b0ce61a1c76f85f11aee1c7cbf3821f05a602cc026860f0c8e05a4bc5902682d354d4249414b806a25fc64c803912ca23ac4748c930fa623fc9858ca0816f1c74b9887211aee3b7c0fc9928815300d49f986f127da02a405b84c702964f4205bc0b7006a4fb49f986f102d102de01a80a927da4fcc551940f18ae25fc64c86f115f614cc05b871d2e621f4c6bb88090fea3b7c423816b0192106c64995bb167623a460d8cdb11fe319c65085390a6e022457690a90eaa2aaa05bc6f1098e17bc9e840a9a7e61bc45f493ed180602dc05484cd099e131c2f785f11ff2341ca2a948a81532a8ca07897f0e3a5cc46bb8edf0192106c05488e8816f4fb49f986f1016e052c0b4d7311dbe17ea054c8ff0151052e62b8aa318ea25fc64c84cd099e17ac62284091b0225944758bcd19261f4cc428ca0816f300c9f986f117d24fb444a814b016e07fc0fc8de51ff1052e263939b0e3a17e446e8fce816f1bc444a8343016e306c0b485f9099e36040b4814b11d635dc0ec818c82d32a8c63a897f19321bc432d86850d0e35dc8578ab5188a23fc65085bb029f10ec8c9414b9546503c62b8baf16760df47098a3113ba62dc65040a998ea326462b8ca1175e2cec06c8e131cee26ec60d8aad280a393c87140a3806a300c65085331862269c72889d7155a48044f48acd0d16193c6334039806a1d2c0a586390072028c6bb87f50ffe1a1c64c825d0a1e237c46980a9093e322c0a784cd0e3631143b88bcd031e04b61238687115a5f7c3a185d90ac6212c045978911b20a04025812d02d1063e01a80390c72052c05187ff1932053c2668c450ee22f346bb868704ba02a424f8c8b0a1e234c3a58341115a176467b414f806a00e431c814b01461ffc64c8d770d0e0974054849f1916143c46988df0e961c8410d81f903ea07dc0c7934107de053cba2976a831f00d431c814b01461fd43ff80391aee1a1c12e874b0e4232840448c990152086c5e68771188a448c62b81eb0a1e234c46f88ff192605ac40587d317d22bec2998c1b19b6319c29c85370a6a40545178aab1262299c3d998930522413438581d9031e05a224fc7570eb231146ea8bcc819f058cc0f92d327a102a601a814b007218e40518d770fea033c0b1850f11a623fc3ff8c9919261a1c5f48afb0a66328404480a91862127c60d83f5085e5a24c4d813b1556195c4f08a6718ce0f1cc49853505262e2224fc035007218e40a580a30ffe3264287893d1a9231143b88bcd0eae322c5f48c310e964eb45d7838f00961fd4650808911a623fc6bb868704ba3ae460189a7077241fc114985727b102a601a86390296028c3fa87ff0112058c28788d311be23fc01c8c99192635dc34387d317d214cc4988b1f1c1a2ab455589d714ce1ecc14580a91836127c9d183ed07de300c21384852bc60d0c8d18b53175e13e49fd449f82c605ec96e8084815300d401c86390296028c3fa8c930fa61ecc6bb80cf0a1e234c3ff8c990d0e14cc1df9893015214d4b3f8c66819f324c343849f0a72429c63340a98c72052c0518d7702d600d401c8afb12c61fd4649829305220efc0b1850f11a61a1c40585330a4a251c66d85f918ce02f4064870b171202a40678bae8a1f18e4051814b1aee1a1c12e803500721ffc64c87f51926202c40487d315f61d2c9ef880518ce306c29c85350a1e1334263871b188a1d5c3b88c8b179a1c945048525194202243d98a6b155e626c6188d8111d20594c85938d1806452421d987f18ad28264028c1b27be319c5f481eb048e28244748d81145f30c464c8c9315f6328490080891d165a245558b8914ce624a504c88d31b11c963438187291623a4123914d2f0e4292287c6390296028c6bb86870a1e061c474888b16c5143e31c80a3029635dc34385fa84bb223c37a86f70e2264a2051c0390c72) (ReplayFast.packedGroup 6 0x29e43618beb141255bc0df8bb1235636f46029401186610a480141bf81521b0c6ef8c4730862bfc11486f1007214cc1c980430c4a416450b898b022209b413782090692083c187871f1ace1f4c0df81c50e1632543fc8b2f0fa2205c1588264941300b475a8c3313d3363c0224105a8665cac12681052e56227cc929008931b2c645e748d3aca613345438b0090231bc42ec8a2528951c96054943301461bc47188817155a0114459868f1bf5089634780b7808a0ac447940a9814600e446582792f3e02a41129757016e04b4b2e84f5116a3f7402587250fa60cd40b3935f142a62e424f8a2d1d2a1d54a608df28eab2f9c4508c82893f21dcc0582bf26fe39b219ad79f2eae04b4b2e84f5116a3f74025872506ee602c13c83b5115a5cfc3aa88e905ba0cd4114849f1d824ee219ac33505051d56c0586731dbe127c16b928a8e4b0ddcc0588e511ce1a143398edf1b02127c16c82d525160ed227ad65d2eae602c495804502d222847f08ba6825b22cc079850d117102de051979f01525d5c112812d04f214cc6de88b911660ddc02294df016e03a427a86090d0a19cc76f88770d1e1c9444a95a924e613f42689749036607fca898e0a8c1303a489085f511d6048430884fd018a1344a0383411db113d607488dd224217d4599812109fa184205bc0a32f3e09e46de94df008a22e41bb88b330e202a4bab8225025a00e4b2e86930e4a225429280b709ea143e46e9555199113d601c80a3015208940968dbd116622e41bb979f04f2537c02297572cba1a4c392889530e21494299850f016e1e9c43b86b9022a232c01a87c72a5a1f3c40b92d500262ae4772874511d62ab45558aaf1566134c32d8edf137627ec74a89590c6a0adca7286092f8204ec016907b08a60334133856121b606dc4b381b914da4dec3f4885b114211dc5eb40b7b0e213d4022979f2eae597434982791b7a537c45c8377022a602c836975915a2134c5568aaf1566275c4dd8e9512b2180430b98b909e20d0c01680b72f125e1cbe087d32df61d5445083f31852475c5e2475591d60b7c76f4725808a61c4c05827911221bf437d86f9018a088c2318ad10bea2ab4555865b1dbe238446e89d713f61c94016829b10ee18d409d979321da02ea392cffd019a02ec09d863510ed18e618c89568aff16eca648df28a4b023c44a92d52e89143e339833289772e846118dfd186d089609680a32f86356c8d580a92f3e09e446585332eae089402484bb0cde5a9c02284bd1142320c6148ba7178a522461e8c5f0ec244c453f802d20de48b225ecbe117ce2f5c5cb8bb517b22f7434787068977028c05491ab025a5f0c112979f2eae356c13c80390a66597425d8be717ae5a045cb8bb506325a9c0228bdd226200b475c86f920da593c9374225844a4da402544bb9142027e6ad88cb190652245e291ab00925974bcf9757174e186c614892504f200e429996a7008a3efc62f9131005a41bc91088f30b5e16ec5568c3d1376027a096c0a901465e7c13c888f02c6176409691ab1ab634d426082531c0259747ee87432e8a134c47f8817008a3acc4798aad156626ec4ac86010c12033477a8427285e5d5c30d98ef172d127e0e888a117ba3dec5cb41d1974e5acc15f418f921e3baa096c0a90146063c09681d0857f317cc1f8bfa83a3063c45c8377116624ac47f979f1d6601142ec85db0bba223c13c87272cba0ed408a81d118be2fec6148bc517c252246368ca9097a08a42858ff883a309e408a804502c622845eb98e9176a23dc108831915662f944ac85df08e217ec1f99428831f22cc49580450bb2058cbcf9871115a597475b88a117be05a659c8bd6825b028c45c8377116624ac47f979f1d6601142ec8163111e02a413c8533025a05a4258822903fa1f3c8368ad1155a275cc05907f1b7e601cc7441698bd623ac1f988b906ee22cc49588ff008a17642ed81631126223c13c84c900c24d1cb778ee5005a41ec7d18aad1556275c4f080b7078e0a2c3e7412d8bd622cc49585dd02c6224c4478279166615fc46f81692dda04b20b4d50905560b44408412d82c6224c7d188b3125622e41da82790bb2597481b88df0fa60ddc47f979f1d6601142ed85dd111e00b483d8d99155a2aac55789d713c23a5405b8cc9131a02340e891a302760f3414582072c5208a440b83552b2a5a245f840b7b0160afc85240a9814609e429986f11d5e02a426684c7031a02dc44981630bb212c4204825103fa22cc45c822903ea385402288ff12560ddc38f906d1dca237c55994d32a9e256483f8ac1005902de37880a9099a131c0c684cf0146225405b812d2aaa341a096c4cd2e5601344598dbd098e1bc4bcf86871dbe17c446e97e7016647bcb63963f011a525205bc6f101521334263818d014602dc3438edf1aee22cc45c871f1256087c1da40b78152133c37880a31a0e02dc4958d6c816f1bc405484cd098e063405180b701e6033e1da88b8816f14cc37880a9099a131c0c680a32f9a2254757979f1ff208a40ff80cf0fea332c13c80b6819f133c68380691d5e09e447292fb11fe02de0228fbf1d4102a629980a30de21c74b9887211aee3b7c89080a916c61bc40b185dd043607d47fc8b010a765c741da40a9af3e09e48d580a91a6a130427040a99ab646ac37897311dbe09e484993d12f72))) (q (q (ReplayFast.packedGroup 6 0x41b4ab380a30fa616243ea88e7174e30a41f98925245a397481040a39ec200e405188a1187a2e9c61494890b7618940e4892512ae18b47d940a397c22f645cb80a317ad002e04a8777286622c4004887706ee06fc3c28f61266a1df43aa87830072602c1da81ff2cba11240b185dd03d616d447288e90fa62ccc1f982dd0bf602f40c38cc9083a01bc83698b913521564bab868d0b76185cab385390c062b2c5f0965f17ae56542bf831914f22a043308fb3136a275c4dd8959038228e4238860506a6002a301c6170b761a344508aeb185252244928a7b245a3ecc7c2866114f207044eb89bb0c0916d60b1965d10ee3d8499a87552866196c33e85df2eae41b4c5c8a7b3011112644a94070df633ec0628333a4fe1a142fa41ff8bb23de444a41bf812a1ddca19877d0f0624ac7e881bf1ac207fcb2e85d92452378a0ffd43312563f442c280b32ead06fe04a87770efa50cc495820f1fa21614bab87850f0650cc4958fd126be35840df939b03fd083e473921111c907fe4498b331de617dc97480ae816750cc9af906d266a02cc3aa41bfa86624ac7e8935f02ce3d8499a875506863dc417987d31de6109c2248045252236ac6ba965d31726214b6240b3a866059c4958fd1093e26ec55688770d1a2d6402240a98ce659fa051c7070c5a18e204ac0a9014600e4a1986f1012a0f9c4a58045016634948b192c32ade0ddc0df889f18b20044619898d03fe594c1148333314e501c12985db180a01d471541ff9a4a55bc02294330de2648c89a8ebb0fa6637440b926e837f02a4051809507ce3494ab7894b258602cc02294330de200e45ed8bd7037e648c89a8ebb17021f4cc6e881724de26320dfc0a3015202cca1986f1037e619469a93eb2ca6131c79741bf814602a404a83e712962f5c0598bdb22c60ddc692956f25860114a1986f117a663a47788b972e56594c114833314fa629ca0385db31b902ce05180a9012a0f9c022894b28661bc429988b30bb222e49798a25102223fc1bb8725005a349416d8d0920f60ed4c6e82f916b600443e983fb113e2f4c6c6885313c2636c3178efa812b02a4a1986f1014600e429986c3012a63742ed8895037e36d40aa88b311722894ad488112cfe49cc1bb872520564cbc2699731097217c40598e31102e07fcc1a864883ff00b447f86c328661bc4ab79877127626346de81ff188e2ec4602862521ae35c466241ff913e59d4aab8bd9155e1894b6940b3a86620440168a250de208a40ff873f016620fc5788d1520da1a2c05b8aad13ae01fcb8a41bf815250cc378809531ba176c44a86c3014606fc199820f30ed0cce6ef86f11e5e131c390872525a9083ea198ddf0d865cac787824d10ea01140e2c89f02d106fe05494330de2028c2998e31038a64dcb29975b1ff206fcc538b7b273621acb8441c5815250cc37887452e8a025436180a30a660414008889f17ba176c19989ed265e5254b9841058de2234a04ac6c3015250cc37880a30a6604144dd820f0b6a180c46986030a66028c05481051376083c2da89d70c561b0ca1986f10452377c79784cf098e1c8439292d51bea095c0e2871f03fa023445988b906ee20d483688132dba0b74c7d83ef005a23fc022893b00fe36f404a8bd2906b21043e847259a6a4faa0e2d4331bbe1bc479784c70a02349c40b87212ade18ac361971f25aa07f445988b911fe01147df893b11e636f4244848315620fa47388095038a2faa390c08f01165e8a301c533014602a408289bb041e16d431586c328661bc42ec8563144a4fac30181ff25aa02bcbc3985b2f3601a4b6e85930e3d180e29980a92866289437880a30bb24facad48563116604144dd820f0b6a18ac361860301161af449d8d151b7a36aa301c0a92866028c3788e31102e22cc47f85331022176497981051376083c2da956f0c5600e402290a50d1e23ccc198aaf0fa63a546f989b88b6b18ac36194330de264dc02685b51166176445c8563144a56a4408893524e64fac1da8453181e345435e808b03524b540989547114e07e468945b5a86664dc31586c30de2594c7978265188e316494286170c02134c6938275a866225c3244265b26e0134361889f0cbe3ad45ec8bd721322f6c30b891d0c02180c26980cd1a4e205c02288f3156239c436881b903922e5c08d8130841f1b0c054943301465cac107802d04ea64dc78785b510ea4d1444f865f04ca2e5a2dad4330b6a0ffe17482c084eb50ccb9586c30de2004448b956f113e197c5cb82650bb216d4979992517a62f641ff883517ad09965ed861b020e64945eb420f815250cc051972b020a26ec3788533102206fc008889f17b62e5c9bf8bd309823ae20dfd4332e561b0c37899371e1e21d42048045113e3ae40b441058c5602a4a1986f1014614cc55687251bbe041440881bf08125f3439082751edd06fe29980a3015250cc4088ddf0d861bc479797cd02c634d42f781f504a207f445988ff037e01147df96b920da02da0dfd433098e0d0c3788eb50c92344c693954f292a05f443983f0820b02a4a1980a30e4a2ab452589f3005a04140df889f038a55bc75a89e917ad07166ef889f17b2197c3788f2f098e18ac361891923ea2f6c2ec85632b524fac96a81ff011602cc35e8d14837f02a4a1986f101461c944f981051e5e12e44c6802d155a) (ReplayFast.packedGroup 6 0x1a3c62293f30016322c01c8e2711e6315c55685d91c4a1cac39684d3045204949c285d900de061c6d1412585b20b54bfd828300960494696425d806a32849f993ed012a319c0058c8b00720ae4622825d0cb61a1c76f867d1aee087c63a88e70d1e06443c6832b1a264204649882712a6389c1148c5705020a0c94781250095064601c8035194231d4347851b193224f440e85bb135a1174479937b155a2aac5578e2513f63a543968635244e06440b682e51339097601a82b9188a32845f493f327da0254633800b191600e447589650fa635dc3ff8c9306ce097464c85390a6a389c62b85d90c9231d455191490192432c6638b630096522c38a81eb145e306c1a18eb907de0a941dc81fd05091926c6f89268573097c01a8ca127e64fb404a8c670016322c57d80390a664e1c6a48b1f0c5a23ac4b288e90fa635dc3ff8c9306ce569449e816b193214d44a98f25155611741728a6712c20ae43d9462d8f2618b231cc793224618b672f8d770e6518161fc8143218e11ca301c1630bf116d62dd987c86a7207493742ef846a32a20f9c6f501ce34fa0a7c06d308103560218235070e00e442a826d01aa03444d989b11a3233349758e2f05de1ebc0f98cee812b02549f6414b818e64aa09fc6f3018e582204ac03527e614cc2ed8673006a17d42ed86730cae543c0bd81fb1aee56ba005c0350a66025400593ed1c0a4fcc378877b0eea052c63385db0ce65f5c86886570c9e065490293931d7204fa0a5c14b06a618ac0a78035001602549f9877519321dec5e68be927da00e42998ca1011216d4551862d18620c643018c57244249bc2d787d3236e06fc475460382c645242b18a25015d16d601a809500164fcc3ba862b029e3284044814b02c60d4c64985350a6e32643bd8bcd0ef231149f68afb007214cc63a8b1f0b76243c7068aab155e278474a90392a821f4c2da88eb280a198431783f318362de4a5d414b806a002c9f9860508ce306c2b181f9012a1dd464c8779188a180c63a85bb00321bc49f693d1180607ac1a9862b029e324c29a85390ef62f345f48039194228bc48780891dd6052c0df87d3099e09da301c019006a002c9f986f127da18149e881eb0c56053c64985350a7202543ba8be9154618b4301944b145e306a316caa3240118161a98095006a002c9f9877527da181447f88e511d235dc20d92008c0b002c01a85d918ae07ac315814f192614dc29c809527e61dd464c877b179a1de462293ed007218145518c75195616ec3168c0319423264044922100f20c3c3de462d806a002c04a93f30eea32643bc8c4527da18145518c750b7617646558c57112607ac315814f192614dc29c877b179a00e439b8ca10112488403c830f019a41341d183708c0b002c01a85d918ae07ac01a800b012a4fcc3ba8c990ef62f34618831906a618ac0a78c930a6a14e45f493ed007214cc6508a2f0112488460d926f0b5e1f4c8db93488c0700d40058c570c56053c64985370a7202549f987750ef62f345f48603155a37846504603980644e462b89d7134e23321a9c03500164fcc9f68edf06a6058c2f5964486a7002c01a93f3012a1de43ba8c990cb64fb433e877b06a623fc6228c750b763b7c15b862b029e2f3465085b5806a31d46498c9915f600e42998089163e4dec4798aab155e27ec74a86351fd606440b6870a86a74fb433e8c7527e61a1c6bb8edf0cb632640268c450de23f3c10788e7183630c41f982d904ee131c2f585f127a2300c1db842923a246fc5d7414f806a002c04a93f30eea32643bd8bcd0ef231143788be927da14cc3fa8d8b032a1f1c47f84cf098e328440b8739037e259432d86871dbe19f42f5973718ea4f447c18c1b0b76053c60141bf9b024d1c6188c1b015310bca2f900281473b04231400b812a1ddc3c198b9266a1df43aa87851ec21c9c0df8449063250cc01c85330016458c45b975711fe011405180a90dd659742dd835310ee488440b827f0df21f1c46e87fb1992032496243538bb619cc231967f0df23ae20ffc8a1063200e4299922120de00b4a7790032016363a054cf61266a1d54a1996a7097a21dc450868f187a2e9c2dd86252ad2072401686d520de293474a922c814750cc45b804522c65d5c99a87551ec20c64026980b2e02028c054807b2d4e13d445088770bb230f45d392af0ec22ac2054d433116e011421a88ff22c65d5c05492af11ea21dcc09827e815310d45568ab313ae256498f910f08ed028ea1988b7008a10d447f8319005a02a443b92af22622ab455989d712b2557c8868477019a25545cb400b837e02543bb94330efa1e143c185331162002c448889301460ed40ff83532eae19f44d4916486a702543bb8533286606fc458800b1122224c3c287830efa028c1da81ff2ace41b4c05800910ee1c9c2248f61266a1d5401c835311ce1f4c4928e1114ea11a4957804488935d548204353a8660fcc1a9802d235a064c9a343538d863d841a988a10faa597c5eb97d52b290d4e61e8c29124a475c72e922c83ff415491895f3199251e420e40a3912650cc00488770756054c19d91672eae028c82a8ed930d6061c948400b812a1ddca1988b1001221dc0df877d0f0a1e0c00583ab0e6e459cbab80a30df241549188ce5314e5bbc76c82070542177c8f292c481473d8499a87552866)) (q (ReplayFast.packedGroup 6 0x22c4a3287af046e2f2c62a8c431642322211bc00b28f601dc83680390a66514c395872d1bf2134c1148235071a0c64916897d04662d4c11b886716120db42138cd68ad3050449588ff1d5e1a347df804504f21bcc3fa8df112ca40443e387cf0e721a1c76f808d102e16a415082a30f2222c40f288f316a6058c016804d155a2acc9f58f9113ae2564b0c907d24d6647c842921520c5071e49593c1041d07061f9847b0a6601dc757868d1f7e011438386d70f2207043798d8b26be54b40ca87c70f9e23fc45884cf102e0a2c55c88f3268e629c555802d13c23a6c83d83c6838301dc36b87910f1e0fcc23d85331d5e1a347df804504f2002c01c906d28ca15a432d86851dbe23846c09347056e537c01694b7155a2abc5598e251d2a2564a3d87af1f2607047f18115046e071ca29456984f21e3c346946520da1e4438383f3008a4b1c47294df116256945568aaf1566389474a895928f61ebc2b4811528a61cb46fc8229046a0e348868319046e00b42388725884e5b422b4c2791f264d1c20b84cf0ad217ca36bc0770e0e0fcc23d85331d5e1a347df804504f2002c01c88b311fe24ac470873920da1ca4ad294650e4a2ab45599865235638944ac947b0f5e1b5c7c947afaa923132394d093111e3412392c077116624ac47f804504f211ec2998eaf0d1a3efc00595b9155e3a545568e2513ae22e41bb80390e4a1ca484247398de654b43e79081216a2aa2394c00b155a26ec97f8e2500ee41b4a3d872911de2ff2394c72917ea2fcc5fb938117311ca601c8aad1c4a1cac2c78aaf1d2a275c01a8435263e58f459589f904ce06fa392c8b3125623fc34682792e56045470a906d288a18f4310945312a2560a383d36511be22ca346c67d12525e7cc4693652de111ee03b827900160a14172847b05b601dc13c800b0a660a1423d811509d20b942ec80f3008a3abc01c98250d1a065489085f716c641b476f8d772c8a031437a8b5309f2225439184d327362b2416c86a91a2a03340768c0b002633e421395b7155a2abc4eb8e251d2a628cc2a46a9a3c61af2346c077001614cc142847b304a09e408a84e905ca176407980451d5e00e42639181019a03b4b0e86f719ee0d04101802d20f6157c3468e8d0d1616aca5b86a90fa22ab453a906d19e6275c7129453046e590cb569701263d1a3613c96190e0a134c7d7906d2b6e40c455688b913ae38941bb96431bee32f22afc6bd307511ee17285d92ad604b4ac89181307a36aa172c0f304f22f448bd885d00910a160798279050a2c045e8936b22f50a162ec97b91ac203cc026825d116e24a472598f084bb0974263908a838f3f4c2148bc1158e071a12ec5d921165ee4aea42378c4230020e3cb711c4a049431a89e52959070613c906d18c631046488c872b2e0704629868d2ca107066168c8704f23244079959317923f8c3948baa837f071c0e08cbe832353f42fd414191ce338447441258a6a14e401c81451712050c385882b046d01de01a93f327da01dc47f80951aee20243ff868724023604474409591fe2394107867d1d2d01de01a8ca117d24fcc9f6809518ce002c64580390a6604945e68077188a05041428e2718ae17640c8825d19e22abc4798b1f0cfa477464c85f3099e06fa12ec5d9006a2f349f9800b191600e42998e2f0e561cb460184d304522d4c71f97b902a603d4747837508f60ef20c8c0350016322c03b8c45194200e404a8c670a664fcc0928bcd02820a147138c570bb22fa49f688e711d6196c33e8c7503221a3c4bf88f3186244e455682ef1c4a300c395872d09a608a4bdc8b531c7e03d40a993ae828300d45f493f327da0254633800b191600e43e98d770fea1ffc3438c9319320d9c3248e2718ea315c55185d91d9230c4663948b25625ee46014077806a04945e68ca127e64fb404a8c670016322c57d80390a6613340ca8c930a7214dc29a882704ba050447591230fa635dc3ff8c5702d6326434e950d06a600c44a98c3100ee08bc55192fd2099050641385350a6e14e401a8afb007214cc32d8edf0cfa0adcb228c750d1e249c4a98aad155608bc71289fb0e5618d42698b53014a2d4449f814112810976092803519422fa49f993ed012a319c005803905ca0974bb9878b0dee413c84a425d806a00e4005809518ce4fb49f98be919420b946458533024a13340ca8c93104e2f3464c81bf0d0a46dc89188e50b8e503c49e8953045208d46e08edb1805049601a8ca117d24fcc9f6809518ce002c01c825d05ca049428dc4cd270e18b42f942e595f61f4c6bb87f50ffe05ac20b841b19260d9c64c8c1b186214dc29a9689028a0c443188f24824b00d4622825d19422fa49f993ed012a319c0058c8b15f600e429982851c4e315c2ec8125154647748a48c311932061c93882b7082a306c217989b2d1205140a381431dce2ab4557858f094a389474a8b910ac2156c42f41258a6600d40058c8b27e63284142825d07e64fb404a8c6715f631d434788f3155627844fd81250cb61a144708d81268e362c6188c1b192610bc93441258a6600d40058c8b27e632841428039012a319c63a868f11e62ab4712872d155e3a54622825d04be4fb457d88e5024a1e3464c893d032216ec913845d0abe1984aa082e512c10ae69c28d80850b205c4138b931925049601a809518ce) (q (ReplayFast.packedGroup 6 0x50cc45c81bb309663740228b010f12126c06d8115116e23fcb95898d20da07643e981ff113e311c242d8eb191907fe5eb926f17b5076603b80390016001ca1988b90f1241b40d085ef112606ecc2598dd008a2c0424d8cc7018a1bdc06480db022a22dc47f972b009a263429987231592568410e806f0b0616bc371813718160fbc01691130782227c910831917ad06ee03b80072866036c45c8789290106860058077000e50cc66380db11721e2445b972b1602013429988e325f204d476485f50bf6069428281630bb6133c38a8719020206840dd806f03b624ea0ddc135034a01a4a8991d10dc61b7442285ad002653a486641a1834a107c0c1842531f655f41b591fa81b701dc45b800b000e50cc29980db0376238c24681a08377002c03b8007286614cc06d8cc7116e24dc45c87891602032406286f7037601bc267912128d20706348911516ce54b4b1141bb8072002c03b8007286614cc06d8cc7018a1bdc02288b7126e0f9c45c8789022a23fc580972b043a06ec2f993eb08ce5f5c38a8dcd31ba544cafc925720da2f945f1864917b106ee2ec85ef20b651a20d0d72b1602013445b88b911c604d476485f50bf6074c0ec84850922224c0b184cf0e2a1c64080806f164e0b7a06dc8b7126e5cac580804d00b2223c44981630bb617642f685eb029e238c09a818503a6121406d81010b020db42c9872280b301640c485f101b601b42c0813d0dee561c927413d818a1bd467140db8d1201bc0559737027d016645c88e30bee0614beb9858800f01dc0058279038207fc9af8059022a1fec00389291fc6027e4158044800f0704bab807704f2016408a81c103fe4d7c0059809124a1fec7b083190f4e00e4022809f1056001c5758be118f6595c1c68811155a2abc5598e251d2a256439688671c2208cc1628cd6800f249401c88a115962f8c847883310222ab45578ab31c4a3a54395912f0b723844269858f094a14f43f28e3f143a597484c800700b60a5c06d81bb027a0682415d80b2c32228472b47fb801601dc0e0805904f2045407996bf23b65974c5c88ff12520114bab809f1ec6274425dc8a118f5016603b81c104f2232c3aa80770cc6070402c9757008a027e0e0807703fe4d7cc0484270f4e09e40058039121e028c9188439086e10d4c05833b1efa3cfc76f8eb110ee1a3c25d8c7b2cae23cc5568e250e5a1cac11484d306da22c41d4809f0bb2527225dc90f007222845f1908f11e62ab45578e251d2a1cac2dc858f094a3a0429e40a3805a53bc217975480e3189425d405980ee198c0e0800b2b1601dc3fd81ff0f4e0704bab8071014648c482a8877005a0fcc02c80451023243c47a405980722ab45558e2513c21cb439583c70792163c25282eb03e2051c0a28b5d13fa250c02c853c8ff72074022407183825d5c03b88ff008a01c4079965d09ea27449b498b880e301dc022881d11fe23d45598959155e3a540ff935f038200e47b097c10ff6228403847fbad5e2f5a3ded52508ad01c62b0807703fe4d7c3d381c104f200e45758be118522e9c1c787bd11fe24a402296572eae23d45568ab31c4a25643958fb1058a01c23decbe126be30a45d3838f15d61f4c3d388cb0146161491888e510ee5d5c0168edf124a072430282b70e4b259c53687e88ad3562c24fd895195d11ee4fd90da83ff01dc0e0820f03fe03cc022846304f241b4465800b00721d54ab388772eae3d8448785370a6a1a3cad28aad155e389474a847b093e3584c058e2f2b15127ebab890f2ace3d84ad28aaf1d2a607455989592f825bec3ea8c7b1852506c5d397ff046644ec20198ae88f7559c46582790eaa1764079906d09d25f043ea8c7b28ea35e4395420f84f219f449489a915125bc42c282dd1de645a420e41ff80ee0114231827903823efc107847b29be01dc13c800b2b4a2acc4ac8aaf1d2a2ab44dd81c108f6118c83688cb00721d54ab388772cba5d5c24f81032d7e3d84be0981d2df61f545758e5718f630a4a3a941b29122c6c119910d03fe0e34114802d0e4a335a24fc1c12eae01dc23188772ace232c13c875520da002c01c849f26d23d84be0981d2df61f545758c7b1852506c5d397ff046644ec20184390e1511ee2318279119613a46b087552ace5974bab849f121e351c706420f80ee118c7df804504f241b40e088cb007211ec495820f0fa61d54ab397573172243cc3d447b80ee118c7df804504f20704005803929be56945568e2528862284a6742378faa5fa20e0c07704f2002c01c85331d5e011423d868d1f7e07040a088ff125615a483695a5155a2abc4eb8e251d2a08dc3e988dd0e525194a3d87af1176574c36b85390a6e37ccc718c3715b630fc5de8b8d30ca2fca394c4cd1602424c3c791b10bf64e1c71d423780ee01140e0814111fe09e423d800b0a663abc3468fbf0ad256945598959155e3a545568e25136a24ac475865b0d0a3b7c15b823711725f9c394862d22f63e24024472980ee01140058fbf2b4a2ac47388aaf1d2a2aac4fd8aad1c4a275c422906d0d7200e4299946528f61ebc2eb86d7037e30dc61c8adb187e3104af28e472c1a18d45c684d3027604945f98b530b5a00b40a98707abf619520dfc5bb23764dec6288c5315be20c40df46d7b1ea310c3129426846f01dc83688ff008a002c01c878f0f22) (ReplayFast.packedGroup 6 0x1dcc8e84912f7217640b88059000e002c01c84a48aff2ec46468c47192a3164ad98c690c3e293c022449182e201640038077001600e42998163038212441d283a9131a15fc2c386f5094a6474ab792c30b1e52e40cf9045226e19a4883458f913e2f645f28bdb17c646545eb44a587ce0114252889f176232346238c59292650c4928458782c60b2c9f5457f8de61a449f587c716a616a4283449180ee61942484107913e197c0838bd68923002c03b8059092114261f882fb2da912965ec909906c112460b188b90596054c9f595911d1e509497c42cb898e3afa0e0c25d30ca070410bc4c72ad507060a980f51d1d05c606d8059000e01dc005853302e230149b48049038241ac58084cd0f1e23fc1d285310a5a04242d784ef0bb2448424897b90cb61b7c6b58c7731ca45ec165868b0d42524c9bd417180ee036c003800b0a6650cc44f906b160213343c78bd330ca4dac29881090bb244845b186df0af245ec1f387950d110426266852d0a62166c28491b125e5036e02c800700ee002c1a680db021250cc4c6879102e24e1c8358b012f6a13349799925212623fc8368b630bee2244387865b0af601bc865917114b2087c89a9785212a0114c6e8d150fa65d1c168843526ba405434e83ef1556529c42998da82e3001c084956f2866016403b800b007214cc0b8889f17c62e5c5ec84a517b6137c7748a2d19e2085ca2b44a582e2227c5ec8059172e01dc003943301b626343c881092ade0d3400580390a661764ab588b3117264942639181094223fc1bb8491019a4c4483692571d92196c17484d31d1a1a2cbc283e70c4a15fa174c89f17ca2f8cc02931a82e301dc003943301b626343c881092ade0d3402c800b007214cc5d88c8d17d60df417485d92ad664942639181019a124464a81711d1a134cbc7931a82e301dc174834d00160164ab5918109424c44764865b01f2001c299943301b626343c885d9098e124464a810920da0334c928c33116623fc6238beb191a2ec457f956f00721a2cbc28f5518ee46d435086250afe292c634814f0ac21f6c71285391e3a05c2250d83d2301124637986912caa59bc38f42e9800e311c0058c8d00b22ec4a19810900ee00e42998c592b663ba45168cf1299a085e4a886f30d223a720f7c57d22c232e2084c0db000e01dc0848f0f1319067644f8bd7172e58e45ed4109800e50cc03b80db069a0164003878905820ba44c640db80b2001c03b800b01b604240ce889f17ae266c08781bb9ad22f8a087c9351336043a0cecbb1186632344cd8935188e5e9462c810faf3a22cca1984cf098e53aa084c059000e01dc00580390a6604240878bb1191a0e1c11a819d18b203641ac89d919e24a74717419d869a0672087c0db113e2f5c084834d00b2001c03b800b0a66043c0cec5d928661bcc34887c7112a4044a928dab0b521842087c89f00162f8c44f805904be01241a6800700ee00e40878937033a45ec9eb419d913a532cb5b96572b9a5b9a087d3d720d650ca084c059000e01dc005803920da042447f810f176232341c382351c5e298c4ee8359019a036462c88b3286641ac8c0933c821f55bc48180448213001cab78007286600e403b906d037638bc53189dd046a0164003800b02122ec41c38359019a036462c8d150d16516a084c0770376016412f8049113e2e5c44f9257007241b47178a6313ba0e1c673823506b2067401a82671c4a29e43f3889f10be21842ad8587061e25ac4d08a2312822f942c3855b046a00e47178a6313ba0e1c1ac80d9006a099c066889f0e0a04445308e7114b6299c12f87b303de0354136810f021216f4361821722f61a2c68a8c36842f199436841ef83de085a0ddc0070016472a06dc00700ee002c01c845d01b61244961906d037632346438c890fae384453a8469154201120ddc03901b6124403b906d00b20d347ba82351c5e298c4ee81ba892301dc0038059069a097c22e81d9a8660ed43f040db84be01dc005853301b60704379869121ee401a0e0c007286506ee6df804481b701641a68f75000e01dc00580db2b0a593411a95110089036e03b800700b20d347ba800b007214cc37986910f8e648c40b80db1762323464d8c47046a38bc0218b3c81b7117412f834d113e128202cc00b00ee001c01c94332e5601641d583b10376036c1f3898d020614cc0228ccb03421e240e0889f1866323460292b1192a1bcc80386912ea659ba0e0c04506ee2f5c5f18b2331d208d4177907f31ba205cb2380c7172506eec8e81a081b7176403b80590756001c01c800b28665cac4c6810307ce036c39481c1113e2f8c5918bd917b642640dd41c18bb2176c6239285191a316460281bb8c2e08d450f40db800e01dc01c800b286601641d883ab2e56036c45987890343376c02240db8bb617ac2ec888f07620eaca19972b020623fc458871d0d2201147df8b112e51016603b800b000e50ccb958533160222dc02680db034201642f688e3026a06140d286e103c9016632d88b90f12045445b88ff16025cac02c86e1093601144718ddb2f7207cc06298a71d722d4c0168507011e16a47cc911320da227c92b891a8343036c0058077000e50cc45c87892e56331c0d080c50dee01140dd93eb1bb506ee0058077000e50cc66381a1018a1bdc29985ef0382001c03b80390016))))) (q (q (q (ReplayFast.packedGroup 6 0xc0461f451986ee146453c805913ae3ff45ff4519a0da1464433456b801604c4ab5918109424c448a481d901b6001c096879f008a230401688bd20da17f45fc8ba518760c045e1451986ee41b49138ff7203a2ef4206c43b093d0ffe74a8cf131410ce66979180860310ec0218387007241fc6629321046a08c4556901b0c4a275c508844308de40ec4e0896e85af3e1c81e8ffc83b303cc098804b01b6002c003888b111250cc3c8992503b262fc17c92df06022324b6e9271043e5cc416882d70506131c125918109422a449f783ec849756a4123824b22aa004c8c28d1486031e4444482f923721a443fc87b72f22091c9ec41d981b603cca198791317904c609880f32e5650ca098c0db022a0b6c003813128663d84bab98b9117a2304274906d005a0114c129677301104c600580db022a0b6c0038039026213a41d889b907ce01141588d97032e231c46298dd02c21a3cc809728832f263401695f917a6423c9818be28263002c06d811505b6001c09888bd118241b4016907b008a609447a8aad15562abc4eb8e2513c23a540b88d4f0eee23545b58ec882e341ec01c954319e6590ca598df328a61eb46c396ac82631d1c0d040db8016001c01c827901b65c8c0269433131a64743c483e7117236f4022837702e230146198beb0262323417792b131ba230c64a413184f250cc3c48dbd323a5c8c44588891e6234a444b98691d9204c40c2963e82e3036c13c800b2e4650cc3c488b906ee011445980071b7a6474c1b83e7131a013444588890a66227c5e98bd731d2044451287691e6234a408d9869032e556cb1f411197c608d4177907f31ba230cb2340db84f2002c08780db0f2e0ffca1940db801609e408781d88017001c446817130ca013406d81110602002c8508789199622e44c6924507ce26e4b8c80430c4a0ce425c856b2302033428c97e10819146602180450f12001c4448039130e26046ca8a1308d2435c28c84d30b5e3a3434588f3102e161c34897168b0f220438f8309041209c22b5c78911720ce426384cf30ca22344458889021634a407b845515b249cc78c8ef50e7e06bc05d87a510ad0ce63c488b330ca1da484543019c963f441d590248017044406d817130ca00e400583a5008a3f7c6cb88b907ce26344dc97192ad612e408698dd054e16ecab742a78c4a41645068a1308d229342b591268017044406d83e701b60a9c005956e854f044406d8171000e231446180451276353cc6e868f054d002e0b880db0222002c32d830130ca00e483689b92e32058431283390eee2a9c206ce6718650ce631285bb258655ac25c9059142628445268a79236a3b54a294301b0ca2632005d12109723b2405e811101b605c4c328039131a55bc92283e70016345406689b90b765c6402186250819002e34580db02220f9cab7817130ca263466391212586001c44688890072011449d8d4f116622dcaea9181021a1c641b2820705160a9c462906d02c256945558aaf14ce3a543d994530fae002a153c0db31ba04441f3817130ca26349618eef296e002c558889f0cbe48ea088c0db02e26194003888b111214ccc8e82db1b76394c02292c302223b248908cc72526133cc7f86e70d161ac43558013054a00b446482a706020bf41828e310d221f2a153d56f131a004c003888d111200e4220806929160ce412782a71086081ca5b8209155a26d42c3889f2cea2f5c6d48bd88b0f25ec5d842a58026113c86584412916061c15283ec88832234acc91710882140a088c00702e2036c2bf991d1b764b0c02282db30ca222c44480390cb64c2433f86d90cd23454605858711922634ab7924522e217dc26380f5043a55f414f822904a60d941b583ed07e605842da8c47176232340218cd514c6044470d8c328b6b001c01c889f24ae234454f8be28b0f61943fc88c5111645c420f85f7098e03d410e91c88aff222c7298dbb323a0b6c4448d4f116622dcac4956b30964c242638719230257541b2957d28920a8446440db800e222c13c8d6101b619f44948e532b11036e0038045118200b413c88bd20da358445f88cb02e2619402687051c96537c1898491172a2ef406d8bc2892300e42488ad7173a30846168c25184e010c312868f0a6a16ec7068aad155628444fd8a671e7a436cc49805b1405124601c803531360c645578ab31d2a25647088867221a25dc4b98491203a31c2248c56131362aac53389e1085e0c64c4987ad078e0fe402d923715ce44c4571431384f2001ca6f8045118200b445f88bd119600d457b98f501322f2c6178c9118e644c429a81c9073210bcab483130c0a102e02d897682e3001ca1988cb04f222f446080f31ac2305c836802d008a537c03b40db8bd22f245e08bbb0c4a383420585b480ef3d84bab98b9301259dc3aa400b800e222c5d88c4718ee30ccc7280430c4a0e64c8b80070072261c4c08cf108d2631464a88c5118600b46c78c68800f001ca1980db000e002cb8a405994f229d471284693189002e02c800700ee002c29984910dee5ee419e85d902e21a445b395130f8e54b43e7966f03fa401c39184cf0bde17ac0378475074a107c3de837513564b3c07d4475867a11d20b8c07709225ee42ec85db02e20164003800b007215fcc3285870b1f41b444f898d17b22f6c5f1956f09be163c6dd864a8b0f) (ReplayFast.packedGroup 6 0x18647c540b3a86626e401297190022002c003853301b6227c8479647323a230ca2e80b331b9036e40b9433253a524c3f6900730ca1cba059c8172866227c5ed908f2c8e187cc8e87ed200e42843e583e7020e2b22012c0110016001c01c8fe3235623fc01289b928661e243bb80b31186637406d908f113e4a7206dc485113e4d647138be2816700448d5802528661ddc3c4986513723f8c47f83ab001600e483680ab0b1e1214c6e402580223f8c47f800b000e00e44658279117a22fc4608d61125204548368fbf005a23cc5568aaf1566389474a8959004a01dc0dd94570f5e51eca29910d1bf100960088fe311fe001c45e827920da002c49488bf1f7e23cc5568e2502620452008c00b000e009406d801104f222f445f906d09d2537c7728aaf1d2a2aac4f08aad1c4a275c008827901b6001c01284e929be230401688bd20da04540d08171016606ee4458d4f0eee23545b585f48167001c00888c1005a22f413c906d004a045446580db00165d5cb2e80b3121e01da0d0c025002209e408a8007117a002c098c0392e5661c4a2188a128ad036e012800701b60046008971481b7222c13c867d12521d442f988b702524f948ad40258016001c06d8bf50376009400580db189a2fd45d080070072312c0d081d904f222f4460892902623154836802d116e2764c4d8cf118460ebcb2e8d4f0c79076600580db00222fd20d0c0250016036c6268bf517422ab44eb801102632b7c00388bd118224a4629802d116e14dc29c843b06ee0d541ab844301a22d146288d4f2cb9036e012800b000e036c0d081d9044a09e445e88c1026241b40168c3b187210ec494869d116e23f41bb8aad13ae62da112c01101b5076606d8007037722fc00841a181b600940058b9f002204c60038279117a22fc460906d005a10ec0988ac3174a2eac5d189292f3e14dc29c869d116e23f41bb8aad13ae3ff41aa8ca501be03745d48785172a08b41188fda8263001c460802d04f222f483688bf006a187c0988e8302221a7404c4131800e2304016843b04f222f483688bf111604c43a880bd022e24a48ff9808822f187c06c8d7b06ee0ebcc5b89db1312265408b8e1300863f5a098cbdf1f7e5292088ce511c52626a06dc025000e00e45cc8bf317f25c5413c88bd117e5e7c8368bf70d3a49445fe80d58eee602a012c02501aa2e645f9861b2e2a2b3c349800704f222f445f88c118022ffc8368bf7005a243c74285350a72393c03c8aab156227844fd8a671ce2436cc4991e91c59035601286930d86002c00380d5173e186c70989bb155a004413c88bd2eb90356012800b0022185c3498007007209e445e88bf118241b4016843b11fa2ab45558aaf156226ec5338e951ce2384c90e86952a8a2b0cc7a8ba30a6a16ec487989321ce417c36a40258d86002c0038ba117ea30dc31280112cba09e445e88bf11821c1462a8c531f7e16ec4878e0d2d0a2ab4c3c8bbf00860e1c01c89d71422389422190590a2e11bc251855d004a27fc502842112d613ac9f4853c802350cc06a977b01b65c64a1980d50eee26e4005811117d6316430f891f323a458c4a580110769044606d9719286603543bb89b90016001c4448533113e2f6c30f811107ce39140ce8f0f1b5d0446c8e894b31d23bc45eb40dba86603543bb800b000e2224299972b1b7a22e46a7965306ee23fc1148f2f098e044444f8bdb31d22f5c83f8355102e275c6938aad26fa52545228acd2f160f9c06d98dc822350cc06a8777000e2224b95800b2ca63cbc26382291b7a353c47f88b906ee14ccbc78c59186641fc1aa881713ae349c556937d292a2914998978b18ee036e46393cc81ab26e4a19800b000e036cc8e878907ce0354b958dbd1172263466583770222227cbc7989919190446c74811117ad0356a19991d07ce26e4005800700725c6406a84a50c4a26344618f0f31ba5774665810681b726e4a19800b000e55bc06d972b2e3204c4016843b03422fac4818f628343227c1be8c8d080e3162098d4332e5655bc46388c506b651a444f89031b4e63a47b140db8016001c01c898d034203548b482b128d223140cb40d58376227c6db8c8c801700e400580db0262076406a898d2ade5c64a1989b9157e5c54112956b2302128426380cd01f20294180802d061a01149d28ffd12065964b4c430d8072065c0224301ae2a26340038039118e231402298dd02c214dc29c830113b233c4a61901f2ab10c06221918f06b22d7411a822d15de250a112d715131a5c640218abf286655bc003888b111200e43bb8d971a9e56a41da88ff24e6252c26983e7008a18942dd8517141a11a466682d7005a231c46298dd20da089206ac1d90262036c0058007111600e446588bd117e2304096906d005a011406a87771ec2305cbab98b930161d54ab38877157e16ec21d890f0a6a14e40c7907f1b1a1f543ed87ad045a2784575839e81ab001c02288c1005a076409880db001655ac8c084a1019a4c44764914911aa22dc1bb8301061a146457b98f5179630046398c4319122f9c31280d5008608d41a492128a33243c5fc8bc3081a31ba180c00b000e04c409681d901b61e7cab5918109424c4476488d523fe236c8a49147118222fc2af8d0b29ae0c2422e88b7019a011401688bd20da17f401c95cb0ad614645d48bfd178e)) (q (ReplayFast.packedGroup 6 0x61ea092c003006a4fcc0018035000e641c00193ed0c5602dc00180351942206c0898c4510a2001c01c812518ea35449c685bb1c1a2aac55790511d2a1eb442f4125806a000c00388c11836232c29a80b710360494645877b179a14cc512870515f6222c33e85f3099e1c541129271056e0764618842f31362aac55989e112b2068488683f9081507666c098a4824b1c1401a80030226311405b8851000e222c01c87270f46571463381bb03b219f42f98cc7099e1c5438c822524e2049447f939f2401049615b8003006a001c65088c11836232c29a8539016e21443d38afb045a0494145829304ca30c4517842f114606841fc894c84cb3604a044225a29200d400180071182306c29a8539022602dc42887a722fa522c5f4893103d628ba092c5350a6e0494112422d816e00e44f189e11c4a2aacc2441258e4e02dc3d386310c5e04948ab4225806a000c57d83cd079610fc5bc83fd132507666508c671032214463a938d124e19240c9caab0f5a4142089c0b70006001c4458035032604c49e7988119164fb44458d49022632820c9c007111622249798130822735442ce40b78006001c01a8c99016e044c09840b7806a000c9f98007037622fc01a80990a6a14dc0018ca11182306c64c80b7186224bc57d80390ffe00dc6458be9104e064c6c08f2711da31d46a8865b1dbe0adc19696870f1a2f340df8c03024a23f42138b79092a0ff486d81430746126451d8baf03724692092c03500062bec5568aab1c4a27ec0928634837f51cca5a4193800e222c26781928377000c9f640378ffe24bc40087751b023c9c01b4131800600d49f940b7806a000c05b8c1b0006638400340b7806a000caf880b682271e2c96d40b7806a000c6508003000e518405b83bf08ba00d40018c990f4e001c4458c67119224b409881a113c627844c289b513ae28444dd8aab037e442447e88271916044c3a893f30eea2daa089c035000632643d38007077e23240dd8bcd104e322c41788170cfa24b463385350a6e1b0c22e888900722ebc1cc811318ae0764622917f00861a9c79c8b8509a6288cc1587490b823204114870904d90766921877f0b9a49f44424113806a000c5d78c8b0cfa24b422e80071116222401c853322923d442f980bd188a12e40218113019a183c30886b309a64a4c8a1851282270e647fe811308da06f480b9022837f19f4345869d18ae452478c86e9023a069494941bb8006001c4448035102e209c645878115d21d0c601822925ae2fa20d0c03500062bec1e483c7028605140b8c291051e1c2a098c003006a05c205bc035000631d405b8c670d1e363c55589e113f604c40b8c3f517d104c601a800315f6447205bc00328c2001a001c0070006009405b88bd11820114078c02d01b609e483688cb30121d54051989b155a2acc4eb895902623d849b480f08263443499f40f1b01603ccb5f80f081b709e44658d61125635ec7ee97a730161d54ab383771ec210ec2b440b7800e000ca198025911622243c792f28007000c022401189725462005c88d2526069c0d2836e800700440038025000602dc06d800b020f09e44458dbb125219f43a888b70be60ea4a81879e8017036c05b800304f2001c45e88c1117e0094008800b00723efca328d61114200b48368ccb2afe2ab45598e2512b21ebca3d94430f223e4a06dc0b7000e000c460802d04f222f483688bf004a004400580392f3e356c7df9465199655fc5568aaf15622acc7128e951ce225643d7947b2d161b5c0df8b8b2d1218bc5d140b7800e000c460802d117e22f40128011016e041c06d8b9f187630e45ec98b92ad21ddc6ad8c20820f0ea43c28d0281b7001c0088003117a22fc46080b7005a009406d8b951ec22ed45e18bc10eee55a46ad8bba81b7001c0088003117a22fc46080b7005a09e483688cb004a002c06d87050eee356c1898ccb0921036e7df906d007200d4bab87552cba559c43b861716b2243c2dd98850a6e01e455892210faa0b0c1338e71061e34c45d340b78e4e00b413c906d119636ec494979f289a353c22487551ec2028c99f80b3b136402c8864003804a00440058007111a222401c85332e3226e4a1980030eee5e844c6965304523cbc25c80b3102e349c2699495011a5e2c06d889f17b6187c86b8a0d136e180479c869331ba02dc1f340db800e00e42998c590c3e435c50689b70c023124a1880b7918e19a4a5440b38972001c446888928661ddcbd0898d2e3200e40598c5917d6187c05b8dbb323a30cc64d92c3182a27d4557910d11e600b44638074816f316430f943101b64284c218423016d036e1c9804331ca332c4798aad130a26d46b3834904d902ce25c8007111a2224a1987772f422634b8c8039113e2f6c30f80b307ce2a6c5568ab3142226ec4ac90590b7655bc850826517ae63746f78fbc81675c6430f888d111250cc3bb97a1131a010c6dd991d17ae49149618be714862abcc4d9015005a231cc6e4003a86626e401297190022002c01c80b301b623fcb84898d0006227c483945d1b762f5a001cc59191a187c928800300ea5c14a1840db816626e40129719001600e429980db18b23234242925131ba1a2ca1890450cd2432c32840db816650cc4dc80252e32002c00380390a66227c5ed8be32502389c92883e731ba1a2cc8e88c70cd2) (ReplayFast.packedGroup 6 0x127c6b793b4828313e480841318eee252a092c099121e319c460802d04f222f48368c6330f22f04274906b174630e431287710b76049463087771ab60252092d06b18722e8c0218727323246cc62584d311664cf445b91811d1a0e94066868b1cee2fda05bcc67038e050204ac099187216ec5e0877118ce011463386c3012a00b45fb827920da318c04c818f0faa353c62f409598ce09e404c8c5d1ee2020c5ee80450fa616044879379084e11145fb935f18c648645578e95012a30e445d90391a862f0204acc67013213a45d1837d2f4e3f74b32403f8b765ec49834039a8fa0d0a01ac96f039e08f200ac015228200e200ac0951b1623fc3fa90af117a00e44958015113600fc5f68bdd17be1a3c01a889302c634d439b8edb0bbe259200acca118ea319c3478014812b1fd4857867316be00e401b94510baa133caed40398fea42bc45e86f1012a00e43bb8fef04f21ce4ba88fcb0b86480c45695af217e506204ac7f5117a1bc433e8965012a01b4034841505b20b3cb209069098e572204ac1250cfa259460488bd0d1a362c47f87f5215e1bc4098874b032a09dc83484cf016e4d1c04a889b23fa2fb45ec8bdd17b62f5434e861d032644220cac74b0cfa259460488bd0d1a362c47f87f50e322b24ae087c9016e205c0ca889b012b319c64c8095194106565f48bed17b22f745ed8f03202a064e69e943c82631fd445e86f12102385456485db1e022d7caa590f8824b19f44b287f50de21dec840871d0436133c0b195df0ea100e69f687f5215e362c45e86f1127a1dd48778837000e1f1c0fb8ac9059a42dc0b18edf057600e4554403f913622949f687f5215e2f645e986f1006e3b3c5f38bdf0eda188c01f8aad1afa51c43bd90810e3a087c2678edf022736044b2403f913622949f68ecf17be2f9c5f687f5007e2f54a0290891dbe2f7439e868f102e497a01fcecf17be10ec6628d91102e2f74339803f28a100de3789773006d035e37897790e3d02564b283f30c5622f43fa80950de6450405b8c570d3a0054645950d155a273c0698c45099a2a1456285fb179a082405e8be922720d2a069c81d2ab902de37985d91d92061c2f98cc724e2133c16795c8807323ac9c29346802b1bc43158003321a005401c8c1b27da1fd404a8035180610ec7c38aad1556273c4f089fb0c66196c4b283f3078e0a2c3e487cf0b4a480c38e87230bf22fa43bd8209017a3f0c1a54039802a64349f686f100061fd404a80390cb63b7c319873d13f6205c7fd403992ca42e401c4015b21a18ac0b1801505564fb45f487f50bbe0254b52934b12ca5ae4267820904360fcc2098aad179a44e42fd89cf017a0d2a00ad3ed0bb21fd485780150812385200ac1630bbe25945f487f5215e02546c58c1b0bb21bc43ba877b19322f3489e8c311546106c6c0848d08fe122c65586b9002a133c391819503ee15044078843102e06dc06690a880731fd4a02896510024d1a01ac7f50de2000cbdc93d1098e1c74391877b04422b2403482d90f92007440b865b3021001e3ba8f6a800700d40038003322204c401c80b710a21e9c0018007111600d49f693f317d222fc460867d0ea24eb46638c67183617cc06287150a7214d42678192807306840018035024a315c05b88510f4e001c446888900722ebc0dd88bf1182319c60d8ca10d3a206c0698bcd02263114c4e8c8b27e62fa43bd80d71806607c4248cb50b524b0206bc37d0449034e0018035000e06ec098888b01a608b462240d384be02dc0018035000e06ec650881b024a315c45f8c670d3a14d429b88c1183604c433e81a110a22bec9f980d7240205d40ec8d7702d6034c56a8a291376299c556989316f223f2069c03500064fcc0dd81310cfa02dc428800701ae480412f817503b235dc0b587d3175e2fa41c980431942206c0928c57117e319c34e85350a7214dc4608c1b15f600e406991530f6629a45358cd1136a2abc13888fd062a2de20bac88b111205ce03584cf01424ba42fc40d7806a000c5d78be90726010c05b80070376328440d812518ae22fc633869d0a6a14e429b88c11836068457d803915da01e45568aab01ae26144da89e113f6299cc49822b0c6a45440ba8172845714d429c8143171208ac38541a1800600d400398fd006a000c0d08c8b0262049462b80b710a2001c4458265037619f43a88ca10be603249f984cd099e35dc62281d909be30c4900842f1dcd099601a8003026204948bf826d04ca319a136c003000e22fc89a93fc84cb000c01a812522fe0efc09887a7000e222c31588c9045b35249f941a1800600d40d093f2844b10eca5198b6834300d40018007037622fc63385350a72222c098867d0be6230460d8751024a02dc42887a7279e331c267917f019203145f48d77032707ac0ec8a2e8263000c9f680b70006001c01a8c751a9a0494a078c5715f600e445f88c118ce306c65085370a7214d440d8aed15562abc4f089fb14ce414474a90db31261eb45a68b7923ee217c3648db8824b02dc0018007007200d40898c45024a31d46a681bb117e35440d08ca11c1a1ea40c9412580064fb40988125006a000c0898c45016e001c4458889117e23049d6867d18ce306c6508baf0be6331c40d84cf044a01bc6bb871f03b2082410f8c312efa2f320d0cca11036214463a938d1aa2))) (q (q (ReplayFast.packedGroup 6 0x2c045e7805f18660ddc11a934318ee32a4634955b0933015c19c4485890a12463c7894b133627b2242cc0518b22ec406c8ca318665774c8e92c3226a2fac03a8f5488df153c3e5446d85f660a2232ce491809113602197e0887f22dc45983af0f3d10f62638cc7029e338a211d41f0de21ddcba14421899a071a205c17d1815101e44f8862833b232c0ce83e687fb31bc1a78c5087f32f0c1a78bbe879b10bc1e5c0032b8d0eb60639418873f54749ac834f8d260112199d8e31be62ef213bcc3b2fe231ba101c8bd0bb619cc00e8157234e64b46764141866609dc7ec88ff26be05047678bef11961e9c1a7839f075a2f9c44c8202875b1e9c5f7935f1fb23b3c0a0827706660d3c44d839f91fe232c57d8c75193231145f48c8b175e319c34785bb103a26b447986610cba2abc74a8df32a82259c53688a10fd10d3e9af8bef2b8a0e1ca634333a6be50ea13bd35f17de5034a1d8bef023a3b3c9af827717d22f7c5ec8be317b64264667427797de047413b935f11420ccc1a7889b18890d3e7ec88ff26be2fbc44d8c57190261341c395c518cd0cce9af889b191509de767935f17de2d2c08e8caa8407226c5658bdf17b22f7484786230d1e11944794141a6be2fbc3a583870ecd04d697285030b521f1a08ec5d91fb23b3c28781350282080c76f86850ce62384199811d04ed0cce45e82a329ca572497285490d523a3213bd35f298e00543d1838684073f642ec850f26be22f447585f31b02133ca63411d8bb2050445e811d11d617cc2fa8d81098615c406287cf0406225208ec3ad0bb205041cf8ecf1fb222f476f86850626238419482770be2031414e833300261af4a36952d2c4a4b9408e861286673aac226970c853b13e47844277875a1764856834f04ee12a465b970c84ef5874ae4829d00262e0c30741418de61bfc38080c506665d2209acecf02820eb4023827719920f3418983cb0dfe0314b0e8134879b00748c48d80879722f434283132c260f2c8568135097e58721e5c0c509de470a0a0d35f0bb23f6476788bd298e448c37987f51be213349e786871dbe0c4c47087231f363dccba4814105a62b242a48529262a04ac093884d28da124a13bc0c904ed0e7e45e86732ab659fc00e85471b010e1e767935f117a1bcc3fa90810e3a133c2638d81288e57244b282cd1dbd0d6e847901486931a1476f867311824d1c99d976e867313347498315911e149a189c6851dbe19cc45e82a12d490c3637b9800860344fc4bf42c3911e17d213bc3ad1ea509c64528270826f068c0d5813684e3226c59b426d874a277c2228f4b2745099611483a5071108f619d88c10df22be4c5387fd04a60aac95d422d9e76402c6e1422ba2420ce476442258f0a0ea426097a880c3018443b41f78bb244845b18688828312bc0a041f39fd6396421e40958de617643bb9655118a331c26390b1031242b2030c09500c2309449598dc839f1bcc46297531e2a224cc5341c7ae621c7429881c71b42204a0e3c71d0a6214b43fb910280c3018402241bb812661940268e4a83434dac08441958dee1bc40f941938f1e133408485310dbe4482003c6f10f1264dc69a93eb20ae2b2400388c90326035c12995a9021650bc56c4193a0ae2b2411082d905a6064c2288e4c83271bc43c492a502163b82054cac9216502663798e090e8101865ee976d012a24a462e88a501322f7403080f3178202a41728c390bb248b45408959221a00b446084670326318498e8bf71d721bd407a928e83271bc403080f301522f045ee809512523174452809918721764916889515022564886802d256e2d3c1a140a984f2229404c906d103a22f463087771c29018613c80a918c21bc43bb8193102e41b498c87f5117a01820c9c0a918c2312c0c998710eee1bc404a892918ba09e422e8ba32dd21b1c5fb41938152318404a89291f7e317413c88a5013223fc5e088f3155e3a549168c3922f614ec02440a9812a24a46258bdd18ba09e4452809911fe20740548bc106324c743ac97af17ee30e404984e0815302a4c328bf6824b389474840a9812a24a46258c5d2dd25cac5d14095914a0254612804501520d3421a81931a9e3184c6e8099024a244440e80f311ea35147a28bdc8327064c6a78c6083275a7c04a804501526374092c727184a2f041a688a5013209e498e96188153011404a8c25114a2fdc8798c69013224448358c390152312c09281932e72353c7df8e8718c1064e5fb970921e631a404a8c25032631843bb92a31f1a2f720c9c0450152312c5fb9709178222948798c69013241ac61c8771012a309448884df103a064c01698b32cee531462e972118c502a65ee90f318d209e45fb970920d63f8c789906d008a025461288a5013224445e08193015200b20c9d0f31fda31a2092c61f1fc62e8a04ac09518ca02de3c488b2812b3f4405b8bdd1e9a21448358fd1012a31840228bc11b762fdc1bd8125005a10ec0c98194824b2f747a68bc117460e4c04a8c611b762fdc11a8c392f4a312cab585d92302131c066965506b2605c63140b7816e357c5fb40b7914a3d34022885118ba02dc6348bdd17822e8c1c9809518c21d6411a906b2cd630e4459933d230216ec31284b9324102de62e8bdd024a02da04acf4d114a1ddc6ac813118ba637451a906b0129065621d96648327) (ReplayFast.packedGroup 6 0x11a479c9873202900460058c59090a311c65185db00be31dc0528dbd00962ec40eb8c8d0de2019cc21815b042e2f3c00898d10a45004664d87710c2e32547279885155a0044a424217874a017c7a7932f14e1056e602806703ae323402f80a51b7a2ec4158800b18b212146238c770c2e247c5f5406783ae3234378805f014a36f45d8800b18b2121463b9431194642847878fa7180a2facb29837701b208a4033835909a6275c69392a5155a205c0ad94f711f9075e02f80a51b7a002c24281cf21423c3c23241cfae1e326a052c00b090a1e243bb8d831935017ec25894a8017002c0528eb5001602940e785d90de21e2402f82c115ba042a02fc00b014a073c2ec87890de234a402f82c124e6042c27e80f708aa4f1c9f580071dea0dd402b948b20e9073e00580a5090a017c3c48d2318ee328c37588b91d6a30141bb8c33004e0184654822904ea4902013c6eb169e3ad43c486f11a52013469185e1004e49cc6cf8c0f2d8d029602f8bcf00161e246918c77090a311c6518c8d0ebe029445c89eb17d60ddc1d58c33180a4ac41778c9518d21bcc3f695ab2ab6009c41d8012814b002c3c48a071762323402f8bcf00161e246918485194630cc9a298e505820e6405288b904ba2fac46188c7192a00b4a7683f513f1029600587891a4631dc2428c470c4a017c5e78c8d0ebe328c03085d9213646045f580cd2ad2113460e898713025d4c6788469318a325202fc00b0f125c8c78793670581002e64d8485188e328c57f800b324a2f3c3b8805f129636ec16d893717d64cf43bb984b180a2afc5d881d7098e1c348c08c8d253a018411a8043019a36ac07c885506b2629c052820b13b2275c6ca8cf1155a09bca618731061e231467794f70d4623f202fcc9b090a311c0059925179e1dc40268ca318ee0ac4c21805f111a085c0e7821904ca2ec4ab584b90e2a0104153806084cb0ac46518fd1076240946e64219918a231cc1c972904ca516a0e7c21700be223444482b118ee326c2428c47001664945e78771117222cc6de83a50912120c1158219039e6414c1c9728842f017c4468889090a311cc2182b118ee326c0059925179e1dc42ec8ca30eee365cad48d4f24e636f41d284890906134c5d88219039e18947b6906d307202566908aaf11e5017e1588c9b090a311c0059925179e1dc42ec8ca300be22e44598dbd074a12242418095112a086421182170685086663b8bb10c4a301445c83770562326c5e787710bb2328c0168f5d2b5249cc26993cb026b28342348ccd05ad025644886f50dee1bcc378928f29e602c41f5405f890a017c37a86f7251e54bc97c405f8eee0ac400585d91936121402f80950d22086426384cf008204d47c142198eee326c00582b100be025434899250bb2328c8908b630e4642c44e190f51b9902566468c77090a311cc928bcf0ee217646518c9529e6016481c83a527d65ee43e980ab0879017e2ec88950eee0ac463b8c9b090a311c0059925179e1dc475c8343098e55ac1d8805f2e5202acc1c405f8bb222541a184c70eee0254063912a8017176464d8485188e328c61992c3001631dc49d88b31a9e1d2c3c88c8d253a2f3cb3b922d183a29d402c8469192a449c37988c52caa031c020912a801708643bb879100be08643bb848505b6002c6ec933c80170cf42ec97b90dee394c10c8791179e121416d92c31866326c6518beb267a133c38c98ff06ca3b2400586e70d161ac489e925918390d9610c848505b64cf438c8715067a22dc2ec97b918662ec43c88bcf0732311c021984b0eee1d2c36c93091d1a134c1b2841f239223221b2c6f7179e32346198c9b013255f4ad6822916790cf62ec97b904321214458857e8433121416d92c31866176464d8ca3117222cc25184410032086472983a92f722f3c5f5833d0d161b643588ec9054a44f4016433d867a1764bdc88b91ca60b6c68a8e8d06ca13848458ee3099e166c275930900de47c44a444eb843a5f9c168944889c31764bbf87431e3e4e44924821d129108662208c9b2586121416d84a309c2345474680f9011a06949df86e726120864b9844e1916622e402586d90d621acc11580132f0e5e241da88d90f71110664d92c3090a0b6c25188b31172012c27086d90d621acc7648cc725b2004c05794db2916140cbc498a70c8e11041da821f04960a0a270cc9b2586121416d84a31172345427083a925a603d2270ce8d1a2a033464d92c3090a0b6c25188b906ee30cc6518c052f1e138494491852a5e4e2c76497870cf619fc2758aad13ae5be45f544eba43223d464a881723724e82270cca3253a39d447a44a3917212146238ca311121bcc378825d192a3234115978f0eae5e14c2294c4890b1e3c242906b0922128c49d85d9099a4bcc2fb93b70dea1bdca978d1489471214248878f1a46128c04998e511724dac63b906b11fe328cc9b85d9099a009484997b52f7214c432d94931ad616bcc4b44a3890a1e3c24882c10bb2133429392f2890b128c242878f326e2c3c2668b81092227b4bfc8d73179e4c2456483b50bf6163455e44a3890a1bc43c784a307524dac5e79937099a27b4bfc8d7309964c24564988b0b1a17ea251cb0f090b121425183a51601128e242878f09462c049b581931165128e242878f03425cea242cc8d1946301424296bf2dca)) (q (ReplayFast.packedGroup 6 0x23fc49583b3180e2fc45e98bb7103a44f418c87592f5e00b45f98537319a018229bcbf517fa30045db87590632301c40e97af17e649bc3e98cc3062b341426683148a5b09e4b8a45298e0a547a218c0030c6508ee11d843106a907b64b181ed1345148e27b877f1c024a242f280f50c21146613c964a8a27227c01e44f984424252270c0030f6101f603e89c8894717e405e93dc890b1e2c26685cd088214c410f804888cb35dc0648f7288831e2c26685cd26122df46ce41e783ce2d942f2430183be19f466e95f726de0c0221ec21f2129107e52d8aab3189075e19d8151118e176c86e88391d623df433a81d7265d10361bb837b1ede2eea0c9cb0120d64dac0c94365918a0aac78a8f672d490d7e6599654867b1e4434886f305f10c3e764903522e23452171c1bd087227e2160c669033e231c2ed86af198e119c0af42bfaea260c215cc6b12efd0a9e49991e684eb59ec1f7426f86f62eea136c2bf189d034e0498c2081730cec47b88f3084e205c8e98f050fda4c4c3798e99118a1f2465d80b9055202d4751409f926a419201ec00b04f224a404f803d01a611742c2867d111617cc2fa81179cf615dca9840d3801626a406940f191820024209826c81a7002c04f827901a603c460b8dbb2f3e1ddc08b4265808a1834308868b019a39d447e4117807a19f411540f18016027c01680d3020e059c030803d008a045c0788be1174e30f46278bfb06fa62dc06c861f1c45098e5ff8b9917e6387c5fe40f19546222c33e82b901e1083e5ed8c5318aa2fd45df8c51323e103208bc00b013e36ec06941078e0a059c022802d007a24a413c8585182e19f46dd888b0bea02f4c5c88a1172e2f6c08b8bd281a72f5c06988a1185203c6494988d11165e7c33e88ed0e2a17ca069c03d12523b640698c290d1a5e7c3bb810723fd034e382803d125219f42c292c51116061c9488b12807b24a445b83b101a603c401e980881e324a445b83b104f219b445f8463245637fcb788ed91992076c37486ef0d5a174201ec279022a034c0788929116e0ec41bb973905b6476c131803d041d098e0308045122224a413c907b11422ed41328bdb06322f945108acd07e6496a069c929116e0ec41bb973904f20b6c8ed8115008a29443228d4f2e4200b483d8f0700c25864131869d122244f45de80d3178d03c649488b7076209e416d979f0e96476c08a8045178a52246148be1122203c4016913d001245d2078c045125200f4735800918fa1f4c8ba8f24813f002c4948279119e5e7c45b878f0f3603c41d89739022a09e404f40f1801609bcbcf878f01e2559a137c8bd0cc5099640d87a7267e2f845eb842f12220832078c0450f4e5e7c3c780f12f3e1e3c3d3820f9182083a131cc2d185e2fc4615849f1775086640b82e31a55085e412823120fd075e3f882a302be1f2c6b2854b0025073e3378e6f1c661e0c36d41cb9a3e3ff2063d033196e1a2c269960f11e502962d38371036a165203ac8732c5100464ce86d4801750cc6518485001631640088c3300ea02943bb86f1323a326c9618d9706ee031c8d5972b17d6594c7978c052f1e2f3c11484c7063229f42c8872118d20fd496a8f6d1839031e05280751b2e0044c8e92c319361bc43bb8c33001631642428c4719462ec430f80c7179e30544fa8aaf039634d45f59653221a0d7c60e963b1d32018483690148397029400880c7076a365a063c00b18b212146238bb10c3e029403a8d97002264749618c9b0de21ddc65182f907523014bc787dd01b2275c6dc8aad18d248640638c94814b0044052978f090a002c64695b300ea311c0e58ca2814b12140058c8d2b6601d40088ca3188e0294a7681cbb23a326c9618ee6814b323403a8011001631642428ca3014a0184c32991d19364b0ca868099249902960cf8669118e176c2638eb12f72441a03ac011001631642428c47194631dca1893450c2e01d4aee80a50bb6073c64695b303960cec74c8c952926289cb4683a9155a2f3c3af91588397002c008807517624d14a188c330396328a0e7c0a5002201d400595dd17624d14a188c3319461bc4b1d81cb805a53b48848ab312b25f8a052c01100ea63940058c59090a311c63b8617268a50c46518061014a399436880671919029632d80611946002c62c8011186631dc03a8bb117d655a460e95dd090a311c30b80a51166619449d8bcf0396323404c875f313a32520e5ccc730ca1bc469a9653000e17d4129948b00ad01d60528075235630120adc6f12f42098c65a84c11cd2054a03ac0a500ea599c5e74075802230cc1c0825f069a029463b800b090a328c03a8c8d0de2353cb29893b0ed208a48ef8ca90e4231a46fa955b1a2501d60088c330702097c6518435069a31dc00584850e4e073c1778b151c4231a440b86f32db656c48034011801612140ad8c8d002202940e790a11e1e24d46028bcf116a0ec46db401182b63234651800b002201d42428da7179e075c3c48dbb22d2072c60241d79b4e2f3c49b815b191a002c2428fff1ab236dc602415b8eee252cc928bcf2f7630143788777002201840058c59090a31dc0ad89eb2ca62afc5d882291ef5056e0058c59090a311c63b8617324a2f3cbdd8c050eee00440308ca319360ac43b88dbd17624dfc06c8a2d00f2284c40b962f2795019e5258a471376) (q (ReplayFast.packedGroup 6 0x4b7c7df85a900120cec7f18ff30b7e170421393f70b4a59742da90148b4b08941d485a52596180a2e0d06d114a1654a6f85bd11f516fe7ee85a50bf516f65578e9520da537c45285bd0b2916d65578e9506665d5a2d4c62b20da22942ca94df069a3b945568aaf13ae3a542d48fdd0b6a5bd42de8d632dfe5e0c8428763165516f61e595d28b6b537c21a97c7264516a645285950b5210d4c0445a9914a1654315834d2dea20ac315834d2dea5d5c452859520da537c7728aaf1d2a2ab44eb97a723b62cb4a3288ef16565e043a686488b4b4ba4948859d8e06629a0fdc68b0d861654347806103f6118c7598ead129d07ee460868b281e07ec2f088eb218a194a2cdc02d183516560228ca08a6b14e429a8f368b233b7c12145118a22619a2c7c78d0e39163619582de8b0f1c04966458586763ae467286fd0df6545c07a938906e915fe6778e4689e713cc009456b8fa6196c47545698dea189a2a9d23111ba154a2aec8eb0aa7117c1518ede8a8313fcbe243498d0e0d2229ecf150f4206bc0be98fa8a6f16aca9286bc8a5b1bc475c877b1a69090e0b18c79048510f63c9843c8a5303141de4511b0be0312205c33b29f6102c1f8450f8006372a030c06117b9143618281b50b56004a265c9391e8607620eec9311b023ee424a81dd103d132622390d488430cbcc55435d8f2646a2186c33b05fe0c0c6b283e908160dd2030c0611136319a0e3c86710c20b1c2b38b5482570d04b00412982220fb2093d7510aa5021e3bc86f1010e4bca090d0cb2bbe0fba088d787055d021e26697f90ef2021c0888f730bf614449f641118ef21bc468287ff326e4fb2043d387099a5fe43bc8d730b2648bc77688930de234140908111010e0324a7e91b92ed1021e44987790de234149c384cd2ff235cc2c9922f024204441ae85ed1dda17642ed8163111601249748531030e16bcb4d80870cc647b41de4087902e1f4c9f68087008a002c961806125ee227c58c8bdb17ae405418c9117155d0486266805710da03246ce4111a70e1334bfc87791ae6164c917881715921764449888b0de2341409084651012033c02490cb239a0c341f88aa300c6226c6018ca118ae32645d78c1b022230c2090d3870ef213343788121038e01240958b0127d904863bc93870de234149f684911602049c1da812b02520484aa391b8824f4e1c26697f90ef235cc2c9922f1dda17642ed81630de2341442596dd311649f497484cb024e3c6a186c5ed270e1334bfc87791ae6164c9178eed02c6222c3788d052ed60c1421085310092032418691b9109510860d68ac91b4221b42e995df07de114c8f693ec86bb1de43788bb9099a5fe43bc8d73049a164a18ac7cf0f9254942d28e5a84c71bdc6ea424382c617cc2fa84c9291601ba101c8c502a2090c1a1815f0bfe4714154801280cf48c4339852906863e72004d80b00125c5201fcb0109220ed2004c009007e012403380d5919600f413c917a80cf232c01e8bf900122e645f9862504f23004603890f00ce2ff406a822b17ea52bc74340d5919600f45fc82791802301c487806717fa00245cc865b0ce623e44d640cf961e14347ee40678a5a300403380cf1206301a067c03d0a1e2fe2033c06717a6227c5e98c05125622846a78bfa80cf019c01e853d001200fc0674067b01614b43bb803f00ce30147e5906d18020024024835d0eee2fc40048b9917f2072401f8bb717e6188431285bb182a29fc52687610daa1764a57406797f200fc0048f7717e230040248bb71732232ca8f87770de210845f980430c4a16ec55385bf0cbe205c03086210bb643fa01fc0d500ce2fcc01f8bd31702330a033c541062a52bc0048b9917f22fd430d82630b7600fcb898c052ebe2fc40e486d514a6256452384690f0a142c456980b0de2301c51980671c9e01845ff90bf040514a6339820311be4dc2131c541007e23fc6a1873a81ab14b4600403f807e15045fc403f81aa098c18a803f17a6196c3948cc2807f00245cc831517ea186c36194af17e2072429b8bfd17e65c5413c803f18010c56079971484c7098cb8a40d5875e035445c426381e61b0ca57831501e62fd413c8c0100120ebc4958fd91e16098a18acbd300122e640798bf50c361b0ca57827917e214dc0e486d11496291c4dd84692a72301cb709357198503563c883af1af65ad2004c00917a60c545f880d5116235ecb8a43158012035445883150f221e5c785921717f630045f98bfd0a262fe42948c0501e6301c5498bf4862b117400480d51162330c58087891b2e30045fe851317f22da4603881d0c4229d423492b92b86018206ac315117100260048bf320d6602a004c54117f23f448ed88b32e2630140048bf701aa09e4600850b0f3e362c836862130a629d22a0c51317a514f63bb951e8a6f2fc439d91eb0079143e4878c06862b5c54459979f0a1e0c54c05450f8ce6143a18acc070a5a30045fc83b3176e0c543e987f5101635dc992846517fe03242668ec917e662145fa4315980e23e418a853d0bb2058c2ee80d70a6d14f660388f90a5a300445983b10e762fe41d988a50a76235470a80890c4229d42348ad08a77331c2fa85f3018a03245b584cf0dee341a287c5db0bea0ec413c88bf08c6143c9b880c521ba0eb4c05453797ea2ff413c8c01119600f45fc88b31172) (ReplayFast.packedGroup 6 0x2ab4555874b1c4a27ec0f190df055612ec72185be83c7002c13c80451a560c3c11b9442813f00bc01e804500c25d5c347809e825304acb77822700d2007204fc02f001603c4c048059005e002c0a4804504f2069404f81e302523d82095c7010255027e5578e951556299c19d8349118223ac04f87fd0e02089c09541e38676105c1e98c0b06e90696b5c95a482530164094870127525bbc0954129805e002c0a480f1118209e401e804506765694bab8aab155e2acc5338e9512b2027c1f9841702520fc4213933f1ed20e3481498f482530cec10285a50bb24d8204fc33b069203c4460827911d63bcc2de4059805e002c0a480f1118209e401e8061008a0cec1148253040207f412293611d66176402c809f02525ae418a8aab19be27ec78a93a906d60d8c09d863b0a661f4440b8aa52b1504a604f800b04f2011469595a52e0e506ca1198bb155e297474a8efc813f002c13c8753190631ec3ac8bc4813359e4c50942280b300bc01e833b001608049b085d90d7207f40fa8253069200644608279100a04a4394934b108a141446f880929f6175c2aa85ac805f02640178059074a11141c489df266a027c5808129034a07f40f1946701ee55ac267934d07da63ec0fbc17b02fe3b220f1c8cb005251a20d2c059074a4cd4580802f013e02644ef838902523dbc0fb888b1112111446581a504b2023c04581e30052039c28384c7198e12dc2b98d3283c7078c2af956a83c726ac95683ed2a5e103c6d141a585f60f6c157825900d25894b9581a503c507de1d289df0712111419d81f7314e1bd4058850883ef07f479583f127e21044c7d41298676231434886f3314e0aac18a40b993f6197c2184059a66a00bc46580590d221bcc3a04059919602640228e35005e018405c89ed12765c24b3c8059025232246439901187d04a602280612cf20164347865f119624ec7f18e352b4a2ac47388129160a3242094c8cb008a38d4030967900b21a3cad28aad1c4a24ec7f18df709a604a42ec8611019a1132094c8cb008a38d4030967900b21a3cad28aad1c4a37dc5578e9519821ae4a3d8385047901664658e3518e6309c6388c6f17861f5c1c2835300b2313205cc8cb013200bc09480b92a3904a63c484cd16024dac08485310b9207da05cc78926ce1e248d5802f025255ac8c080cd0172113655682b9930a227c5eb8bb5172e2f640acc625089902e602280610d1e232c04c8e35005e227c05c4129805e0114030868f1196026471a889f0f1246ac5f180b91a8e3902093c8cb113e12944c68afd137100be04c88cb06764cd404387770de234d4bd097bb057200bcb2982531e5e131c0038057291602144549132805f0cec04387771a6a3a643788801024e3ae4bd0802f0216289456c800704a6200c96f815902510ae646589ae805f1df445c8451089e0d8c2a0802e854b09fc2da85d28133018444e8099266636ec4658d252586513402280870eee34d4ba9906d054a55bc0b0cb4902c107fe56495a107d9058658c88cb03fe1f5c0b041ff913e07fa152c777289a021c69a842323561bc419d8e5305724a2493c8ceb054a41dc4a4837509d603d204ccdbb11960114030889f266a6194c8e8193258659e45eb8be3211e2f9c5da80990632495c5f2886100b207fa186c30d109917564839015155e3a5444f95948b8302340458654861b113c18645bf918259cc66f83ee891f3d9438e42eb9182176495b90dd0dfe03d4ab6949c81e324ac0784149919600f447f80f11995008e23180610bfa299c4fd845d04f241b4465803d00062284bab95670f623f543ec87b50fb618ec319816f1282374c2d998b90292008c30d86cb174e5afca449931178905263ac848f1ec1008e75384e72e4e0a44175814919aa3a9484840218042008c1a545a58b4a23fc4958463119600f47df8279114a1654ad28aab14ce2abc74a84b311820cec25a859d0b7a0fcc559895920da0a2c0fe83d106da0ddc1d483ab2ffe4a5468785d48b7b09e4836846306762304465803d11d61f4c13a828b0f6630b46488c872e9a2cb49b48bc884eb09d41f444b5803217749de98a68967118c465803d1f7e09e445285950b4a23fcad28aaf1d2a2aac4fd892b0d722114836833b1182196c47086870d0a0d240b198a70e0612cc25a85bd2bf619542d685af0bae4da4c8191ab16fe1d2c42f88672f7e5bea2dece4300c11696231833b118203c42d28edf0d0e0d2420a98a711ce1c0c16883ef04d6005a2d2c463119600f47df8279114a165407894df2b4a3fcc7f1906d0676230447297e50fa63bcc2df85d50b6a16f421385a48977196c46088a50b2a09e4465803d0106537c31580530b823efc2ea84bb3172562c4798aad024a597225dc81d0976423a2eac27927ed170619d8f7d0bb2448486e95d4847b134ca108e8d18a9014e029823c861f09e4465875504f2020c465803d1182170447584170baa0c3c2e945d584f241b44528595119600f404194df155a16d471280f30bd222942ea85948b8309e483688a50b2a232c01e808329be17042e98aad0b6a38942f685d5844a17522f6c8cb007a170413c88a50b2a17a6c3885d5a8862284a3245d3a0da22942ca94df202a59722e0c5d9224249ec95b45a9914a165413c88cb007a196c04194df0c562304b0a88e511d25f9483687d31de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ea466f961731f23d9c03380ff05561c0400c88c5005e21cc2a7962931964894b4e86e72a4a205404385d081ff0aac02e895c81e3019c462802f02c603fc0788f7d0dfe0f740998455244a1f4425584af0a9244845b185f71d1a1844acc86bd0db2467a099c8c501e23df41ee83cf0dfe03fc0b1806700c2109c0998279135248c4a6f8fbf008a23dc55589fb0292075c32d88dd0f9e078e299863283af26a40179231003a25948d184f48293069cbdb4133918a03c47be83dd0dfe03fc0338061005e002c09987d10f9e205cb4e92c3008a3b9455589fb0292196c8ce94328293000c44f86330d3a2f6a099c00b118a03c47be80ff00ce109c25580451b82196c09389071ccd049e2998061113e2f6c34e9253159903c60b188c506860d1c09387c507de04cc07881632caa00bc4d4923111c2070427a4133918a0d0c0b18347024e1f141f780f124624d1c47085712241049e0938163068e0d0c07f802f10e603c4ac78edf0266004c0d8939d2916332400e83d10f9504ce46282fd2bf6337c3e5412782c60d1c37c965501fe00bc9128b0d2a4903fe07f935f001613244628f7d0dfe15241ee87cf106a1a4499a40ffa6be03c60b19655013d02660b18e7901fe57f40e04067918a176c86e80670bb6231426494770a9619c49978659269a0a8c28683ef112258aa033c8c50bb64374033800b02a200bc91280990cae1534b2a98c2813323142ed90dd00ce002c99795e72caa4cd2017c33b005e231c2ed8151008a02647be8eb121be3a6433986690ce24cbc0eb815f001657b4151941512764ce4a6591a11aca0fbc7f1842700260fccb9a8a73235e4034b5b4099805e118c0059335005e118c00582c10676231c2ed88950de2026407881330756097409340f182664dac1d583a5005e118c19d88c70bb62254c648069320603c437b86f122361e3c0af8d9b0212113c8604133805e0cec46385db112a03c437880aa81e34ee4017409fa66a002a04cc02f075222e43c887852ded01660c5842480a7585c1b2402f867600bc00588c100b2629c04c809f00a61bec0d081330382079486580f111d60fbc1f582d1243d03c604c802f0016027c0d081331182016419d98a70df6018413c80531a5601140a480f103c659740e081e5017a491480a8ab312b22ab44e7803d2eae1ae41f98415252a5ffc2c88d63097a0c3c70e977483cb230419d82c3314d07060b19724834361c41124133805e002c343865b007a078c7df82790132027c0298d2b11820cec02c98a70df605240788061008a597480a8aab13f618d409d85c103ca06841d580e7018a04ca0d0c02f001609e407881490132027c0298d2b03c6597401e97571dbe0adc32d804500c20efc0e092450341078e017800b11820cec02c98a7013e1bec04c805302c600f40f141c1877e0114017800b04f203c40a48099013e014c6958225038200f4bab88c106760164c5386fb02c6186cb2e81e381ea3454308938321d107065ce8b9531ea2eac1068ba683431a3c80a8ab1132e18cc31a8e71155a261403c801f0da21b3c0b68fcd0ab6374c4a0409f813200bc00588c106760164c538163013e03cc0d0870309664ef20d0c09f075222dc017800b007a016404c81a111820cecc538163029201840228f7d0976078c2fa80c50381078e34288dd24fe256a0e0c8c106763df41d488b90e963d6c07981a102c603c413c85f50be6522ca97801d2d76381c1f9842707a208a4a3797ad155a2ac440b8e251ce209dc39694bf185631448068ba8813f00bc005803d00b202640d08163029203c4460827900c2011419d82230f3e46ac92281c11efa027c1758edf0bea17cc25d80bd2196522ca978d65003a5aec1f9842707a251bcbd68aad15622acc40b89cf1c4a39c44ac8277297e5ffc70e8bbb177e40345ca41c191820cecc5381630e0612b4ab584b30be50686460833b314e058c078827926d2088c2c88069013e1c0c25a99031e9212ca04fc41511821ff415182df05360cda04cc02f0016230419d8059314e1bc404c82e516021e3c0d04099805e002c19d80591182629c37880f1007a027cc328098813f06ec0e04099805e002c460833b00b2629c37882792cf2058c74c88451a561bd47e7814901e200f403080451f7e1ae428295a5155a2aac5578e2513f63a543d780990452080432d88e10d0a18d42aa85d7027616b43834059805e002c0a480f1118209e401e833b00320d2402c809f0dee33dc75985d903c61ca41028201055663cc186880e8403002c13c803d1a560804a32420587525cac23a420184f20114ad28aad1c4a51ec5598959155e3a54b3c82010f5e0264a2982051bf20eac916838d063208cc1b68c4115b6219c213981d19ad0816a2983331bf21f4c916831911d62e7c1f98ae484031b5c63941e3810e1ddc0c6409f80b20cec017800b069200640a480f1118209e401e8061008a027c02986fd283e34ac75985d909825d5c100818d03c630bc08a98f518aa23cc23a81c90c362ac44588e710b521b420f1c2791ac60a940f18fc8840300bc00588c1013e507c37e805300b209e43c192352e8a113cbc3840b2a6d078eb2e82792eae01140c682a5116216241b886173105027e02c833b005e002c1a48149118209e401e8061008a027c079936907523efc35c836d08ea0694a1791ab022a) (ReplayFast.packedGroup 6 0x48c4c2f88e11dbe0a8c1f6418997b6054644f800a8273231401c8075102e26a4335935d135200bc004813902a25c041bc818882a304e4030804522d226a401e802f0012227c0a88d3b03135cac8d74151808a45a401e8d2530e24bdc2118b3f0ba904e68b481339cce00f207ec8c500ce01d409486ff21ba00e440b802f001201ac07e8187031203240c083ed040623ac93a82a90f86002c5b184bf098e12a409980450272004c0db868b02a240442e886ef11fe24dc4798a1b155a275c0d382290e8a1e1493641a79b7e0d64b9e8c2282a321c44a582a6827316ac2cf86e68267002c20388170012011435c81b71072003ca0a884111e623bcb5b8b292ae103f603380750252231407e84ab0f86473c2fc40fd918a4374033807502521bfc3e780972a5a01a401c8817005e00245b185f506be12fc32d8edf26120614005840701fa011435c81b71072003ca0a884111e65adca658b252ae103f646280610dfe00e403a802f019a3bfc07e808d0016101c40b8133116e22e409c886f009a1e148084133808a0ec4b6f89b919964d74556807913ae185cc2a403980ea019c462802f0bb2437401c8133010a04a2099c5d916c601a403584bf098e12a465c86110c1a556c06492e301da4762094c8c5034d00e609988c50bb2437403a8067025201bc73c81510072069e1a18e3d068d00e646285d921ba04cc094806f1cf2054403a88171efa1bfc2618545224200e414e8ce32a5a4c049488edf2612134c27784fd002603b468a868b008a609429b88f32e462ab46ab8e250e5659320a8c8c5015a3df437f854528d504a609988c50bb2437403382a302a217cc764812902ff22441a184ab29c9054603385d90266054420a82a300da2314017817f234222441a194e519a6618c25786890c2218342f181b30db222da0bfc0670bb204cc0a8841507ae05fa0a8c2a3118a0fa41f688910686539466984af052904ce46285d900ea019c3dd92df07da04ac66491b9013d04ae03491cf0d3d01d603388c5005e3c140b18075054604ac44883430266069c0e0806f16c612fc26384a9197203240a88ec8838316044e3413380ea04ac1a1889100ce3c141518163118a04cc0d3c7c7197615145b1806e829323142ae413380ea04ac1f183d5068622440338f05012e0aa40b188c5005e052400781a7095204cc4d4855319921ae42fc985f030249d40db413382560d0c0d384a900ce3c140b185f302560d0c0d384a900ea22440338f05012e0a8c0b188c5261204ca0d3c0750f7e04ac1a18b5300ea04ac1ea834300ce00bca1989a92462154cc2f84f4829301d43df812b0686019c78280970546058c0a481c116a651f499a84bf0986069a0e0c4a909f617e43488150834f002c01e82790d7252f20a4c02f029226a491887f51992032427a414980ea1efc0958343118a069c5a18148834f1fb4a194149807213ec9f341338be634cc2c085730f8d04ae0338f0500ea025c15482a302c623140178f7d314e3a6437c87c502560fac09981c10be617d4121927f0aee54bc115850503ca3d9c0a481a70d7224dc9f241e5918a019c78298a70df200bc0998f7d038201d41518243045614140b185f52a5e522c74c85f324fe15dc09587c5012e0aa44d4935f0d7207a40d3c5ad036e003a0bfce99013d054676f94328293121c24688b68267019c782807505463b7c00581631d32630a095c075118a019c78281631efa0a8c04280ad00de57f446280671e0a629c7be80ad0585025e15482a3118a05449b6932f0026168c8e290d307c64a8203ac0671e0a231403a809711225af41a14097918a3df40af85fe80eb019c78288c500ea025c094cf7d015a0fc204bc09700ce3c140b188c511220d0c3e88127895617ca04bc07500ce231401780090cb6473c095806f02520b7466487f123720fa41f6800b0d12224460590cb0fa2025c8b48d2d008a4b0c44f9805024d04a678288c508be1f249a3934d11221bfc0568f2c80eb04a403a812b8b0215cc3e5407580ce231409491cf00e904a60338f0502c617d203ac0671e0a058c462806f00ea0d1c98a87f3168617da03ac06700de22443798f3f013d019e462802f00ce0f7c1f081ad1efa01d40af80ad314e02140949225058604ac664868510e611ba095c06707be01d40b18e99286504a603383df00ea058c74c80f1a6be50ca03ac8c500ce0f7c7be83e121ba1c042ed967b00d6572403a935f099203c4b4e88410d222052078c8c521ba176401780750bb64d7c022800b00ce59ec1ef84c908ba05fcc7c80610e023df41f0813b084e002468886070a6616643738fbf0c7628dc4fd89d715565ae447f8903120a51747e88051174a3134c8f8ce880eb019c1f088c521ba176c1ef8f7d0e0206b4017922500e9019e21388c5005e002403380f121ba1c0415593a90bb203fc09996a516ce161ca3696730ae215bc40b9397002613240d38f67008a1b9c13c8fbf2dea213447e8fef155a2abc4eb8e95029204ac09482290e7e4c5c0eb92d704de0d520ebcbd717b248b45da412b918a43742ec80191a1a091c3c28501117209ec0954149918a43742ec802f210a5ddcc388229025104ce07893a90556231486e8cdf0266132420898f7286504ce07893a919be231486e85d900ce0184099800b080e01149a296b9155602e41f3413381e2)) (q (ReplayFast.packedGroup 6 0x1ecc4818a67083d02b645c812d076a252cc2d4085801e00e4017800901e61e44c92800b30b622cc44f8d2311fe2f94b239805008a495c1e54059807e58742ec952f2236012c2fa85f700820d0c0078039005e231c08680ab320a4304c5388b32cb6120c17b871305060ed201fc041068617640078039005e345430880bb0b4e522c062850320d62c04266878f05ca00949db8059319227b401f880308790166849814f0d1215ec0e084f8808317640078041015a02c488d9914808307dc2ec8467118e302cc7d81af1a29003e017800f00821f4c02c814d0de2021c3bb8fef0e3e133c2638ac902c217640bf83ed010a5f9c42394b10be9021602c800f00821f4c0a686f10eee1c7c564802f010e3fbc263816102fe0fb41a185d926c222cc080808502f105fead484552ed505e62ec8c0b015a3454c2d86d90be9058637880d72ca61c8412b414d80b201043e98039266a002c01e827908c6230447588e720da018432d88ff2eae0114347813991e6049e55580ff93f610c2067c04d23a1016602c9335001623049a38685019e03fc2ec91211cf2507c26194db0e6a512a07fc00f019e1e0c01c804100b24cd400588c10fa64d1c34288e50e9623fc022827920da118c030803d1ee25d5c34788f3155e3a54b7d8067317204542dd97bf10cd033e01c804100b24cd400588c10fa64d1c34288e511fe00bc004804504f241b42318061007a003c7b897570d1e23cc55989592df60fcc0678067022a22e4c038377086a11c4a4483190faa2f22067c5d911721824096405980821f4c00786f1010e1ddc7f7871f099e131caef82d904424d349a380d700b23b22020c0390082033c080806101fe41b409388c100160114a0a807507cd049e0678777010e1bc4007802f0846058c2ec84b104a23cbc26788b31172049c9a6848324ed049e0678777001e108c37880870bb212c479788b3099e00bc2368893020203fc0209509268e24ea080c00f118e176c21140ff84f2003c0678087009a1ddc3788041005e3ad44b68769098e0d0c07f85d90ac656a4bd59273181e3cc432386bd035206bcaa381ff1a2503fe0678777001e00bc75a896d0ed2131c13c800b010e013437880412ca61c8423682571bea035c689886b1a4e14040468873020203fcaa3817903060fb207fc02f033a0022067cb0d007250cc231812701fe41b4020800f005e00240228fbf11e62abc74a812b019e1e0c6de81152b2a601c21a83cb2acd04ae6b198b927ee37ccbab4127824e018401c93b8824f50cc2ec800f005e049c07480ce824f232c02280ff007241b4020800f1ac6049cbab868f11e616d43aa41278bb22304a0f800f005e0bcc2748455088e4e2c6f140ff8082003c01c802f11fe3f7409380ff0bb26094a6f82b105e6378c27f84c8824f118c15840ff808222942ca802f29be0ac4bb084272dea243cbab40418082018401780450072349483689a9007a003c05c80870262365c96183b50936058408a40b9a66a00f204cd175189e3e545d340419a4a26a401c88c70bb619a40cf82c1283e4b9c883880d0d5a1bec25480412eb101d634780b91ff5003e00783af242d0176baf809e801f1e14c388039005e017403a88b3001e09f4c5880871cde264468d888911220e0c9dc923f01620264bc98ec92bf61b646d8400f8bb21e14c388039005e012c0078d25182e1b34378824b05f2070407ec9211025003e3c288b30bb224ec28f86f1100234a468e8b6f1a66003c26397cd23f2025c123821b27864f6204bd48b029902462ec8e790bee13442548cb880eb1e14459805d30e200bc50d87850072002447f80751a4a011483680911dca2ab44eb80970de2021c17c804b08125b7493889210452069a04bc05d013d024601c82c1277101d6017800930e201740ce800a80bb61c40178a1b0f0a00e4004827908c626a4079906d00ba23fc0228ee5155a275c0d3822900ce1bc404380912e8a1024a4a8a5480cf00bc27a405d918261c401787851f9e0cd2029c46d27aa0fb201cc02f00ce01d440b803900ba176c03081631e2a1e840be813b012e014c918935f199223fc0228eb316ce3b9429990d91555014e04b806700ba058c3d085db1e2a05f4c7d808d027603fc030803900ea205c005840700a601140938b670a6603f431d92e913f63f445558dfa824f46e499a40fda40617ea04bc06700ba058c3d085db1e2a05f4c7d81a301fe14f44d486e9126e014e3d08f1502fa014a02ec07500ce231486e805d012e0d0cb2a8347010a057c3e083e901fa049c094c9a9013d049e09386852865049e9a3868881fb231486e809700ba02b41618346812f017403388c51efa1bfc1f180fd0f9e12ac04b91cf2191025e02e88c51efa0f8c37f80fd0f9e12ac2a2853321ba025c09d81270be6018401c8075102e196c344923111fe01147df97ef0c6d049e02e88c51efa0f8c37f80fd0f9e12ac2fb8139252103f602e88c51efa0f8c03380fd239e33248dc943281fb17cc4628f7d098e03f4664943281fb01741f18067118a04aa02ec07500ce04a407e87bb07da0b7402e85f3098601bc0c385f481fb2314033807502523df407e81270bee130c0bf806e824f231486e806700ea04a404b80fd0dfe4a4409c81b3024e0a8c03784c319c650ca093c6ff118a0fb43e78d17024d025e04b8cd28367) (ReplayFast.packedGroup 6 0x27bc4da84691c36626c11488171c62423a01cd91d017100be13c802f06ee5352017c2790016011444f802f28662ed45eb8bdf0fda4c4c17791810942131c5cd8060805f09e4005889f069a01ea011c8b71166476c00b879103de55aa00bc5d90bea4484c2e822a801f003c056800a801f003c02c8085002e00e413c846301060bcc83680610cb601147df8427024e23f2007c059010a00bc0338023002e003c01c8c23185a30ac44f8c27001609e461796ad19e22abc727804480b30214011800f002e00e4056800b04f20c5c6118b31185a30ac61780b107662e7470f8c2100b26022058c023062e3dbcc0440ad913e019a042c51300cf008c5eb808500ce011400b800f007200bc004916917b62f945f1894b25e21d2c5da823512a61a2c34e8061208a432c9ff408580ce011401e800f005e005c47f8903010a45a45f18be71bd63c3c9eb406780ce003c017801700120214787893517c62ed44cd8fd11ad102160118bd680cf008c5eb8067007241b400b802f00120114042846300c22f6c5ef901509d22ab45cb89bb26fd021600b800f007246bc4f6946480cf2f7ca608be68047008c22e8ccb008300f448380448047010413c800b113a008a020c0230e0a04a405880230e0a00e4056906d010a005c05d874d008231340688067186e37cc07c8a7480cf005cbd396bf00cd03e6017801700461c1401c93b920da117445284691dca1652068c017008257fc01140418046010401187052eae008c3828039015a02ec058906d010a374406880f92d7e62e207cc01700ce5e9c5cf40d1807241b46e88705002e040c03397a7317102ee00b802f0012229462a8c7331ea5ba42ca40b180461c1401c80ba815b00e40118705015a02c405dc8a12df502c600780230ea600e4836802f002e3dfc0118085005e0024b5498ac810b003c647800f016231bc00b83fd004600e4643808519121f548368c51005e002421a95a52dd208445578ba9178e3a54b5f9667187e1d2c6f940b1804602b644e803c810b003c28c8023914a008c2ca403f8f1e0422011c017001e00e401f803d005e002421a800b04f251bc5598959155a38944eb84632dea3efc030906d11821174452808524665be41338379004631446278c53189a398411d82391f625cac5d08f690886072406883f3080214d45ba95c70ad64dea011c02f0012117401f800b007a02141bc8017001e00e421a827928de2abc74a8aab13f62ab44eb84632dea3efc0308f570862196c011803920da005c0078c7b175231bc394972b2cf2514a011c02f001200e401f800b08c601840078017007a10d413c946f155627ec7df96f50862196c5578e9520da008c1e58c7d0e522cb2042c03904f2005c007802f28ca58645f080598c5a1ca2011c03904f2117400b800f005e1f4c01196fb28ca5864394878f0e65008e3e9803908c6018400b800f005e002421a827928de2acc4ac8aab13f62ab471289d72dea3efc83688c1114a48ccb7c8433086208e4133865b190a23ac1f9847108e6008c42c86cb0e521eba01fc02f001210d422e8059155a275c01f889f00724cd40178009086a117400b800f17c6495cc8e8bdf1d7a05a4b958bb480b3003c0178017007256dc47a971b287e64741cf403f805e002421a800f0072227c00196472b8e2f9200bc017161a00fa020c89d001500fe01f8017005e010402c88ff258622dc4d483b52d020454450966280b301040569755015a016400b8039007e0104042800b2eae118c030800f005e0024022868f2c323e846aa8f54815b005c01c803f0082003c01796e2810b00e400b8041007e003c017974e80b3010401f800f0072005c017974f0079010601f8017001e00e402c8463118213a4209892b01060bcc7b88edf08aa3bcc2ec843f05a20104c8182750b39016600b943280831764007802f068636ac30884ef095255aa01fc0170a3d00960798150802f00e42ec802500321bd42638cc716c600fcb95902d0f1e1e24026849b00b2010423188c11f9e35dc7b888ff11621c8c0228017026e1154ace4017801e00bc01c81152a42006400480172222567406684272b6e2ab44eb83572df2103202cc5f700da070409e4041ae56003c01c800b0d12055405583b1015900fe01285d9059500962ec803f08ce0094007802f008255ac8c084a101f1010601f86f700b20874abe829f0bb2119c46380250082003c017972b04b659c4047808b07da140c16e8e8d0e3e1af43c4849a80b302142ec803f08ce231c03083430dee4d84005800f008a009401c806f24e2133cab5982500b102b6007802f271d02162ec803f08ce231c03083430dee4d84005800f005e00940348b632302128407c80c91292609400780450072016644f964700ea2f7a01fc0410bb2003c01c802f007e54bc8c2911b0bee17d402c80690cea1a1c0c5867f00c2002c2af808f055e0fb42138459324a0214459848311710216007802f008a00e43a5878920da505447a8aad1c4a01d4a2240598bb200fca978e7900b217dc88d961d019a01041a1802f010a02b43a587890e32564438a88c10016616cc7f926d001e00bc022800b007241b40048937269a0c8c45b8f2906ee3a3424084d307da0a2c05880bb0fae321c5e4823525a102ee6488c89179657646fb40b1808a002c44f803920da003c5f28be717c6))) (q (q (ReplayFast.packedGroup 6 0x5a2c5da8a8b172e44045f3407781fa003c01680450072332c3938007006250cc6b188cb017646ac08a965d069e3d840518077089262e489e831911ee208c2dd861715962f845578ab11d2a39c443490e720261f8c67f40bb817650ca07ec00700721f347ee8087127602ee465965d001e00b402280391996001c018834f1ec2028c3aa9809227a23dca158b96812f00bc07e8ba0805f185c05d4027976a2f645cb8be721fe075a003c02f0efa09e4005800f005a00c401c8045199604a4a198003113e26340438bd7085e001c004806312da0e043b484c70236025c2ec80271b1a3b2403089fb01ef196c3478632812f021c378965302c208a402b8ca92ab60182003c279001600e4007802d0252227c5eb898d28660114017877d0062001c8d5839f292e5c62003c77d1166176413c800f0de21da4085817f098e022c07b93eb1a2a3bd49fc8097000e1fc44644129805e1df409481a102b6498a094c02f30e200e46658045001e09e40058129006100be0078279001600c401c8045199600bcb91810d0253002450d81291d52227c8044129838a00c2086c039321100be0868039008a09e400580312866227c4c68be302521a2c347839f1d663454030802f21264bcc88d84cd0cea149c8b8412997ae00e466580450062003c0169579292e2ab44eb88b91da62c8a086c27910f50406532808481fb189461b40bb8c362e7a038c81d296e2ab455881251ce201c45d040b99ac60ccc2c485bb10ce52243ea9798810b1ecc0b887b0810703f453b4031807200c40418c7301762f0c613800f005a2f7c0228ccb015a0f9c89e8c6f2eae00542318fbe806300e40418c73184e02ec5e1800f005a22945ef80b9006202ec0428103076a0d3401c8bdf1786309c0418c7306320e64573800f005a1c9c0228ccb085e44344f989f113ea26d44f0889f1d2a2284a56800b18da0b943bb93b31876364c789806100864a6c638906d0286386c10581c708560902018c101008a00e40868c4d001e00b4613842f1996021405d8bc307322b9c3828d9718de1f84639904928de0c643ac8aad155e2acc7128e9512b25d34433847108ee47cc162856707f606f439295e5006104360808d97007202ec5e18045184e003c0168c6f021a31cc0568bde821b00e413c973b005d040601c975681fb000cb0240d18072193205dc0bb01a2020e13c808281a303f41d4803901a2532c49d8f0c81a30344007802d008a00e4613842f199651bc5568e25209203f4080806108c60eb49b48276820303440228039199603f46398c6f189a02149c09369187503f60688039189a0214081800f30325e544eb8aad008a332ca3740d18072034407cd51d0015034601c8c4d008a003c0168c27085e332c042810304f231cc068948f155a275ca26979481a309e44658039189a0114007802d184e10bc6658785010a040c37c88bd01a20cfc28a84532f2a49d44eb8aad159a3a2c8848061102e0864345874309e2091ca918ec7036e194c0c281e881a322f4c0786f904f200e4626804519961e140428103184e003c016804b115a03e400497951fca275c0308aad2bae3a2c068889481f31e141d497bc81a31be413c88cb001e205c10c82bf1f31021601c8ba5010a61c401c80d101062e9404296bf04f2309c007802d008a332c217904928de2ab4712972b04ed034604280bb81e6020a042c0391786020c13c98f5184e003c01688a517be021405ccc6f01631654056d10d103a402cc4d4085801e00b401c8c2717be0fd45d28bc3010609e4c7a808500125d5c3bb8d4f1f9623fc8bb900b23ad02161d58d972ead020e00580392a39019e017804d1912019c0418be3007259845e38c6f1856003c01683f5071a4084a9f88791751020e0338039005e3224b308c6f2cf227d474a945320da2f8cac5889f03763c4c0054067914a16545e38c2b00120e04007802d005e322401c966100b244345f14059801e3aa2017c2790016556413c803900b200bc1f3405984f2399c005402f961a09e400580450f1222cc47f88b906ee003c0168039085e01648d58009005e227c4c6964712d1016613c800b163209e4005956b230203340229719001e00b46f782b913e5010616b8594807300f401c80411ccd00e601c800f005a00f4022805900ce02e4c3287912e56002483d8a1b01063aa444f8bd71f6a0c24042804b015a1bc436682f904962484141930908c102b602c8067007a003c01680450172619483d800907825cac50d8083113e02145ec8be7211e2f8cab5833d04ca1d5c8c084d3019a0ba2042cb8106ba423c92b83cb17c9020e9ac803c80cf02e402c8045007a003cc32972b001241ec50d806700c22b3455689d7113e33a45cb4067b0ca0024b958791001e00f44658045208a19a40cf913508c2133c025814b20da44dc83f8889045203f417c4059807a232c022800f005a019c05c813300b2227cab78b19151643945f286f30106176c82286691186052c663889503f202ba041c319008a17f4007802d007a0fec2178061159a2acc4ac847106ee365c7b14059807a232cab78b19007a04cc033889f15162f6c16d9245008a00f4007802d21ca01645f24067817200f40228087113e064cb0c40598072305c16d86f3001e00b4022803d113e52ac5da8bd917ae59d45f38a8b00860c64217847113e6) (ReplayFast.packedGroup 6 0x1ddc13440258042009c0038039001e00b444f800b008201840128fc68083001c01c800f075a118a012c00f005a0fd401380092e02000c022802120f600e46658031114a1a3c6c78ca91eaa44f4bc68aad15562acc13380a7177e05144dd89e113f625641e3863312be0bb40f886cb0047321411f4021800e00e401080231856018c013800900422f5c5dd837b004630ac00785d9006200e40228ccb20f6227c6c6800b0006602422489fb1a9e01dc096853b01ee0182011c071004230840038c2f17ae009c00480310072003c01687270eae227c0228ccb001641c482380f3155e2eec11a83fe804301c4013800700720094393802101e624ec0114021801e00b40138009004a01c439380450072332c21485d9000e00c4b80961900b236341fa8f931b12278408a8021208e5444be98aad1dce275c26e84d90331009603880250082019cb9580648083010401285d900e2009c01c8d4f0eee1bc4ad4927309fa227c00580f3025a295429d804d0be23b7c34388dd2fce461a03bc00700724ecc49d4041804a01c400380392d022f9c5ec8be31a9e1ddc0208bb51276001c018800f005a170c8369677008901060038039019500960038039004a2f8c02080638f0a032a020cbe100e22f640038be700725a040138009001e00b421485d900625c040318bb506322274005804123ae370c8f983f32a9a018404a86f9117a2254b8680770192332400e8313015d0256007802d000e2f9c565803120da2f94b7d8101245901060138009001e00b4452804080ef176403880270072003c2fa8a0b1cf217dc2688019273613f46ba98a71d1a03b4320920f011e1af2012c077004a37a203bc00728b2009c0048379001e00b42148031114a2494801804193e627bc4eb8469008101c60138007008a01c403b87830f1e4cd4415875480ef00e4013804500e2176400388b3117224ec1da82e5022a03a44154071800e00e43cd80ca804f027c03b8071000e00e40138065235606ec1d580b101a21e7a032cbe3000e00e444f800b01e60124033917b2b15009e01c8007004e002c49d8d4f2669009e03880070dd6019402481cf0072332c02285d9069a00c4007802d0146031c83680b90eee1bc46cb95a92eb2134c04a802717ad0256018804500c21a3c01c8ccb000e046c5ce8c2115063fdc3128094823700e46658045000e00c4007802d1f2604368058a188173018434784bd017229d42348a19300d031e2ec86f9117a33949f584fd256a0da430840a3800e00e400784632d4e57041d6912c813f01c40038031001e00b461798f517ce0114ab795691142018463f93b32fae570203bc07707520344038407780e201dc28585d90e4e001c0188039001e00b4b3c804d008a332c725956b09724604066809f103a16ec0518bd7173a227cc048bbb0c4a416400582851e26283445f8c2d08d2249c03040a3885e009c745900b2429027e0038031001e00b461798f517ce2f2c5c5920902b101de03b80a3013d02c603880392356392c2908e3e8147001c038803930ca06ec024917b137101de0388007001e00b4079807705ca2f646108c43177a02b4022407780e203cc46585d900e2001c0188039001e00b40228ccb0eaa60247b080a3103a02b447a8be11566031cb584071800e00c401c807726d20194058807117ae2f6c5f3886317b2185c3ab85bb008a423c09296c280e300e466580070062003c01688a500e230bcc7a963118aa1654069c42f201901c6007802d016201dc0329369000e00c401c807123b6599cb95874b008a24ec14480611f8255fc5568aaf1376389474a8d3901a64cb4c5c40d3903a308c61b8c4f2d1220c42dc8145028633fa038c0b100ee01949b48007006200e40078045021a034c0308463117e19cc2ed83ad0236398c038411b801e00b40188b9f184230dcab9966c81a7003c0168045000e00c43478071173e55a461040b180ee0194003803919122f8cb3080b080cb4da4c38804b00c902c603b9369114a024c025806501621652032c3a9000e1e1403240b1801e00b40188c2b18a22ea4ab0966c8127001c0188039001e00b48ed98712e5630ac57783fd18a230fc63d85bb0c2e011449d842f2afe40641448aaf1562018474a8e71139a1974330901309b633fa03bc07701623f8c06988ff000e04548d580310072003c0168045127610bca378ab312b2046c0498f6320062f1c5de8bbf07f220742d9411b801e00b40038039085e51bc5578e95155627ec5568e2500061d2c018965d1ec2562c1a78319227a20744308acb17c216e4b06912f0fa61f9407e970300c103f65c4863a81a7001c08a8031007230ac6118b31008a20742d980d3301102c603b80b101fa001c6178c2b00620d3c02480450176207401f85b3184103f60248077000e00e4007802d01fa5a0402280bb085e00fc7b140fd806202c41a78077000e00c401c800f005a0114665957f20163e4a058c077000e003c01688a518a22f6c6118bbf0162315203bc007006200e40078045199603f403b87770de246ac69a96531e5e12e426393eb02362f6c5d08c3718462efc62a92b31f25046e01880970eee003c02280391996001c08d8bd7173a30845dd8a83185e227c2dd9059001628347e588bf08d2541c5768060823700c41a780070072003c0169109155a2acc50889591f26)) (q (ReplayFast.packedGroup 6 0x3d84ab38a1124c216ec01390668063001c00b80450042142c0128eb5182e5d5c48793f6805f009499a40278c4a1764010804320f1009600b80210a16001c007802d0eee1bc40988dbd004a23fc4958935001601140138d970bb2032cad48377074a55bc939800909a6227c1f39675176a2a2c2dd8625008604d428b4027802e001c3bb86f1026236f401288ff1256002c02280272f760022013c39f002e0084007802d1f0e2ab44eb89bb113e2f6c5ef8b970c2e26947d640259a9e005e0038017126a02dc01f4017802e0114007802f118600e40188027004a0ab401f813f0c7e240201fc017000e059ca194039802e0084285800700be45a458b4031802e001c0b3800b008a0084018803917b62f8cc278be68073001c0b38150806300c400b402f802e00bc003805f2dee252a017c017005e00c6003816701f100be003801702ce002c010850b0d86519c00b80210a16001c01296f701565f5c1d8956a804b005c022800702ce002c48286c3001e36f445c80cb074a3d7200bc8a50b2a009400b8021001e00b40178009087600c4005889f120a2f6c4e88be28063003c016802f001210ec0128061002e1a3c36180210a16001c465827926be13a4b7a8d2b012e16ec4878b5911de2454556984d0eae2d1c4dd8c53031e61e43ea8098805f018400b868f004a00840038d611abe527c00588ff0cbe55640c486c525ed009600380251ac2002caac8061002e001c0128d610016197c6af88ff293e01143478021005e5c644d6956e805f01140038d5f11fe3584005949f00c2045440e8074804b005c3618045000e003c01284e91b7a3f44c12800b0e9624d444f92f1032d00960078017008a0024030868f0042142c003802d2ad608ac8c084a10afa0334b2484d1324a00940058905021e373a012c00f005a10ec003827926be35ec83683772cfa23f200bc8a5004a005c2ca8027800e00bc0138d6107cd00be00384e907cd009e007802d001210ec5ef80210a16001c5d2956b04560df48c085f1019a02441ab992513b2227c678800b26be569a00bc03d1196011400389370042142c007802d116e3f444598dbb002e0ebcab5867b03de131ca75960b12064bda012c0610042001c0128027008a144c5ed91690d3a252c3a58360804f018401380250042001c4528c6f189a31c47e884df174a187c0178a4f0b2900be63780210a16001c22e8d850eae01445e14027800e24ac49b80f8804b0184010850b000e003c0168025008a144c5ed8be322d21a746dd8b9700124bc430f843b313e2d1a012c00717be4d7c0a8402180420094013802f000e1244a19402f800e0114007802d26be0b9406d4027800e009c0228007133600bc00384912d6d00be0078007005a4d7c2748d61062e083a012c045000e009449589b8804b003c0168bd9000e357c45988b700120ddc1d7843b177a227c00582791fea310c24f900131710086010802518765f6401e4025800e0094013c0871fba24aca194025800e17f401283af0762012401f8007133600941d2800f00120ec41d78377005a0114013803d1b9e240ca1a4027801e00b4022843b000e31cc6378bc32996127c9af8c70804b001c58088b71af624dca654021804200940038d61074a2c04a194025800e00841d2834f0d8617f4007802d15b6009413c816726be24ac2748ff51ab609fc6218061005e2e7c3a58027187e3a9c02284e709ca243cbae80791556454c287402797b2001c49592a3114230f2012d7d900150086003802109d2002c44f8bd9000e13a400596e5266900860048007001e00b4452802100920094013816701aa35ec1bb803108761652018c06100125a44b419846804f001c4cd8049001217f4013803f00161b0c007802d008a0ac4b9a80d9166a072a013c087286500960048021001e00b41a788a5177a00bc5cf989f0b290086007802d069e1b0c0038f0f075e3c2c0178b9f01b20084030816702aa0ac421d8a2b11ed00860038f0f075e3c2c621800f005a28e44dd8aad008a243c55d40078072332c02080211846001c5ce80270012036401c8b3117ae003c01688a51cee1652003c0210082308c0038c2f17ae00940188039001e0114665889f00165afc61086170512024cc268060808322942ca804d1142010401380090062001ca70804d06f2003c01683f50852009412f80210072313c63f940315d63f8455d81cb1c562e9c5568aab1566037c06e89bb13c225641e382ed03e25afc61e8617047e016640e8124808301640108039073e3efc020800a80b3009c0078059004a008401c972b2d09016601380090062001ca70804d06f2003c01683f50852009412f88a5069e034c55d81cb31ea2ab45558ab304ce037c06e8e2b13c2227c4ac82ed078e002c0f8972b0046146c01740239376008a026c02700420094018804d17c20114b958168809b22942ca802700422f6c0038be7004a00c40b496bf17b22a4cc388be2804b008400780270012001c0188039005a0114665907b004a02ecb2e8f61301204541a78abb07020c6410b913d155e2acc1168acb17c23a544ac876523ae47cc1fb8b7525920c9a012c00f005a0114013802120f600e46658009000e00c40128bd718462eec55d837b155a418c4eb877700fe08a40824025808a00840138009000e00e4b80802517ce218cb0c8e2b010e) (q (ReplayFast.packedGroup 6 0xb2142c3f3080a486c02042838802100c02d427f810e09da13ec7d30ab2159c2b685610fbe0104460934711d6080434786d313ce18ca13dc2c705924afc1a8834a84074afc02d41f1840607c213cd347243502d60b1934b003207d410d8077016909de3788fed1182018c3ba8d351d7109d6b468d47260d00ce378877905ce430c27b80328397072c2b1426f85164d1c1f4426d8fb61f644a0405b80b629bc3f5426b8126448c04841f7838e432c2fc84c702be1bdc75c41f183ee01ba0f3c1f103ce004a134c1c511ce23940fb8d8084cf22344724265841a5404030425da0a63b147db820a84b727840654259914200e207ac201038e071402f825b01ea00b412c8f1684b70cec038805f007a5a340168eb90dfa1bec0af96d50d76082a07aceb90b0a1bf407a86fb03ce057c32a42598d1604141058571219617ea12bc42f251a2aac6c742518e0a043a125d81b17961dcc621424980be01143ea8026816b11d405a8370848f017c3eb8044848710b40a283c8848320a418f423d8f1a0cacbf3887f047a08fe10f858c847b0bfc15a4237846e635424c4237890a1104401926484631c743918793159104c65ef8039029a188c098422d995a01241c08074814b223444580ef196e0294819422b838a071c0cf422786360c82080c5d91bc501fe03f81008377243c0dd41b78eb206da112c5a30b4105d60ba810e83135f2c0c441698d6205a2111c8bd20a9086631586c0842f18ac35e42118c56153a107c62b0aad018632b8060841b193c030420b8ca601820afc15f00c10816a938060840719e4030415782ae01820aec15d00c10806339806083ff150c03041f78cee01820f8c6b700c107be355806083d3152c03041e78d6a01820f2c53f00c1075e2a6806083a3151c03041cf9d8e01820e5c5e100c1071e2ed8060838b22fc03041c191860182080c8bf020106ee40c864882a305443d741178be2045a06bc01901ad06de4888352836b244c806417582ea02da0d9c38105dd06be488913c8353031c8bb41a780d65b220d1c06b31d90686c7f85d6833f24b4761419d87ca0f620cbc78d23f100ee0a9803a83274414135400180022c0a0c5c9131e750626c0f8f9681871e1c06141859e52526a0bfc5fd228905e62ec840882e31bec9d341698bb25dfa0b3c6f70f7103963bd80e482cb231486e41618bb2446a0adc685231105661a0834882ab177c0b14151b01a01c20a7c3970b350536b0880388297568c01f413fa9ce009a09ed4a10b2904de6588038825b62a403a401791363f1400b813517b1005e0968bdb026e218c1388bdf290e02dc5f68bd7073a2e5c4918fc502360ddc09e8817303e581c84791d313a21e3421390fb21020dcc2638016827b38dc4798be3155a32d44dd8974825b2f5c1ce8b9717be3f1408d837701de2d942f281e717b204f4b03875b025a08a40a68817027e053c678873109a6052a0a6cbed02363f145eb839d172e2f641bb80ef16ca179409e9607025a05340a78cf126520cec12482290eb637b40a58be5160e3e620a7d32906762f5c4918aaf206a1a2cabc414d9f8a046c1248bd7073a2e5c0a59035036a169c235414b9c7e046a096c37702363f145eb839d172e03bc491812d06e604fc71f842702360cec446889117b20ddc7e28bd7073a2e5c0778b650bca04f4b03875b09a62c1caa894c517ca3eec7cc413f82362f5c1ce8b970a1a40d209ec24d26e60dcc448815309fa4e9c2868614826f17f443182711f8a046c114824d2c0e04dc5ec875b143d04de7e28135a90e04ce28d80b682630ce45ec4057867213349c38b6300ad04b607783a706e103d644886fd04aa1bec07a83748257227c01c4007800e427a094c0070a51049600386428237001ca954115800e3f0a087c007298d041e003940e820b001c58f4101800e4142027c007009d03e6003920081ef001c29540f3800e0592078c0070ecd03a6003917e81cf001cbee40db800e588206ac00724cd034600389a68197001ca5d40c7800e4e3205dc0071c0902e600393d2816f001c9f640b1800e4f6a055c0071955028e0039404813f001c9a84099800e212204bc0072271025600390968127001c5a54091800e2cea041c0071aa101fe0038d4c80ef001c1de4075800e2f32038c00718e9019e0038afa80cb001c6184063800e24f202fc0071925017600383b880a3001c1db404d800e0eea024c007180501160038c988083001c64f403f800e311201ec00718ad00e60038be88063001c5d7402f800e1e8a016c0071915009e0038c80804b001c57d8c1b1926051c0a185348043001c8fe8c30802f086c073400b913658dc5eb4009a8721652003c007004a2294a19933504f200f43aa9757121e1652003c025002e001c02e8025161a00949fb800906ee001c6bd800a801f29943d84009804a3d84010850b000e003c004800b26be041c45080250042142c836964f17ca020c095400b804a50ca004c025000e00240788c7c80130094010850b1ac61e9c8369335004a2bac0138c4f0042001c005803d02ce13a46b08c6d00c22e9c00485bb04da010c51689bb03a23a545098a4b046255045c38d30804f009400b80210a16001c007802d0bb23ad460b802f00164d7c079892b09d235846bd906d1ac600241bb8045087600c46c688f514ce2ab400197570eaa) (ReplayFast.packedGroup 6 0x1ce038868f004e00dc0228087007e16ec06386f100ce23ac47283f30832360401c84cf0e3a1c8c3a5877b041201d41108593003207e406085d91db600f405580730092045403c8e852442037c0f98aad087641fc14b82611422280c79e40c18bf24f4405e88f3022a3fa205cc037008a1bc42cd81c7038a23ac1f98d810072133c2fc871d0e4602f4132877b041207fc9e88049022a3fa4825408380be209c021859b1196008c128802700e2019c3e9808301721a3c02d809514522aac47f80c711fa52d44728339084e0124446803f21564c1c01e40b980e2071c13481c511fe23ac6c084cf1b92448401f80af807a041c13a408380be209c39380430b36232c0118251004e01c403387d30062020c04a81c704d2071449788eb108a10646c0841b08fe12242458039099e17e4865929122e24ba4057820b05661a2c78b8aad13ae02e40248fe7112902e621d837d20fe33a4114803d060e079a04ac05b1556249a041c8ff018e23b44728d811112133c2c7817480b71a3c001882713f6299c218863b21b61ed42b6814505220af414983c500b62d545ba80fd11fa2d7455884e312e1010e2cd802304a2009c02f807100ce1f4c32d8edf040200e420c868f010600c404a802d000e02e447f80c71b5a08f41968889111a01d4b858e93009a00fc04980ff001b1d7c0218983141e296c555930f0e5637b447e84d9045233d4213800c817301c4100868f0cb6049c78b409580e20804347865b006e021c02280c7007e40fc07f8a48810701c4100868f0cb6020c016803701290276378877b2de5020e03882010d1e196c041897f012b011406381271c19020e76f84190402235404a80831555025641380710d1e249c47e94b5018e109c024832d20e5020e03882010d1e196c07f402384a2009c02f807100ca1d3c05d8041017200c4011802d000e0a545568aab13ae26ec71289e113f602544458083038a23042cd809d0cb610c204ec09d212600fa04ec067265a00f429d874b00721cac6f6824109a613640cc8e3f0091025603880650e9e0a545598959156239c45558a6713f6278455689bb13ae00c402080270fa603041a68095013a166c7f68063067200fc07a921b268e133c8908275007903d601f820102b24cb40b1803d1d7203bc947409d8082027432d843104010276032842f00821d3c013807100ce1f4c47588e507e6018c1e483c710a20ce414882bd007e027430b80ab198e0f04764815319ee031204ec0f50ace16c402d816f013903d6c6390190ada016a06ac617078214ea060c0410e9e0194013807100ce1f4c02480d10182166c769803902365a2491996f91f620fd411d82c520c2029c11c8471078e1eb406a88e500c6214419c805b063a00fc2b389c519de25ac34b897081ab196c100868f08610306068804900821d3c032802700e2019c3e98fed0072046c0318fb1058a339c428805b00ea156482e93470516486c11f8ede804702e401880bb00820944013805f0fa61bc40118fed1182018c4008775268e1c7490d85eb2f99008e01c806500e2019c2cd83f50046196c100868f04ad008e032859b00720fd421780870de21d3c03880670fa6030447288eb00c63b6487787752bbe1c746838ec9098e060c01e8107015606344c7804902362ab45558ab31eaa037c06e89d713c225640669233078e0354176829304be008a060c0650b3600e41fa842f010e00fc3a7807100ce020c0e280c101ea00f40558acd139a2aac55884d713c227ec73883c7205e1eb415e8105852603f207acec91c7e40d40778cc7018a13fc77a8213042d03060e28083111a222c032859b00720fd421780870de21d3c038804902363bdc6548aad15562ac45598229137627847388959078e032c162828b052602fc7648cc70be614ec0628719040d02fe01f807100ce00f40559125205e2e2205cc0390172019403881c9020602ec020874f00be094401380670fa60e3c05f81050b36230408692bf03163da421380d101ea0cec13f8aab1566001c533819b00b603040bb813b000657d41f8419b91821564137905c831702ec02081050b36017c1288027017202fc032807103921d3c033827d05050436082859b00be094401380bb008202e405f804500ca01c40e481030e9e019c3e989ef13ee11a473880f51a8204340168283010e024c95e40f58e9e01c402f842701a209fc0168927040203d413c410d91820e3c0e481b513f200f401685d90de21dd485d410580be094401380bb008202e405f804500ca0e3c03881c90e9e1f4c5c5842f07ea034c4f889ef13f200f44f08469005a17641e386f110021dd43d5871d1a5223ec2638551020902fe032838f00e207243a7885100c63fb42cd8b8b085e0fd44fb89f91ce200b42db8087007d02e605d804100ca01c43e9865b007202e402280630112028c472859b010604345c540b980ca094402f80bb00720e3c2b68071039201043a7802700ce1f4c42882830172016c15e92bf04f627c44f780bf13f6299c234800303161ed4417882d170a28f4333868f1b1e066c47b40b980ca00e41c7865b00e20724081874f00be05ac0b78661038e0714475825b268e133c40085f9005a432c948917125d202bc4fc842701a20fc4b6a82fb277602e212dc0390b362e2c217825b13e10a566a08f17086a0252144c03f010e))))) (q (q (q (ReplayFast.packedGroup 6 0x2049c38d490106011c131888911221bd4a45952f1aee239447580b301fe00e4018838f06fa0194024847f250d03fe1bb838b002e11fc1b740b3816e2224316826301021bd4a458d7711ca23fc9c380870106011c6a480910166226c07dc13717c62f945f68bdb17be26f445740b3911202dc316826301021bd4a458d7711ca23fc9c380831a921e4c266805f008a00e408384a3139611a47068594808f1e4c04380470211020e31c80b680db226c218868f17bd009679485030ba2004c925861280471f4c02f8023004a020c1248247008a01043ed87d90cfa16540368aa311d603e405980fb01fe17646ae91491ca65ee4663818529b6023c28140ff805a2a8c032808900be19f4022803d01fe352401f875712a2137c6789733155e10bcad290150b361a2c19d9347082e083410581e503fe05740ce815f02ce004a07fd387038e557401f40fb8fa6008c01280830492091c020805f008a1f6c3ec806d016600b433e88eb07e62a8c07c80650b2a022403a8759063203ec01e80ff1126058c0e380190072405491080ad155a16bc2cd8e25268e02d45bb84cf13a600fc2fd8225041d03fe0228075063200b43ac859500ce352401f802f12a2137c9d68a6319e25ccc0188959155e10dc21c816b08f21a944b581c304d903ee551867d0bb24524bdc8cc701fd02ce55180f900ca19f447585950112011405981690bb2066404540b3810e1bc43938595007a02cc03a80990ef65d1405040b3810e00fc475825f0ee20c640458163038e34d400c80390d3a48840d785af0b364d2c9a387172ee2083a045c6f127a25ee4827856880db165433e80451112222c46081c50b3603ec059803d0d3a01b4047816f033601d2036c0b31a92165433e8045014201d401c81af00ca076403684cf01161c8a0cdc5f3099e076403281af007102ce2ca80890cfa01140b485f3099e07640328039033202cc03a4199b03e5da437640fb9116352401f88c10b3607142ca808900be19f40228067005a1d5c2f98751198e133c0ec806501f210bca62819b09a61364a6d81eb17125a2401c40a18de232d43bd94950e39022e378893108960284133859304424d4c1b6837510960e8c04580fa82df1bc43bd80c082d70e4c01c40d7838a0832050c01901420762041c0d70fa6008c01280f702d605bc087808302eb24b4476859511ca001c0e281990b2a01944968a510b3610bc0168237033605d48198cc703c1066e01f803d0d3a23f455689bb1c4a4a9c4a880e90e964eb20ccc59500ca24b4528859b085e23940e2802d0d1623f455689bb1c4a08dc01f818b007a2544953874b0a7603a20c5c6b101c505de2e6888310fa0b543cc833081c724b447691491b4a061c0ba80e30bce173428e888682eb45240c38611196e45c20b7c7d3004605ac041816d9116475206bc0d7016d00ee3ba86f1046e20040218d3520ae054c16c95df112a01bc4a497cf1ff21c8401d824d0662004c80285c51101035e01187d323ba009407b816b125a23b40b692471112222c085810f0eea43bc11b80d71c71042e2f98e530026401409c810b219e3b648b0416d811e171441e888310fa0b543c0833082731bc409c416b804619f404141398eea042a06bc0d7292a0b6465a822082530df4018410d895e43f2053c1ef0276082a012c05f0fa6008c024810f021a0094041802780ca24b48ee867d232e491c2ca8889111636943a884cf1482061c0cb90ef1a2600e403a802d0e964ac2012c10f0fa604341238041004619f402f8595008a034407c9219155a273c024806513ae049c2678ab312b22aac4f08e25155e02243ec87db0e0a009c01f80670072046c96b96f9004a1d4405e812911d6486c0e280f30b360fd4a56910d078e0bb41a58243014e0a4c2bf8214825300e403383f3268e11cc23880cb06960c640b681ec804b017c3e980230b2a19f43ed86c31116071c0b185d911d607ac01e83f3268e036434e847308e20bb4065885b039a009426d8596824f17ec2f980bd111e222c39188eb0072046c9e4410d821e008c3e980f7048e0104082c67d15460764445938481ef043c01187d3127203dc082806b00da172c33d92710dca160c66381c70b46083a082c10f00463c9c05b40f78046043c2678f270105009e02480f704b2009a07bc02300be1f4c0438237099a00b412380450082206433e8d491b4a223c4988065099a01140168a850e4603dc03a8209312103fe0a98129238d03f652085f881eb3a4c3c6832f324e1c72011c0230b29037e41f888104e6164a050c4c50141030612690a4817701d402480d1046a0124032874f045a41fa011c023010702ec020407f8dee3b42021c6f516e5008e0118251004e1f4c02184131fda486c497865b04020224038868f1fda23fc09c40438046017c128802700e21f4c2cd8043010600b401b8045018e02243ec80b90d1e01cc06f8ffb0fb21f6c03f87ad0181037e12880270fa6017c0118043010600b401b8089008a1f6406f84cf0972031c2cd80b900e603cc44680710d1e021c01f80670a7203d403a929f013a3e3c0378aad155605ac25389fb00fe09b426a863b052205144b540f580e2021c01f80670a721a3c2dd88f303e62ab455584a713f6135431d90db028a25ac13640df804e00dc06380b90b3601cc44585f28183019c4fd810500fd) (ReplayFast.packedGroup 6 0xf24606408da8fe36440e381c50402023406a8d8111ee1a2c10685710be50356a3f88f71b2208040e288eb038e51fc3458693041a082c06a857501da04340788d7702f617e4adb84ab15ea3b14a8d871503124f4429240f1838a08040e3820d225a17ca076c201038e00744b2817b01cf44b42fc40d58402071447581c70416083406a87fd0d3d0356299947f2b6e021c7379403285a5d9c629408d8402071ca3f8063128a02160e288e511d20b74106820b19fa58d2039c201038a071c213947f00e623dc345820b035a5262039c201038a071c26485f52196082c2d1806080b707a41064057838207443e7404182ae02347cf815e801f045408d807300b6003c02b837701aa0104497806b010a077c0738420810b016c08d811500e603540208bef065e0ddc0768ab7010903b602d811b022a003c03980d5008224bc197878126ee5a1c2bb8e39021d02360e081d70dfe1f1a042c07300b6003c02b81150236010404281df011a039e0b78a3e810b01cc08d805b008224bc2cd8115065e003c02b8377010a127424a81d301cd021602d807100e6046c020892f024a00b409e800701ee05ac033800f07e609a434794b515562784533847b1df6051404240e7925e11f4685845b11da304c94140d580b604aa061c1d301d902e61ae808080e7043c08a813300b6003c02b8115023602dc039807103be24c40468681026a3602039c0c3027a02dc02d803f008a003c02b816b02361b0c48785bb0232028c03981c5038e23ac6c080b900be047437c81d10f8e018435f820c8173166c3d3881b0172008c0738eea80e704f402d86c3016e003c08c80a30b36011401f85bb121e030c0b5805702361a3c7c38ab11ce204a4092802301124c2c3a580f301e21d8c06a902f00e504a6022890f0d1e3e1c5588e711556278455689bb087600fc2dd86c300ce040c22e88bd023a23ac01e80ab07e6439c34a921d0daa40bc1e38011051a336208cc0b700b6011401f85bb027a243c36180c3001e015c0b581150236196c76f8201013a1a3c09f80e70252017c08e803d0156410c5258a47137611a408c4129921e354a061c13d016e016c022811b018624c403881290b362304209805b007e00b43ab800f023605044758125004606ec100412980b600fc2dd802d103a1d5c0b5811b031e050401140c380b600b409e80b7007e05ac0078057023604a41f98d810826166c06181df0d0204d69f28da481871564022881d0eae019c03880c70b76411c5568aab155e38944f08e951df655040618268825304f402d8045005a207401f8757016e003c02b816b022a046c04680710b7604a42cd818f0446008a094c00f213a02da07ac6f11cfd030e3ab81450286051c5aa89631a023c744a384d90e55023649895e911da0ca476e405b821e016c08a816b06fe2fb4046878d0ef6423a046c05b02d60dfc08d808d211a0e1c05b408d801e045402d881702360cbc43f892f016d016e45580b7022a003c02b811b00b60c04497897f111203d4087406b8186026a02dc16b06fe003c02b81150236608c046814b00d604740928bed1212000c44c810f020a2f7c2dd812917c6016c32d82010d1e494c493405b821e04145ef88cb15962fb489080a3099e2f546c0904b261623ac555805b038904a62ec809d0ef63b7c29d406b811a052c0b5837f17da608c4848acb001e015c081811b08ba2f6c30e810f020a2f7c43185bb0b6623cc5f18aad155e2ac400a89bb1d2a39c409286952a821b5487390e119b1003e007810e80af05ac1c581290071003e09a800f02d606c41bf819d2119003e0d8838b022a04d4007814b00ae0202007c19d0a1605ac0d8837f026a04945f6838b00d61f4c08d982312121db40b38bdf001e37ca0b3c1df266e202c40485d102cd06c60ce80b702d600e41be803100d6045408d83771aee202420d81dd03da24c434195e9064a004c24b81b1201e17420f6c7f5027a04940b5808903da01120eec13d0fea049408d816b01122024022811506ee07740f6c0c703c201c2076c0ed1e45079682588f303f6166a035c06b026b1fd405b406b80d6067409a804502d61b0c063813d024a02240f040118d8600f40558695002107863e98003016e0f2c3d8880b087629ac76f859b155e07ec7064135833a01ac36180c70fa605ac1bf9823011a052c3b685bb016e1fd4092908d10be003e001800e811b04d408a406b82d6045408d837700d60dfc5ef80b710120232035c06b1aee02da035c071023604541bb806b011a02da0dac69d09be2082046c08f011a2a8c8a581dc833b1ffc05b419b8382259410681d11b01061693880c9129101f634c869711e2219caa0914f00fa089a0b7c9391b02106c20980050d02172c68592832c36132a0b5c04911362f4a061cb610f320cbc1818287107a030a0b3c9311dba1bba096c15700c1000644d800082130e540964001810e0204033805f004600b40228031007a01d42ca88190eb202dc07d8091018e01c4083858b2d1a254c7928aad045e08cc13089851c4a58340008cf481f735244458aa28107031c07d4081810e020c05b8081150a1f4c9c38d4902ce031c44d964717c62f945f68bdb02122f7a0b3c087010602dc0408a850fa64e1c6a4805f005a011401e80711032031c2ca8109ad1a03fe55580b394ce1382040c0b70c5a)) (q (ReplayFast.packedGroup 6 0xfd43618acd0d3a2ab45558aaf15663d544eb89e112b203746df94ad078e11cc1768143039a0a4c14781b90a6a20b426d91430b2d045e053801f2872491c4968c090cfa043c3ff8cc7232e05b46d28ed90a76538c3ba889b017b2b4c5da8be317ca14bc5e940a7803e19f408b806501a2165401c814b117a049c2cd80bd007a0f04764912101920074664841d1db20b3c0b48cc70de61f24b1987cf102e08440539688817b045c01c8065003e03442ca800f0092052c093859b07ea011401f810f0de602f444981c702c62b3453e869d155608a40d789e100ea0f1c10d9354817b19f44b28ed90fea1bcc663870507ea22f400787510a76046405e80c50e960a843e488171df241fc5568aab1566273c71289e112b20d2c1e3910d12a20852093c67d30be049c01e85d91d92059406241278cfa043c4b287f5004a4d1c0e384cf159a352c0934117803e19f408b85fd0bb23b2489080c9025622f400e8cc902de3b6420e82cf02d2331c37987cf2c6608442e881ef0dce57ac1054169a25a49fc3e7412ba872007c33e812b035a41ec08b912109723b2406485d9001e043c6638185099e35dc06282b7043a07ac0b48aad1556275c4f08a670006226c010817d15962f948468be717a62f546df87d90f6a557c114828b019a512447583f31a5a0f2426984a7171105a62ec8d992b6e1a2c0b485d12e96183a095c67d003e045c2ec8025021d045ea1c867d003e04ac087818120f6003c0d381c7269e045c56641a78cfa259476c87f50de6331c45e800f0ea2046406282a111361f245ec8bdb102e187477c81839a7a07720c0c7f50de62594012934702c64d2c267821b0e3a0054017416f8cfa4d3c0b285108257007c33e810f2872003c0958025035a05bc5568d7d03ba226c8c8412b801e071c9a7816f022f2ab46be81dd02031874076c89b17b1009646085f30a76133c38a9348803f19f400f8025125a03562e6919b0dde06040c1916f0be9009600f867d004a019402480d10b2a035401e80e7a246043a06ac0311ca2275c5568acd038e02166a4810e804b007c08780b903d9007e33e801f125a491c06a80e9010a01940248595006200e401e81d301b261bc01240d5925a19f42ec9149034e067c06a87ff11da061caef919b2b3243bc2e28ee281ab176433e85f3125a04043b5408581d2226c087802117da2f4c5cb8bdb0ffe3a0c34e81c511c900960e38084803f19f400f80d10b2a00942ec81df0be6043c66384cf029622f44b286f30fea039c08c402580720124022803100ca19f4074803d1eae03644ea89d71b72278455681c52432017c08789650de61fd41f981290b360f1c9068e8a803f19f406a8025117a007c2ec91490be6043c4b286f30fea331c267818700de039e16787cf00bb58cc108401f804a035433e810f12ca50e41f987f50de6003c07481dd151a11a454789e1117a007c83d8ef9159a205c9ad8c0c803f0fcc00780e903ba2a5c4c4801f153225645468469268e156444d98e9037a2b340e18dc50256308a012c0d50cfa043c07385d9229217cc2678117004a061c9a388d722e241ec9478d070e9607cc44d8a8d17da11a407640258cfa035408780e70bb217cc8a490cb0096017401281c111d6067492a929326221b9c308868b1e521ac477181fb2af607ca0fdc74b04965bacbe541f3801e226c5ec8e17172d070683d80d501ce45243e9818901da50e20c4caab14ce05f6001889b17ca42343d840ed8bb256dc56881690d163c7a012c67d0bb217cc2678cc711823ea41a188730ac657ec01240e7801e03a40ee8a8d08d205bc00440d5801e19f40e281c703be03a40ee8a8d08d2333406a80e712ca1bcc3fa81290382366477c868b102e082c3e4817d059e1072073c00f03be03a40ee8a8d199a11a40e381c50cfa03b409481c11b321a2c105820d2196039a076c0d5001e077c07481dd151a333423481c7038a19f4474801d031207046cc868b041603b41064189838e04b40ab912d276e082a06ac00f03be03a40ee8a8f13c22a340e2867d021e07cc1f9812920f607e46bb88e503c604ec0c480d483bb226c457920b17cd062683d8469199a07040c4921903b907e60e3818702fa05ec2fc41f3821e071c0e2867d11d223ac405869f03c507b644d807a83c7071c105817b276d04a60e381c50cfa4d1c0948cfd235a44a403041df838e071433e914903de432c10541dd97ca2eac5ff8c9701b2567cb0141d380921654018859b137e00f2095c471025611ca0decba1159a2eca095c1bd0255070e64e8acd18a9070661a8bb30382301a0d6c1c7035a17d20e0cc1f1bce316a0ddd01511e61a3c626417b80c2414c105413d91d204f4475416f82f605bc61141b1811a00220d6c1c5038e099412e85f2834327ec0f1419d8aee06820c7c18f185a308c5768c2e831f063c6298c55253230320c7c69d159a4424a6e8aed183106265d68c1882f71a74568416f98a62fd462a8435243105ae6c88acd18990406254810082cf0bc42fc415f879a166a0a5c05f004604fe04483ca827b00140314135800e0f2a099c52d02c601dc12984748257070c1884129838e04a48658061041615c49db4129838e17d2092c89b0045046e07a809d099e3b7ca27411980de3b7c2fa818711d50456bb494d8821b1d5c0dd40f1a06a2e3c4cc8e3e81ab) (ReplayFast.packedGroup 6 0x4d3c3798eb880832304005810f00121ffc098805117c62f7c5f680170402071c017921b2c8e2f941f9805917b23a4c19c8891006a010421389f880b32fb43ad88af152a2a3467884692fd61cac47a88f317b6134cc74868b272a3ae2004c0510016043c004806300b2362c7f680811136005c5ef8be7026e2f8cb0c8be517aa2ed42178dd7153a53145cb90f104e1014644d805080c3043c3ba87ff008643bc40080870016230413b9347068623ac76f8159013a0b4c16697110152064c77088731ce50146087808700b21ffc71c88010016005c5f68bd917be04c40288bd5085e016c6c88aad155635f44fd8e7d00da2ed432d8775010e05e43ff807f00861bc4400869b032d016e3ff90ef1002071410081c711d60b6408c4051821e021c00588c104ee4d1c4758edf0d0e17c404e807b00a2033a02cc00b021e00240318fed2b0210bc44d800b002e2f645ef8623030606c2023c8f711e6109c40b8148808308040208dc9268d010610088c1027a055c1f5402f8402230491880630fde486c0179346806b421c5eb402f83a20184020815d1071007e865801e8057055c00fc17b0be5004e865929131ad002e00f867d001624b401585d92292394c009802f021e4a4c3ff813903161ba2009d1490bb219f4291801322ba038c0648004805f17640cf88890cfa17cc8a49247196e2db406484a90a06001408591968057002c604801f0cfa00bc1158035021e1ffc8cb816d007600aa01ac22b125a19f46e385cd0dde076c0ea80050432465c04785ab02ed00be0058c09003e19f4009810f0ffe465c0b691dd00760714015c1752872006644d8be517b22f6c5f1869d26e9004e496867d01a9002e00f867d003217648a48e530be6002c65b8b6d01de12a40098153018a093ca7e82fd021e35240c2928f043a081a005c019229219f42ec85f3003e394c1a690cb2526043c6a48cc7099e06740a986e7129e1a2c79486b105c200ac017850329b607acbdc800b005a03cc0328595008a00e4018859b0046017c0568953071e0fd42c582e30069002ea1c94b7155a35f444d800b17b218a45cb402f8de209540cc807706e20db430581148057113c7d44019803e19f400c839b0056223c4458163021e13342fd9645005e6354232964100de4d2c2e381f513a653f4112942e805f006433e810f099a17ec05c80870056058c445801f073601dc86592e908ea061c0fe896511d60fbc3e9802f00ca16540228039005a01d4056859a805f071ca1c8189031d00ae0428019803e00640328595008a00e401e8059111e224c0e381630d3a00ac2cd83f5085e44240d78aab00ea278412283c70516081c10d810e8057058c0e38893111e00f401c8045007e019400f867d00b62ab45598e2512b2043c023802b00ea025c3b88319011600b4017881d09be06d45bb81b70e62033402f87d30452123c1ba408b82c6224c69a825301620a149a584710e32109c0c84047911600f401f801f0266011c016405b8d3a4054b5c808880b3006401c859500ca007c33e80a70b360fd4217810f00b2331c3a8853b0be6054c06280c90e1a027c38c9271040e0a2c15083c7035a267c0c740598b3610bc01e8039008a00fc074803100b21a749c089cd035e00b42698cb500e901662cd842f00720fd401e8045007e071402d8aad15562acc4f089590196443409d807500c2457c65a80590059016e0e2842f008a626c47b8089103a1a2c3fa8965005a016c050808a814f00f40228595007e19f4460810f025200b4012804781d261340934019803e043c06e888f1116224c0e38163269e011c00c9439016a2ab46be80a7074e091410d837106da081c0758e5505fa004a05ac0e70d3a063c40b94b70fea1f1c8af8e028033011c06e934f021e007c33e802b014e2a342348019287102c638a84648057058c449888f074e091410d836d269655f401584650e2a0a02053c24b020250f200cc1c70d3a058c00c88931116069456690150a5a34d439b8427102e02c477a836d26a64df42d38122808f03740e3810f003e029c0e38893111604cc05a87f5008d0376087801f0cfa04ac06e8cc70ea214ec2f98153018a032438c870d099e027c9388207053253f422b81d51dad037609580dd014f50e4074800b151a11a4087867d031e039c45e87f512ca1bcc40b87c70f92457c1678b2f1eb2226c053400b8016077206ec1c5003e043c0a186f30cfa04ac06e81d727a1050e074812b021e007c0a1943902ca2ab47128d7d28f6533c1c881dc82cb03a41b3816503ba2a5467895ce82cb0084745814e8287071433e86f127a2131cb2085f903f2432c0f188e88257043c33e8025003e043c46081290cfa049c02390b912c9011e02395d11559011e44d804682531bc475c41279fda230433e812912ca23ac0f1811782ae35da073d01511ea308c2178c0c81bb09942fa40a797da0d6c5ed4047a40e2f6a00fc67d003e029c023892d248e371c2e686ef03b6075400291971b4a05b48ee841d1d960b3c16c84bf0ea21e7444180c51cb65122023c0a70cfa039c053801f01ba01940248595008a00e40878087008e00b498e807481bb50e4053801f021e021c023889b2c31029e00f8103001e19f40538c09125a491c115907b022e019c0328049007e165401c805f0b36037401e8ec901920014013810e81bb))) (q (q (ReplayFast.packedGroup 6 0x10c00488c109da14b478897ed00b100ee005810f00121fd4379807f003e2b2401d80570402044a01dc8bd021e1fd4379807f0016007c56487c9102e00241c3874b2b7a010c06380630d1e23cc44d8aad029a3a7a00fc7f500122b142b484cf099a054c6c08141244605544b2400ba816014c7d5810f0086031c004805d001609c400081dd1a7a007a000c271010e0004041401f8016017402888c1008609c40298fab018e077454689b70076071c100801f0be900ee06381bb2106206c91e8bff26fe314a005c05d00a63eac0878043018e17640058367009a0804135817f0496077454a8a8d1d2a33c423480771c1a1a2c037925d113600ea026c05d00a63eac0878043018e01ec5568aab1afa27ec01091230cb601b2010c09303b9002e2ec805d00a601347d5810f0086031c00480870126092c0ee8a95151a3a542348065038a0804039800b1f1e1a2c105820d21962a442fd861509fe3b12005c00b038a031c004841308ce01bc1a180a300421a2c3e981711c1a205cae940658086031c0298fab021e021c04981dd151a11a403d805d80a6043c02180c7001222f43fa86f3070e1d2c02e827128e22a3423480650282133411887c9102e3e040dd81c70402066a02ec10f0de61fd445e800900ca050489184cd02c2056c6f882010d0e08c4948805c80cb00540874053810a010c0328271001e097c08780c70012117404081dd152a2a3474a8cf108d20144bae876d01160d9c6d9807702a2014c706408b9182043c0408043018e00243bd811b02f2202c6bb8809264a1a7c0158cc72b3605aa042c10f00ff1bcc3fa88bd00122a1408d814080fb0714004820d11d615c46c0406f8012104c0e2820b022e486a032c06500de0d9c031800f04be043c02180c70012117431c80932fda077454a8a8d1d2a11a404680771c1a01f42dd80ec80ef2f9409295d280df043c3bd86f100c601940078043018e176431c809303ba2a34234808d084e01bc10d821f022201dc03dc89b004d01de10f8edf0436176400481c50016046c6bb871b083617e4865948b07da4e6a037c6f10e3e35cc4058809264a131c0978e891f1e1a2c34780d680cb043c00a80090c720502031c04300c3226c5ef405b81de016c0618b5709e5016e5b285e5196d016600484450826031c1d08ecd2c4a124c1b38edf06123d0405140538b7601f2010d27705ea5ff4029401d840200242098059003a00840e740598012104c45e88eb003a04b40eb81e90f7e0d0c2648ddc80a3010c0638f8f00a252bcaa9843b011901460d48c10808700d4087404187460294855403580122a8c44589310cfa03ec2f981a3099e00d201dd04b17a500d66bb81d8805f0024551888b020a02c49d6402797ca623c5ef402182ae4ea200bc6f10ef6607c37683050181002e0e281ca8013002c00480f918121d3a005c00901f21d3c33e810f0ffe465c0b6800b00be009c024803b02e9002e0108009121a50e2004c10f001600bc00487f51b161bcc749806280130024087802f010e1654032802300be001c0af8009021e00bc043802d099a16540058071007201944608fed00c61ffcbb9878b0672499444788910062005c1c781c9007a041c048968d155a2ac44e78e711e42128a017c0090b2a002c038803900ca043c01a88bd0fea362c3798063005e166c1fa842f0082363c55589e1078e0a2c3e787c92c6621bc021871d099e0842020c00900720194017859b07ea002c08780351b16018c37987f5117a165410081c700b625940168ed902ce131c020805127d601d40168065085e036c05d89d5102e27849ad40518de61fd445e878d032e420403f82052cde082c85b82bb03cd01062ca859b085e00fc03889d1007900be005810f006a362c03186f30fea00242ca807100ca0184016802f0082176495b8049036601d43c690810e3a087c2678edf30e90106005800900e2165401a802f0d1e043c6c5806300c200b437987f5117a00fc01e80ab09be4cb44e689bb084e0344556833b0376011cb5c8f3f102e4d1c20b8fa504421e347a3402f838e00ba01ac0090b2a0194011805f006a166c2178135001200d42cd859500ca043c00586f100821bc4217805f004601440a5880121de1dd469485cf0796205c06f924080a310bc02f80230ffe04fa020c0090b2a019401a859b085e00e41fa805f001601c4087803d020e263c0698aad15562ac401889bb13c239c406583c702760a3c14980bf038a08040e3817b0bf20324b20403580121654005810f1fda018c03080070046017c0168071007e1ffc01a80ff124d00d6005810f001200b401a820124364d1c2679120806b017c05780708013008444d8008802f23040b0815b0c722b240904009821e00243ff80510016005c5f68bdf17c604c401a8bd50082363c5568aab1afa27ec457806d0eb61d7432d8bd9176a3a4c9328a0111125072020c0350016043c00487ff026201440e28201038e23ac02084cd01fa4992020c1c717c6005c5ec875b115e2a3423495790d16218c105820d1d924e4c0d58b070c2500d6005810f00121ffc0988bdf17da2b2c4288051002e1c1446588c100821a3c02c8bd91d260ce43798b97006a591c5f288f315562ac45598a671ce2256418585650006080c3d8405997da1a3c5f1875b115e2a3423489b7255e23cc9968bd32c8e) (ReplayFast.packedGroup 5 0x1e3451a9239004a00a400d8027002d00a6004892f0ffe3d7cb43902b0af2222469b40278016043c01b8008804b0024497878d00a9006e02d806a802f00241978799125e297c6c0809b109e23b4c5a8305300500161348807000a07c46b6400b8086006c000810f0026005c016800907421654044805f0046031c0388045003200fc3ab810d1be6080453a80f108d2002c3458f1680370004024810f0b2a004c044805f0046031c0388045003200fc00d802d0eae04346f9820114ea11a40f2401b8bb20004024810f0026031c2ca80710ef60004044805f004601140f083cb01ea10ec744859a802702140878013117a00242ec811d003e5ee44a7822102a601a494881610035004e0008049001e043c0428075018e165403880210d1e004c2cd843b1f0e005455695650059004e000859500e2043c010868f0012047401887f5117a031c02284130146011c32d8edf0d0e2ac41518e71002640fc0b0803e803301fc0404001a8720064100810f004200040d68201038e0092010c201001201fc4b28d81099e0744b964019a81600040818043018e0024010834d07460064030868f0006226c5658be5211a009c5568aab137627ec533806d0c7605f432d8661027609b407884ed12f209c45ed8bd500f242440a280e08033043c004800100420e8c00c81950086031c45e87f5023a0e1c00f82710e962b2438c87cf0f9258cc7cd8817089600ec5568aab137635f44fd88af00da042400a865b17be2f6c0a091831c322b82010c0190002043c02180c70042018c44d8bd3176a4234013876f155a2aac7128d7d14ce38bca38817d17c609c431187d300662f62010c0190002043c02180c7001222f43fa86f3023a0e1c138874b28e22a3423481bb102e1f245648ac5099a006e00a814080330004081810f0086031c004845d00fe02040108b1d00762aac55889fb14ce39c4030868f0032000c44d806d02fa18ec5658be517b22f54330865d0fb6051466c801a803301fc0408009118214b40148018807723cc63581ba8043003c087807f0102010c06380631136009c5ec8aad0c4635f40ee40018002502a005c201038e071410590cb0bf2131c03e81530e222252000c10f001600040108201038a00240fb84ec8043000401d82010359000601d810f0086031c0048063004256f40268087099a00048908af30cb62aac4fd806c809b0084ade803b0086031c04981dd151a11a403d402180c61a3c01d800b021e1c1402180c70012232c0408b1d009623cc5568aab155e35f45338e95004201340a78051113605f45658be5012a2f8a028c3a10de21dec85e80c0809b00ec08780810016)) (q (ReplayFast.packedGroup 4 0x2fb45658be517aa242c34780372c8e2f8c479809501fd004e004892f001622f41e192ab30da3602008cf330011003e44680408007043c0008071008a031c2ca80030112008c02f800f007a004434780ff1c190046000859500be008c044800b00ea0114270820114ce448c53b9039007d003e00085950006017c011808900e2011407f8e4e800700042ca80c7021e002c03a8045001222f43fa86f3002600f40838021001e166c0018015070e007c016874b15922074a8687c92c662ab4555884d1c4a27ec170912f2c1a579431d8147028a013a007c10f0fea0024209844506763cfc76f921a8017002c08780250012002c08787ff0f1a48e4497832f0052297c6c0862d11d900160e28009125e0012005c0010b2a043c0058001007a002422e807f0032008c02f8089007e005c00d8049001e009c34e801112622944017859b006203a421d91c0802300f434e803f008a01c406380ab1c9e16ec03c8e85155a2abc55880d913ae26ec74a8e7110ca439c79a8010804f043c0058001007a01fc02f8019007e005c016877b02f200240e28201023635dc01581ac8037000401686f10ef6006403f800b04be00241d0809900a2039465a8373321612c40c6804b0952047c2fb4017800201145bb92ef006a01c2005c009001624bc197810f0ffe) (q (ReplayFast.packedGroup 3 0x1402280c70112001c70681e50d1e0802003caad155e389474a8caf20720a22002c00b00ea0024003800512fe00dc2cd868f111200b4bb981bf0ebe00fa006c01d0012104c45e88eb008e196c76f8aab03425392003c009125e1ffc00840018006002c0048001125e043c3ff8013002200dc44d80bd17d9000e001800b0012043c0028013002e017c03a8007007a25fc01b88890b2a00b4bb980ab007e1d7cc4e40078012000c0878017007201c4005807500ce004c02f80f7000a1654347897f006e2224446802d000e5dcc01f800f0062024c059800c802f0024001892f021e1ffc0088013000a1c1446580611136) (ReplayFast.packedGroup 2 0x16e0024000810f00063c9c01a40038002043c017867d00122a8c4458889001605ca000c00100e2002c03a8003009200242ca810f000a2fbc3fa86f3070e008402280c70e961a3c006859b1f0e0054556802d1c4a0d12002c10f00021654038800b00ea000c024802300be))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h58 h90 h106 h108 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2791,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z3635,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1492,Z4073,Z1492,Z1492⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u71 Z302 71),Z2908,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3832,Z999,Z999⟩,⟨Z1619,Z4150,Z1619,Z1619⟩,Z2369⟩,⟨⟨Z526,Z3265,Z526,Z526⟩,⟨(R u71 Z1153 71),Z3936,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1794,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z670 70),Z3432,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1380,Z4005,Z1380,Z1380⟩,(R u70 Z1951 70),Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2813,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u90 90),Z3686,(R Z892 u90 90),(R Z892 u90 90)⟩,⟨(R Z1530 u90 90),Z4090,(R Z1530 u90 90),(R Z1530 u90 90)⟩,Z2233⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 (R u57 Z2955 57) 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3874,Z1037,Z1037⟩,⟨(R u1 Z1644 1),(R Z4166 u127 127),(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2396⟩,⟨⟨Z556,Z3282,Z556,Z556⟩,⟨Z1189,Z3953,Z1189,Z1189⟩,Z1835,(R Z2591 u122 122)⟩,⟨⟨Z709,Z3488,Z709,Z709⟩,⟨Z1406,Z4022,Z1406,Z1406⟩,(R u71 Z1997 71),Z2697⟩⟩,⟨⟨⟨Z141,Z2844,Z141,Z141⟩,⟨Z924,Z3749,Z924,Z924⟩,⟨Z1552,Z4108,Z1552,Z1552⟩,Z2305⟩,⟨⟨Z433,(R u121 Z3138 121),Z433,Z433⟩,⟨(R u6 Z1071 6),Z3902,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,(R Z2434 u127 127)⟩,⟨⟨Z584,Z3318,Z584,Z584⟩,⟨(R u121 Z1260 121),Z3971,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,(R Z2641 u123 123)⟩,⟨⟨Z749,Z3522,Z749,Z749⟩,⟨Z1431,Z4039,Z1431,Z1431⟩,Z2035,Z2739⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2881,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z3791,Z957,Z957⟩,⟨Z1590,Z4134,Z1590,Z1590⟩,Z2333⟩,⟨⟨Z495,Z3200,Z495,Z495⟩,⟨Z1110,Z3920,Z1110,Z1110⟩,Z1757,Z2477⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1351,Z3987,Z1351,Z1351⟩,(R u6 Z1915 6),Z2658⟩,⟨⟨Z786,Z3591,Z786,Z786⟩,⟨Z1468,(R Z4056 u90 90),Z1468,Z1468⟩,(R u121 Z2102 121),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2796,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3647,Z845,Z845⟩,⟨Z1497,Z4077,Z1497,Z1497⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u71 Z310 71),(R u121 Z2939 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3849,Z1003,Z1003⟩,⟨Z1626,Z4154,Z1626,Z1626⟩,Z2379⟩,⟨⟨Z532,Z3269,Z532,Z532⟩,⟨Z1163,Z3941,Z1163,Z1163⟩,Z1798,(R u58 Z2561 58)⟩,⟨⟨(R u70 Z677 70),Z3437,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1384,Z4009,Z1384,Z1384⟩,(R u7 Z1965 7),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2818,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3718,Z898,Z898⟩,⟨Z1535,Z4095,Z1535,Z1535⟩,Z2243⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u58 Z3066 58),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1045,Z3881,Z1045,Z1045⟩,(R u65 Z1670 65),Z2404⟩,⟨⟨Z565,Z3302,Z565,Z565⟩,⟨Z1200,Z3959,Z1200,Z1200⟩,(R Z1847 u108 108),Z2613⟩,⟨⟨(R u71 Z721 71),Z3500,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1410,Z4026,Z1410,Z1410⟩,(R u71 Z2003 71),Z2703⟩⟩,⟨⟨⟨Z188,Z2855,Z188,Z188⟩,⟨Z929,Z3759,Z929,Z929⟩,⟨Z1563,(R Z4112 u127 127),Z1563,Z1563⟩,Z2312⟩,⟨⟨(R u106 Z460 106),(R Z3155 u127 127),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u6 Z1077 6),Z3906,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u106 Z1730 106),Z2446⟩,⟨⟨(R Z601 u5 5),Z3322,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u58 Z1289 58),Z3975,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1890,(R Z2646 u123 123)⟩,⟨⟨Z758,Z3550,Z758,Z758⟩,⟨(R (R Z1451 u25 25) u61 61),Z4043,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2049,Z2748⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2885,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3805,Z973,Z973⟩,⟨Z1603,Z4138,Z1603,Z1603⟩,(R u106 Z2356 106)⟩,⟨⟨Z504,(R Z3207 u122 122),Z504,Z504⟩,⟨(R u7 Z1120 7),Z3924,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,(R Z2484 u108 108)⟩,⟨⟨(R Z632 u69 69),Z3380,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1362,Z3991,Z1362,Z1362⟩,(R u6 Z1923 6),Z2662⟩,⟨⟨Z791,Z3598,Z791,Z791⟩,⟨Z1476,(R Z4060 u90 90),Z1476,Z1476⟩,(R u121 Z2109 121),Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2802,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3654,Z858,Z858⟩,⟨Z1510,Z4082,Z1510,Z1510⟩,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2943 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3860,Z1019,Z1019⟩,⟨Z1633,Z4158,Z1633,Z1633⟩,Z2387⟩,⟨⟨Z537,Z3273,Z537,Z537⟩,⟨Z1172,Z3945,Z1172,Z1172⟩,Z1821,Z2573⟩,⟨⟨(R u7 Z688 7),Z3446,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1388,(R Z4013 u127 127),Z1388,Z1388⟩,(R u7 Z1976 7),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3724,Z903,Z903⟩,⟨Z1539,Z4099,Z1539,Z1539⟩,Z2291⟩,⟨⟨(R u65 Z405 65),Z3096,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z3885,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1681 65),Z2413⟩,⟨⟨(R Z575 u108 108),Z3306,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1210,Z3963,Z1210,Z1210⟩,(R Z1851 u108 108),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3508,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1420,Z4030,Z1420,Z1420⟩,Z2016,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2859,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3763,Z937,Z937⟩,⟨Z1572,Z4126,Z1572,Z1572⟩,Z2324⟩,⟨⟨Z477,(R Z3182 u61 61),Z477,Z477⟩,⟨(R u70 Z1093 70),Z3910,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1742,Z2458⟩,⟨⟨Z610,Z3331,Z610,Z610⟩,⟨Z1330,Z3979,Z1330,Z1330⟩,(R Z1901 u69 69),Z2650⟩,⟨⟨Z766,Z3568,Z766,Z766⟩,⟨Z1456,(R Z4047 u127 127),Z1456,Z1456⟩,Z2060,Z2752⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2891,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3823,Z977,Z977⟩,⟨Z1609,Z4142,Z1609,Z1609⟩,(R u106 Z2360 106)⟩,⟨⟨Z512,Z3231,Z512,Z512⟩,⟨(R u7 Z1130 7),Z3928,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1372 u123 123),Z3997,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1938 70),Z2666⟩,⟨⟨(R u1 Z804 1),Z3615,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1480,Z4064,Z1480,Z1480⟩,(R u106 Z2161 106),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2807,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3661,Z872,Z872⟩,⟨Z1522,Z4086,Z1522,Z1522⟩,Z2229⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u58 (R u57 Z2948 57) 58),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3864,Z1031,Z1031⟩,⟨Z1637,Z4162,Z1637,Z1637⟩,Z2392⟩,⟨⟨Z552,Z3278,Z552,Z552⟩,⟨Z1181,Z3949,Z1181,Z1181⟩,Z1825,Z2583⟩,⟨⟨(R u7 Z697 7),Z3469,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1392,Z4017,Z1392,Z1392⟩,(R u71 Z1988 71),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z3739,Z913,Z913⟩,⟨Z1544,Z4104,Z1544,Z1544⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u65 Z412 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1060 6),Z3897,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,(R Z2429 u127 127)⟩,⟨⟨(R Z579 u108 108),Z3310,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1215,Z3967,Z1215,Z1215⟩,Z1869,Z2626⟩,⟨⟨Z739,Z3514,Z739,Z739⟩,⟨(R Z1424 u90 90),Z4034,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2025,Z2729⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2872,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z3784,Z947,Z947⟩,⟨(R Z1585 u127 127),Z4130,(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2328⟩,⟨⟨Z484,Z3192,Z484,Z484⟩,⟨(R u70 Z1100 70),Z3914,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2464⟩,⟨⟨Z618,Z3339,Z618,Z618⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z3983 u90 90),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1905,Z2654⟩,⟨⟨Z777,Z3577,Z777,Z777⟩,⟨Z1462,(R Z4051 u90 90),Z1462,Z1462⟩,(R u121 (R u106 Z2093 106) 121),Z2756⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2899,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z3828,Z987,Z987⟩,⟨Z1613,(R Z4146 u127 127),Z1613,Z1613⟩,Z2365⟩,⟨⟨Z521,(R Z3235 u61 61),Z521,Z521⟩,⟨(R u71 Z1146 71),Z3932,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z661 70),Z3422,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1376,Z4001,Z1376,Z1376⟩,(R u70 Z1946 70),Z2676⟩,⟨⟨(R u65 Z826 65),Z3619,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1484,Z4069,Z1484,Z1484⟩,(R (R u106 Z2168 106) u122 122),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3641,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1493,Z4074,Z1493,Z1493⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u71 Z303 71),Z2909,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3843,Z1000,Z1000⟩,⟨Z1620,Z4151,Z1620,Z1620⟩,Z2371⟩,⟨⟨Z527,Z3266,Z527,Z527⟩,⟨(R u71 Z1155 71),(R Z3937 u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,Z2537⟩,⟨⟨(R u70 Z673 70),Z3433,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1381,Z4006,Z1381,Z1381⟩,Z1952,Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2814,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u90 90),Z3689,(R Z895 u90 90),(R Z895 u90 90)⟩,⟨(R Z1532 u90 90),Z4092,(R Z1532 u90 90),(R Z1532 u90 90)⟩,Z2240⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 (R Z2972 u42 42) 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3875,Z1039,Z1039⟩,⟨(R u1 Z1647 1),(R Z4167 u127 127),(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2398⟩,⟨⟨Z559,Z3283,Z559,Z559⟩,⟨Z1191,Z3954,Z1191,Z1191⟩,Z1837,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3491,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1407,Z4023,Z1407,Z1407⟩,(R u71 Z1999 71),Z2698⟩⟩,⟨⟨⟨Z161,Z2845,Z161,Z161⟩,⟨Z925,Z3756,Z925,Z925⟩,⟨Z1553,Z4109,Z1553,Z1553⟩,Z2306⟩,⟨⟨Z448,(R u121 Z3148 121),Z448,Z448⟩,⟨(R u6 Z1073 6),Z3903,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u106 Z1724 106),Z2435⟩,⟨⟨Z590,Z3319,Z590,Z590⟩,⟨(R u121 Z1261 121),Z3972,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,(R Z2642 u123 123)⟩,⟨⟨Z751,Z3525,Z751,Z751⟩,⟨Z1436,Z4040,Z1436,Z1436⟩,Z2042,Z2742⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2882,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z3792,Z958,Z958⟩,⟨Z1595,Z4135,Z1595,Z1595⟩,Z2343⟩,⟨⟨Z500,Z3204,Z500,Z500⟩,⟨(R u7 Z1113 7),Z3921,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1758,Z2481⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1353,Z3988,Z1353,Z1353⟩,(R u6 Z1918 6),Z2659⟩,⟨⟨Z787,Z3593,Z787,Z787⟩,⟨Z1471,(R Z4057 u90 90),Z1471,Z1471⟩,(R u121 Z2104 121),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3651,Z847,Z847⟩,⟨Z1505,Z4078,Z1505,Z1505⟩,Z2214⟩,⟨⟨(R u71 Z311 71),(R u121 Z2940 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3854,Z1004,Z1004⟩,⟨Z1628,Z4155,Z1628,Z1628⟩,Z2382⟩,⟨⟨Z533,Z3270,Z533,Z533⟩,⟨Z1167,Z3942,Z1167,Z1167⟩,Z1799,(R Z2564 u49 49)⟩,⟨⟨(R u70 Z679 70),Z3439,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1385,Z4010,Z1385,Z1385⟩,(R u7 Z1967 7),Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2819,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z899,Z3719,Z899,Z899⟩,⟨Z1536,Z4096,Z1536,Z1536⟩,Z2276⟩,⟨⟨(R u65 Z396 65),(R u58 Z3067 58),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3882,Z1048,Z1048⟩,(R u65 Z1673 65),Z2409⟩,⟨⟨Z567,Z3303,Z567,Z567⟩,⟨Z1202,Z3960,Z1202,Z1202⟩,Z1848,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3501,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1411,Z4027,Z1411,Z1411⟩,(R u71 Z2004 71),Z2704⟩⟩,⟨⟨⟨Z189,(R Z2856 u127 127),Z189,Z189⟩,⟨Z931,Z3760,Z931,Z931⟩,⟨Z1565,Z4123,Z1565,Z1565⟩,Z2316⟩,⟨⟨(R Z468 u90 90),Z3158,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1086 70),(R Z3907 u90 90),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2448⟩,⟨⟨(R Z602 u5 5),Z3324,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1290 u25 25),Z3976,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1892,Z2647⟩,⟨⟨Z760,Z3563,Z760,Z760⟩,⟨(R (R Z1453 u25 25) u61 61),Z4044,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2051,Z2749⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2887,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,Z3806,Z974,Z974⟩,⟨Z1604,(R Z4139 u127 127),Z1604,Z1604⟩,Z2357⟩,⟨⟨Z506,(R Z3209 u122 122),Z506,Z506⟩,⟨(R u7 Z1122 7),Z3925,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,Z2485⟩,⟨⟨Z633,Z3382,Z633,Z633⟩,⟨Z1365,Z3992,Z1365,Z1365⟩,(R u6 Z1924 6),Z2663⟩,⟨⟨Z792,Z3602,Z792,Z792⟩,⟨Z1477,(R Z4061 u90 90),Z1477,Z1477⟩,(R u106 Z2148 106),Z2779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3656,Z860,Z860⟩,⟨Z1511,Z4083,Z1511,Z1511⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z315,(R u121 Z2944 121),Z315,Z315⟩,⟨Z1022,Z3861,Z1022,Z1022⟩,⟨Z1634,Z4159,Z1634,Z1634⟩,Z2388⟩,⟨⟨Z548,Z3274,Z548,Z548⟩,⟨Z1174,Z3946,Z1174,Z1174⟩,Z1822,Z2577⟩,⟨⟨(R u7 Z691 7),Z3458,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1389,(R Z4014 u127 127),Z1389,Z1389⟩,(R u7 Z1977 7),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3733,Z905,Z905⟩,⟨Z1540,Z4100,Z1540,Z1540⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u65 Z408 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1055 u69 69),Z3886,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1682 65),Z2415⟩,⟨⟨(R Z576 u108 108),Z3307,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1212,Z3964,Z1212,Z1212⟩,Z1852,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3509,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1421,(R Z4031 u127 127),Z1421,Z1421⟩,Z2019,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2862,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3764,Z939,Z939⟩,⟨(R Z1582 u127 127),Z4127,(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2325⟩,⟨⟨Z478,Z3186,Z478,Z478⟩,⟨(R u70 Z1095 70),Z3911,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2459⟩,⟨⟨Z612,Z3333,Z612,Z612⟩,⟨Z1339,Z3980,Z1339,Z1339⟩,(R Z1902 u69 69),Z2651⟩,⟨⟨Z771,Z3572,Z771,Z771⟩,⟨Z1457,(R Z4048 u90 90),Z1457,Z1457⟩,Z2061,Z2753⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2893,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z3824,Z978,Z978⟩,⟨Z1610,Z4143,Z1610,Z1610⟩,(R u106 Z2361 106)⟩,⟨⟨Z513,(R (R Z3232 u59 59) u61 61),Z513,Z513⟩,⟨(R u71 Z1139 71),Z3929,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z648 6),Z3388,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1373 u123 123),Z3998,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),Z2667⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3616,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1481,Z4065,Z1481,Z1481⟩,(R (R (R u106 Z2164 106) u108 108) u122 122),Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2808,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3663,Z875,Z875⟩,⟨Z1523,Z4087,Z1523,Z1523⟩,Z2230⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u58 (R u57 Z2950 57) 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3866,Z1032,Z1032⟩,⟨Z1638,Z4163,Z1638,Z1638⟩,Z2393⟩,⟨⟨Z553,Z3279,Z553,Z553⟩,⟨Z1184,Z3950,Z1184,Z1184⟩,Z1826,Z2586⟩,⟨⟨(R u7 Z700 7),Z3470,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1393,Z4018,Z1393,Z1393⟩,(R u71 Z1991 71),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2836,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z3741,Z916,Z916⟩,⟨Z1547,Z4105,Z1547,Z1547⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z417,(R (R Z3104 u108 108) u122 122),Z417,Z417⟩,⟨(R u6 Z1063 6),Z3899,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,(R Z2431 u127 127)⟩,⟨⟨Z580,(R Z3314 u127 127),Z580,Z580⟩,⟨(R u121 Z1255 121),Z3968,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1874 u5 5),Z2627⟩,⟨⟨Z743,Z3515,Z743,Z743⟩,⟨(R Z1425 u90 90),Z4035,(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2028,Z2730⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2875,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3786,Z949,Z949⟩,⟨(R Z1586 u127 127),(R Z4131 u127 127),(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2329⟩,⟨⟨Z487,Z3194,Z487,Z487⟩,⟨(R u70 Z1102 70),Z3915,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2469⟩,⟨⟨Z619,Z3341,Z619,Z619⟩,⟨(R Z1347 u59 59),(R Z3984 u90 90),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1909 6),Z2655⟩,⟨⟨Z778,Z3578,Z778,Z778⟩,⟨Z1463,(R Z4053 u90 90),Z1463,Z1463⟩,(R u121 (R u106 Z2096 106) 121),Z2757⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2903,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3829,Z991,Z991⟩,⟨Z1614,Z4147,Z1614,Z1614⟩,(R u106 Z2366 106)⟩,⟨⟨Z522,(R Z3236 u59 59),Z522,Z522⟩,⟨(R u71 Z1148 71),Z3933,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z664 70),Z3424,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1377,Z4002,Z1377,Z1377⟩,(R u70 Z1947 70),Z2677⟩,⟨⟨(R u65 Z828 65),Z3620,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1485,Z4070,Z1485,Z1485⟩,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z837 65),Z3642,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1494,Z4075,Z1494,Z1494⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u71 Z308 71),Z2910,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3847,Z1001,Z1001⟩,⟨Z1623,(R Z4152 u127 127),Z1623,Z1623⟩,(R u106 Z2372 106)⟩,⟨⟨Z528,Z3267,Z528,Z528⟩,⟨(R u71 Z1156 71),(R Z3938 u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1796,Z2541⟩,⟨⟨(R u70 Z674 70),Z3434,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1382,Z4007,Z1382,Z1382⟩,Z1958,Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2815,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z896 u90 90),Z3690,(R Z896 u90 90),(R Z896 u90 90)⟩,⟨(R Z1533 u90 90),Z4093,(R Z1533 u90 90),(R Z1533 u90 90)⟩,Z2241⟩,⟨⟨Z368,Z3052,Z368,Z368⟩,⟨Z1041,Z3876,Z1041,Z1041⟩,(R u1 Z1653 1),Z2399⟩,⟨⟨Z561,Z3284,Z561,Z561⟩,⟨Z1194,Z3955,Z1194,Z1194⟩,Z1841,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3495,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1408,Z4024,Z1408,Z1408⟩,(R u71 Z2000 71),Z2699⟩⟩,⟨⟨⟨Z162,(R Z2853 u127 127),Z162,Z162⟩,⟨Z926,Z3757,Z926,Z926⟩,⟨Z1561,Z4110,Z1561,Z1561⟩,Z2307⟩,⟨⟨(R u106 Z451 106),(R u121 Z3149 121),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u6 Z1074 6),Z3904,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2436⟩,⟨⟨Z596,Z3320,Z596,Z596⟩,⟨(R Z1263 u90 90),Z3973,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1884,(R Z2644 u123 123)⟩,⟨⟨Z752,Z3545,Z752,Z752⟩,⟨Z1442,Z4041,Z1442,Z1442⟩,Z2045,Z2745⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2883,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z964,Z3801,Z964,Z964⟩,⟨Z1599,Z4136,Z1599,Z1599⟩,Z2345⟩,⟨⟨Z501,(R Z3205 u122 122),Z501,Z501⟩,⟨(R u7 Z1116 7),Z3922,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R Z2482 u108 108)⟩,⟨⟨(R Z630 u69 69),Z3376,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1356,Z3989,Z1356,Z1356⟩,(R u6 Z1920 6),Z2660⟩,⟨⟨Z789,Z3595,Z789,Z789⟩,⟨Z1474,(R Z4058 u90 90),Z1474,Z1474⟩,(R u121 Z2106 121),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3652,Z849,Z849⟩,⟨Z1506,Z4080,Z1506,Z1506⟩,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨(R u71 Z312 71),(R u121 Z2941 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1006,Z3858,Z1006,Z1006⟩,⟨Z1629,Z4156,Z1629,Z1629⟩,Z2383⟩,⟨⟨Z534,Z3271,Z534,Z534⟩,⟨Z1168,Z3943,Z1168,Z1168⟩,Z1805,Z2570⟩,⟨⟨Z682,Z3441,Z682,Z682⟩,⟨Z1386,Z4011,Z1386,Z1386⟩,(R u7 Z1968 7),Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2820,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3721,Z900,Z900⟩,⟨Z1537,Z4097,Z1537,Z1537⟩,Z2278⟩,⟨⟨(R u65 Z399 65),(R u58 Z3068 58),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3883,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1676 65),Z2410⟩,⟨⟨Z570,Z3304,Z570,Z570⟩,⟨Z1204,Z3961,Z1204,Z1204⟩,(R Z1849 u108 108),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3503,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1418,Z4028,Z1418,Z1418⟩,Z2005,Z2710⟩⟩,⟨⟨⟨Z190,(R Z2857 u127 127),Z190,Z190⟩,⟨Z933,Z3761,Z933,Z933⟩,⟨Z1566,Z4124,Z1566,Z1566⟩,Z2317⟩,⟨⟨Z474,(R u58 Z3177 58),Z474,Z474⟩,⟨(R u70 Z1089 70),(R Z3908 u90 90),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u106 Z1733 106),Z2453⟩,⟨⟨Z607,Z3327,Z607,Z607⟩,⟨Z1322,(R Z3977 u127 127),Z1322,Z1322⟩,Z1895,Z2648⟩,⟨⟨Z761,Z3564,Z761,Z761⟩,⟨(R (R Z1454 u25 25) u61 61),Z4045,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2054,Z2750⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2888,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,Z3816,Z975,Z975⟩,⟨Z1607,Z4140,Z1607,Z1607⟩,Z2358⟩,⟨⟨Z507,(R Z3210 u122 122),Z507,Z507⟩,⟨(R u7 Z1127 7),Z3926,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,(R Z2486 u108 108)⟩,⟨⟨(R u6 Z635 6),Z3384,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1370 u123 123),Z3995,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1925 6),Z2664⟩,⟨⟨(R u1 Z795 1),Z3613,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1478,(R (R Z4062 u90 90) u127 127),Z1478,Z1478⟩,(R u106 Z2150 106),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3658,Z868,Z868⟩,⟨Z1516,Z4084,Z1516,Z1516⟩,(R Z2222 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z3862,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1635,Z4160,Z1635,Z1635⟩,Z2389⟩,⟨⟨Z550,Z3275,Z550,Z550⟩,⟨Z1176,(R Z3947 u90 90),Z1176,Z1176⟩,Z1823,Z2579⟩,⟨⟨(R u7 Z694 7),Z3462,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1390,Z4015,Z1390,Z1390⟩,(R u7 Z1978 7),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3735,Z907,Z907⟩,⟨Z1541,(R Z4101 u127 127),Z1541,Z1541⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u65 Z409 65),(R (R Z3100 u122 122) u123 123),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1056 u69 69),Z3895,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1685 65),Z2419⟩,⟨⟨(R Z577 u108 108),Z3308,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1213,Z3965,Z1213,Z1213⟩,Z1860,Z2623⟩,⟨⟨(R u71 Z732 71),Z3510,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1422 u90 90),(R Z4032 u90 90),(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2022,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2866,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z942,Z3775,Z942,Z942⟩,⟨(R Z1583 u127 127),Z4128,(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2326⟩,⟨⟨Z480,Z3187,Z480,Z480⟩,⟨(R u70 Z1097 70),Z3912,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1747,Z2460⟩,⟨⟨Z613,Z3335,Z613,Z613⟩,⟨(R (R Z1344 u25 25) u59 59),Z3981,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1903 u69 69),Z2652⟩,⟨⟨Z772,Z3574,Z772,Z772⟩,⟨Z1459,(R Z4049 u90 90),Z1459,Z1459⟩,Z2062,Z2754⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2894,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,Z3826,Z979,Z979⟩,⟨Z1611,Z4144,Z1611,Z1611⟩,(R u106 Z2362 106)⟩,⟨⟨Z516,(R (R Z3233 u59 59) u61 61),Z516,Z516⟩,⟨(R u71 Z1142 71),Z3930,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z651 6),Z3390,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1374 u123 123),Z3999,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1941 70),Z2674⟩,⟨⟨(R u65 Z821 65),Z3617,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1482,Z4067,Z1482,Z1482⟩,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2784⟩⟩⟩,⟨⟨⟨⟨Z35,Z2811,Z35,Z35⟩,⟨Z878,Z3670,Z878,Z878⟩,⟨(R Z1528 u90 90),Z4088,(R Z1528 u90 90),(R Z1528 u90 90)⟩,Z2231⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u58 (R u57 Z2951 57) 58),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3868,Z1034,Z1034⟩,⟨Z1639,(R Z4164 u127 127),Z1639,Z1639⟩,Z2394⟩,⟨⟨Z554,Z3280,Z554,Z554⟩,⟨Z1186,Z3951,Z1186,Z1186⟩,Z1828,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3472,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1394,Z4019,Z1394,Z1394⟩,(R u71 Z1993 71),Z2694⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2838,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3742,Z919,Z919⟩,⟨Z1549,Z4106,Z1549,Z1549⟩,Z2303⟩,⟨⟨Z421,(R u121 Z3136 121),Z421,Z421⟩,⟨(R u6 Z1067 6),Z3900,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1718 u42 42),(R Z2432 u127 127)⟩,⟨⟨Z581,(R Z3315 u127 127),Z581,Z581⟩,⟨(R u121 Z1257 121),Z3969,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1875 u5 5),Z2636⟩,⟨⟨Z745,Z3517,Z745,Z745⟩,⟨(R Z1427 u90 90),Z4036,(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z2033,Z2735⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2878,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3787,Z950,Z950⟩,⟨Z1587,Z4132,Z1587,Z1587⟩,Z2331⟩,⟨⟨Z490,Z3198,Z490,Z490⟩,⟨(R u70 Z1103 70),Z3916,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2471⟩,⟨⟨Z622,Z3353,Z622,Z622⟩,⟨(R (R Z1348 u25 25) u59 59),Z3985,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1912 6),Z2656⟩,⟨⟨Z781,Z3579,Z781,Z781⟩,⟨Z1465,(R Z4054 u90 90),Z1465,Z1465⟩,(R u121 (R u106 Z2098 106) 121),Z2758⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2906,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z3830,Z992,Z992⟩,⟨Z1616,Z4148,Z1616,Z1616⟩,(R u106 Z2367 106)⟩,⟨⟨Z524,(R (R Z3237 u59 59) u61 61),Z524,Z524⟩,⟨(R u71 Z1150 71),Z3934,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z667 70),Z3425,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1378,Z4003,Z1378,Z1378⟩,(R u70 Z1949 70),Z2678⟩,⟨⟨(R u65 Z830 65),Z3625,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1487,Z4071,Z1487,Z1487⟩,Z2170,Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2794,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3645,Z840,Z840⟩,⟨Z1496,(R Z4076 u127 127),Z1496,Z1496⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z309 71),Z2911,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3848,Z1002,Z1002⟩,⟨Z1625,Z4153,Z1625,Z1625⟩,(R u106 Z2374 106)⟩,⟨⟨Z529,Z3268,Z529,Z529⟩,⟨Z1158,Z3940,Z1158,Z1158⟩,Z1797,Z2560⟩,⟨⟨(R u70 Z676 70),Z3436,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1383,Z4008,Z1383,Z1383⟩,(R u7 Z1962 7),Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2817,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z897 u90 90),Z3716,(R Z897 u90 90),(R Z897 u90 90)⟩,⟨Z1534,Z4094,Z1534,Z1534⟩,Z2242⟩,⟨⟨(R u1 Z379 1),(R u58 Z3064 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3880,Z1043,Z1043⟩,(R (R Z1661 u41 41) u49 49),Z2401⟩,⟨⟨Z564,Z3301,Z564,Z564⟩,⟨Z1196,Z3956,Z1196,Z1196⟩,(R Z1846 u108 108),Z2594⟩,⟨⟨(R u71 Z720 71),Z3498,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1409,Z4025,Z1409,Z1409⟩,(R u71 Z2002 71),Z2700⟩⟩,⟨⟨⟨Z187,(R Z2854 u127 127),Z187,Z187⟩,⟨Z928,Z3758,Z928,Z928⟩,⟨Z1562,Z4111,Z1562,Z1562⟩,Z2311⟩,⟨⟨(R u106 Z454 106),(R u121 Z3150 121),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u6 Z1076 6),Z3905,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u106 Z1727 106),Z2439⟩,⟨⟨Z599,Z3321,Z599,Z599⟩,⟨Z1286,Z3974,Z1286,Z1286⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨Z755,Z3546,Z755,Z755⟩,⟨(R (R Z1450 u25 25) u61 61),Z4042,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2048,Z2747⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2884,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,Z3803,Z972,Z972⟩,⟨Z1601,Z4137,Z1601,Z1601⟩,(R Z2354 u42 42)⟩,⟨⟨Z503,(R Z3206 u122 122),Z503,Z503⟩,⟨(R u7 Z1118 7),Z3923,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,(R Z2483 u108 108)⟩,⟨⟨(R Z631 u69 69),Z3378,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1360,Z3990,Z1360,Z1360⟩,(R u6 Z1921 6),Z2661⟩,⟨⟨Z790,Z3596,Z790,Z790⟩,⟨Z1475,(R Z4059 u90 90),Z1475,Z1475⟩,(R u121 Z2107 121),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3653,Z856,Z856⟩,⟨Z1509,Z4081,Z1509,Z1509⟩,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨(R u71 Z313 71),(R u121 Z2942 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3859,Z1013,Z1013⟩,⟨Z1632,(R Z4157 u127 127),Z1632,Z1632⟩,Z2385⟩,⟨⟨Z536,Z3272,Z536,Z536⟩,⟨Z1170,Z3944,Z1170,Z1170⟩,Z1820,Z2571⟩,⟨⟨Z686,Z3443,Z686,Z686⟩,⟨Z1387,Z4012,Z1387,Z1387⟩,(R u7 Z1971 7),Z2687⟩⟩,⟨⟨⟨Z88,Z2821,Z88,Z88⟩,⟨Z902,Z3722,Z902,Z902⟩,⟨Z1538,Z4098,Z1538,Z1538⟩,Z2285⟩,⟨⟨(R u65 Z402 65),(R Z3077 u59 59),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3884,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨Z574,Z3305,Z574,Z574⟩,⟨Z1207,Z3962,Z1207,Z1207⟩,(R Z1850 u108 108),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3505,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1419,Z4029,Z1419,Z1419⟩,Z2011,Z2716⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2858 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3762,Z935,Z935⟩,⟨Z1571,Z4125,Z1571,Z1571⟩,Z2323⟩,⟨⟨Z475,Z3178,Z475,Z475⟩,⟨(R u70 Z1091 70),Z3909,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u106 Z1736 106),Z2456⟩,⟨⟨Z609,Z3328,Z609,Z609⟩,⟨Z1328,(R Z3978 u127 127),Z1328,Z1328⟩,(R Z1900 u69 69),Z2649⟩,⟨⟨Z763,Z3566,Z763,Z763⟩,⟨Z1455,Z4046,Z1455,Z1455⟩,Z2059,Z2751⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2890,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z3817,Z976,Z976⟩,⟨Z1608,Z4141,Z1608,Z1608⟩,Z2359⟩,⟨⟨Z510,Z3220,Z510,Z510⟩,⟨(R u7 Z1129 7),Z3927,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,(R Z2487 u108 108)⟩,⟨⟨(R u6 Z642 6),Z3385,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1371 u123 123),Z3996,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1935 70),Z2665⟩,⟨⟨(R u1 Z798 1),Z3614,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1479,Z4063,Z1479,Z1479⟩,(R u106 Z2152 106),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3660,Z870,Z870⟩,⟨Z1517,Z4085,Z1517,Z1517⟩,Z2228⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u58 (R u57 Z2947 57) 58),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z3863,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1636,(R Z4161 u127 127),Z1636,Z1636⟩,Z2390⟩,⟨⟨Z551,Z3276,Z551,Z551⟩,⟨Z1178,(R Z3948 u90 90),Z1178,Z1178⟩,Z1824,Z2580⟩,⟨⟨(R u7 Z695 7),Z3467,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1391,(R Z4016 u90 90),Z1391,Z1391⟩,Z1979,Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3737,Z911,Z911⟩,⟨Z1543,Z4103,Z1543,Z1543⟩,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z411 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z3896,Z1057,Z1057⟩,Z1687,Z2421⟩,⟨⟨(R Z578 u108 108),Z3309,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1214,Z3966,Z1214,Z1214⟩,Z1866,Z2624⟩,⟨⟨Z735,Z3512,Z735,Z735⟩,⟨(R Z1423 u90 90),Z4033,(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2023,Z2728⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2871,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z945,Z3778,Z945,Z945⟩,⟨(R Z1584 u127 127),Z4129,(R Z1584 u127 127),(R Z1584 u127 127)⟩,Z2327⟩,⟨⟨Z481,Z3188,Z481,Z481⟩,⟨(R u70 Z1099 70),Z3913,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2461⟩,⟨⟨Z616,Z3337,Z616,Z616⟩,⟨(R (R Z1345 u25 25) u59 59),Z3982,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R Z1904 u69 69),Z2653⟩,⟨⟨Z775,Z3575,Z775,Z775⟩,⟨Z1460,(R Z4050 u90 90),Z1460,Z1460⟩,Z2063,Z2755⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2897,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z3827,Z985,Z985⟩,⟨Z1612,Z4145,Z1612,Z1612⟩,Z2363⟩,⟨⟨Z519,(R (R Z3234 u59 59) u61 61),Z519,Z519⟩,⟨(R u71 Z1144 71),Z3931,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,(R u121 Z2523 121)⟩,⟨⟨Z656,Z3405,Z656,Z656⟩,⟨Z1375,Z4000,Z1375,Z1375⟩,(R u70 Z1944 70),Z2675⟩,⟨⟨(R u65 Z824 65),Z3618,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1483,Z4068,Z1483,Z1483⟩,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2812,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3684,Z884,Z884⟩,⟨(R Z1529 u90 90),(R Z4089 u127 127),(R Z1529 u90 90),(R Z1529 u90 90)⟩,Z2232⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 (R u57 Z2953 57) 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3873,Z1035,Z1035⟩,⟨Z1640,Z4165,Z1640,Z1640⟩,Z2395⟩,⟨⟨Z555,Z3281,Z555,Z555⟩,⟨Z1187,Z3952,Z1187,Z1187⟩,Z1829,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3479,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1395,Z4020,Z1395,Z1395⟩,(R u71 Z1994 71),Z2696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3746,Z921,Z921⟩,⟨Z1550,Z4107,Z1550,Z1550⟩,Z2304⟩,⟨⟨Z424,(R u121 Z3137 121),Z424,Z424⟩,⟨(R u6 Z1069 6),Z3901,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u106 Z1721 106),(R Z2433 u127 127)⟩,⟨⟨Z583,Z3317,Z583,Z583⟩,⟨(R u121 Z1258 121),Z3970,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,Z2639⟩,⟨⟨Z746,Z3519,Z746,Z746⟩,⟨Z1428,Z4038,Z1428,Z1428⟩,Z2034,Z2736⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2880,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3789,Z951,Z951⟩,⟨Z1589,Z4133,Z1589,Z1589⟩,Z2332⟩,⟨⟨Z493,Z3199,Z493,Z493⟩,⟨Z1105,Z3919,Z1105,Z1105⟩,Z1754,Z2475⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨Z1350,Z3986,Z1350,Z1350⟩,(R u6 Z1914 6),Z2657⟩,⟨⟨Z784,Z3589,Z784,Z784⟩,⟨Z1466,(R Z4055 u90 90),Z1466,Z1466⟩,(R u121 (R u106 Z2100 106) 121),Z2761⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2907,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3831,Z998,Z998⟩,⟨Z1617,Z4149,Z1617,Z1617⟩,(R u106 Z2368 106)⟩,⟨⟨Z525,Z3264,Z525,Z525⟩,⟨(R u71 Z1152 71),Z3935,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z668 70),Z3427,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1379,Z4004,Z1379,Z1379⟩,(R u70 Z1950 70),Z2679⟩,⟨⟨(R u65 Z832 65),Z3632,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1488,Z4072,Z1488,Z1488⟩,Z2179,Z2790⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
