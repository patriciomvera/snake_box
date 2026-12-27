import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 141304358969585) (lf 286727) (lf 286727)) (node (lf 56628540153895) (lf 15435874321) (lf 56628540153895) (lf 56628540153895)) (lf 97322144410151951708749891) (lf 9298167940976811278492)) (node (node (lf 1543675923) (lf 3522841) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 131953610063926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035271) (lf 13134568226422339960868)) (node (node (lf 1261025489527685128) (lf 3375433) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (lf 62128917192783) (lf 136905372803241)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 123709622509769) (lf 13577312605488510992432))) (node (node (node (lf 1122437) (lf 9482770506747171569856) (lf 1122437) (lf 1122437)) (node (lf 8486322021408760414342) (lf 125354526933016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 97926681115943859833552900) (lf 123710025162911)) (node (node (lf 29139004497941) (lf 3211559) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 13208364209916567142438)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953510057) (lf 17047535718) (lf 12953510057) (lf 12953510057)) (lf 8855378520966094717072) (lf 68726792429645)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244527) (lf 8265118743802991411352) (lf 9445818463007429755056))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 125355600674856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687899719) (lf 1585320401457348688)) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 126457259802696) (lf 106114751783085) (lf 106114751783085)) (lf 15906480331) (lf 62129454243913)) (node (node (lf 6241361941) (lf 3375457) (lf 6241361941) (lf 6241361941)) (lf 1116998272919437480) (lf 1531274456545771540) (lf 139104127590573)) (node (node (lf 6644129827) (lf 15033171973) (lf 6644129827) (lf 6644129827)) (lf 140200551866551) (lf 999920078253801626) (lf 2089213))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 8486430125394151096454) (lf 9445746397715736690848)) (node (node (lf 118207768879251) (lf 3277119) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405347) (lf 119861129461846) (lf 3691405347) (lf 3691405347)) (lf 6375989319) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3457383) (lf 2214846487) (lf 2214846487)) (lf 12819325083) (lf 1540282755446358086) (lf 140203907735727)) (node (node (lf 88255274414894044026257412) (lf 15435874311) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17248559295) (lf 68725718556701) (lf 1711436585126035516)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358904001) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 2080785) (lf 56628540203047) (lf 56628540203047)) (lf 111063963566275) (lf 53332690034767)) (node (node (lf 3422740499) (lf 3375389) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 109963645616186) (lf 4228259887) (lf 4228259887)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 10805780631) (lf 3490121) (lf 10805780631) (lf 10805780631)) (node (lf 1396149973036711974) (lf 138553498501216) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 101553310987325458780586000) (lf 9150634525732254580904)) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 119311441666201) (lf 141303419363565))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 136349643374616) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 83417800140907063963435012) (lf 3424553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711606425) (lf 2081002) (lf 16711606425) (lf 16711606425)) (lf 6107603027) (lf 139104396091627)) (node (node (lf 123708011454621) (lf 3383707) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148527) (lf 1794139) (lf 203416228479026))) (node (node (node (lf 630801) (lf 3211529) (lf 630801) (lf 630801)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (lf 98530627489893313900199942) (lf 123710025212113)) (node (node (lf 30238247673875) (lf 3522869) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607917) (lf 138551887888456) (lf 132504104607917) (lf 132504104607917)) (lf 14832738501) (lf 57731273269289)) (node (node (lf 10537361557) (lf 3490145) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 121510599237829) (lf 62129856897103)) (node (node (lf 11476983971) (lf 1917061) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 68725987057755) (lf 2089195))) (node (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 40136939708425) (lf 6778806307)) (node (node (lf 118208171532435) (lf 3440961) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 15705227350) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 132506789404873)) (node (node (lf 4228112411) (lf 3162479) (lf 4228112411) (lf 4228112411)) (lf 68723839311931) (lf 122610110881991) (lf 140203773485231)) (node (node (lf 125906229436579) (lf 2080775) (lf 125906229436579) (lf 125906229436579)) (lf 17248559281) (lf 123709890977949) (lf 16980484285)))) (node (node (node (node (lf 1335443) (lf 141304224751809) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 100065759117336) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 52232909938767)) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 129757741613220)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (node (lf 12819292327) (lf 131956697071716) (lf 12819292327) (lf 12819292327)) (lf 123709085573321) (lf 131407546245323)) (node (node (lf 35736342732825) (lf 3473785) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971885) (lf 123709622493337) (lf 132507192074417))) (node (node (node (lf 1122439) (lf 3260675) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929608) (lf 100066832859176) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7822338331541218279556) (lf 9371954918371161129118)) (node (node (lf 99516071190675) (lf 3162411) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 131954281152576) (lf 35737416622121) (lf 35737416622121)) (lf 6241787981) (lf 127558852591782)) (node (node (lf 981886983952629915) (lf 3490135) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12148088985) (lf 138555109113976) (lf 12148088985) (lf 12148088985)) (lf 5839151171) (lf 130307900350669)) (node (node (lf 1335331) (lf 12080021509) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 51133398278219) (lf 3080313))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 141302345490641)) (node (node (lf 47832447000599) (lf 3473719) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497320592) (lf 123159530176596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1695823) (lf 66527500738633)) (node (node (lf 12684894365) (lf 3375461) (lf 12684894365) (lf 12684894365)) (lf 33539064422427) (lf 990910679573102740) (lf 132507192090855)) (node (node (lf 55528088969251) (lf 139271) (lf 55528088969251) (lf 55528088969251)) (lf 35738221944865) (lf 68725718605901) (lf 1925307))) (node (node (node (lf 139273) (lf 3211543) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 109963377180726) (lf 12684992683) (lf 12684992683)) (lf 12101532526851584983048) (lf 1876069)) (node (node (lf 7895918115861830975622) (lf 3547567) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387141674136125460) (lf 123159932829786) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 13893198023) (lf 128108608430249)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 122060287959190) (lf 9372026984762365821102)) (node (node (lf 6641602578041397330052) (lf 12215001142) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033730115) (lf 139103322218709) (lf 17249067231)))) (node (node (node (node (lf 73733) (lf 141303956119745) (lf 73733) (lf 73733)) (node (lf 127005875298467) (lf 116558433779736) (lf 127005875298467) (lf 127005875298467)) (lf 55530505183301) (lf 123710025195727)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (lf 1486230763086635074) (lf 61029808136231)) (node (node (lf 50031738707987) (lf 3244369) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953510069) (lf 15705358438) (lf 12953510069) (lf 12953510069)) (lf 132505178579145) (lf 68727060930661)) (node (node (lf 87045020344130017658339344) (lf 3219847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808194401632412) (lf 136904298930377) (lf 9445818464107210014896))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653543) (lf 116559507521576) (lf 11879653543) (lf 11879653543)) (lf 47833655337027) (lf 53332690051153)) (node (node (lf 117110136283283) (lf 3309867) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 117661166649416) (lf 62125695672361) (lf 62125695672361)) (lf 7315628109) (lf 66527500755045)) (node (node (lf 2214830101) (lf 3440987) (lf 2214830101) (lf 2214830101)) (lf 16711688361) (lf 1744981) (lf 132507057823917)) (node (node (lf 6644080675) (lf 13422362629) (lf 6644080675) (lf 6644080675)) (lf 140200686117039) (lf 12765570287955624935450) (lf 17249018089))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 84022336846697872777953286) (lf 3391803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 131955623329876) (lf 3959857203) (lf 3959857203)) (lf 7449747535) (lf 66528037642281)) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 140203907735783)) (node (node (lf 55528894308389) (lf 14362001415) (lf 55528894308389) (lf 55528894308389)) (lf 1441187618913386528) (lf 53332555767837) (lf 68726792364093))) (node (node (node (lf 1187977) (lf 3408153) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 123157516910646) (lf 15906250925) (lf 15906250925)) (lf 119310502125765) (lf 59930162274341)) (node (node (lf 13745439023113) (lf 3227973) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058213) (lf 131956025983066) (lf 12685058213) (lf 12685058213)) (lf 16040845519) (lf 136904835899593)) (node (node (lf 12819112095) (lf 3506545) (lf 12819112095) (lf 12819112095)) (lf 68723839311925) (lf 123709622509781) (lf 62129856946225)) (node (node (lf 30239321546787) (lf 14362001425) (lf 30239321546787) (lf 30239321546787)) (lf 5570617411) (lf 139103053717661) (lf 17114718399))))) (node (node (node (node (node (lf 286739) (lf 141304358969569) (lf 286739) (lf 286739)) (node (lf 30239724199971) (lf 1916945) (lf 30239724199971) (lf 30239724199971)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 1261025489527668744) (lf 3408201) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 30239992635415) (lf 126458870415456) (lf 30239992635415) (lf 30239992635415)) (lf 53331750395977) (lf 132506789159081)) (node (node (lf 12819095703) (lf 3506547) (lf 12819095703) (lf 12819095703)) (lf 95507501207548606221221916) (lf 136904298930391) (lf 13577312605488242360368))) (node (node (node (lf 1220741) (lf 9482770506746634698944) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 126454038577176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111478853827) (lf 140202833862863)) (node (node (lf 46731190542357) (lf 3227943) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953510041) (lf 16108044400) (lf 12953510041) (lf 12953510041)) (lf 8855446076609906966672) (lf 68726792429613)) (node (node (lf 123705863954585) (lf 3473789) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244511) (lf 9150562459341049888920) (lf 811091))) (node (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 56630151012419) (lf 1585320401457348640)) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 15705112648) (lf 132503030849705) (lf 132503030849705)) (lf 14027432133) (lf 62129454243881)) (node (node (lf 6241624093) (lf 3408225) (lf 6241624093) (lf 6241624093)) (lf 1116992775226982552) (lf 1531270608053633044) (lf 9298240007368015970476)) (node (node (lf 87650737709102135901454371) (lf 15301640197) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 1810525) (lf 2072811))) (node (node (node (lf 1302663) (lf 3391763) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 15704948788) (lf 4094042157) (lf 4094042157)) (lf 8486466154191170060422) (lf 9445746396616225063072)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405331) (lf 123159664394326) (lf 3691405331) (lf 3691405331)) (lf 7449731143) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3539303) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 1540282755446358038) (lf 140203773485287)) (node (node (lf 125905424130211) (lf 1916935) (lf 125905424130211) (lf 125905424130211)) (lf 106115691323553) (lf 105180088500219139439820828) (lf 1711436585126035516)))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 2080913) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1613893) (lf 53332690034719)) (node (node (lf 5570224147) (lf 3408159) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (lf 8560262138234951729288) (lf 129757943210180)) (node (node (lf 10805780629) (lf 3539273) (lf 10805780629) (lf 10805780629)) (node (lf 1396149973036711958) (lf 17047486560) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 101553901283135817486237712) (lf 9150666052579047833768)) (node (node (lf 35736342749209) (lf 3408249) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665309) (lf 136903762043033) (lf 132507192107217))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 138548666662936) (lf 57727649128485) (lf 57727649128485)) (lf 125907840344261) (lf 140202699579599)) (node (node (lf 83418980732527781374738436) (lf 3457321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 130857454854342)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953493673) (lf 136355548954736) (lf 12953493673) (lf 12953493673)) (lf 5704933443) (lf 132507057873101)) (node (node (lf 123708011454617) (lf 139269) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 52233044189267) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3227913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 141302345490653)) (node (node (lf 47830433718291) (lf 3359031) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607913) (lf 17047289928) (lf 132504104607913) (lf 132504104607913)) (lf 15906480325) (lf 66528037642341)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (lf 34638710399027) (lf 119311307415701) (lf 62129856897071)) (node (node (lf 93469629776035) (lf 16643981317) (lf 93469629776035) (lf 93469629776035)) (lf 9371806279240076607646) (lf 53332555816989) (lf 2089179))) (node (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 17047126068) (lf 7315365933) (lf 7315365933)) (lf 44535120453641) (lf 6913024067)) (node (node (lf 118209782145171) (lf 3473729) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661834789) (lf 131955757547606) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 132506789404841)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 119311441649815) (lf 140203773452495)) (node (node (lf 125905692598437) (lf 2080903) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595480224) (lf 121510733455565) (lf 141304224653533)))) (node (node (node (node (lf 1597587) (lf 141304224686305) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 102264782405656) (lf 127005338443943) (lf 127005338443943)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (lf 50033081294923) (lf 1062977070777794724)) (node (node (lf 32437673631771) (lf 3359055) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282290327) (lf 136354743648356) (lf 12282290327) (lf 12282290327)) (lf 132505178595529) (lf 15906726059)) (node (node (lf 53328528777241) (lf 3506553) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 136903762026697) (lf 132507191877809))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331913224) (lf 102265856147496) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8412634141899923931268) (lf 9371954918370892693662)) (node (node (lf 117108257235091) (lf 3195179) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 138551351017536) (lf 62125695688745) (lf 62125695688745)) (lf 7315529805) (lf 130857387475110)) (node (node (lf 1286173) (lf 3539287) (lf 1286173) (lf 1286173)) (node (lf 16711590057) (lf 17047683192) (lf 16711590057) (lf 16711590057)) (lf 5839151123) (lf 130307900350637)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 106115691372719) (lf 51133398278171) (lf 25233924200))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 105565196386356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486189767) (lf 123710025113761)) (node (node (lf 30238650327059) (lf 3506487) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855301943827497287824) (lf 125358553464916) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5436465227) (lf 66527500738601)) (node (node (lf 14832378013) (lf 3391845) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051498) (lf 120960776315028) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 12214919222) (lf 55528894275619) (lf 55528894275619)) (lf 1441187619047702576) (lf 68725718605853) (lf 1794235))) (node (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077023240) (lf 59930162520133)) (node (node (lf 7896026205551489900678) (lf 3457347) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1387137825643986964) (lf 125358956118106) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040714443) (lf 136905372803301)) (node (node (lf 86441664369572614550798358) (lf 3441009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 118761685827734) (lf 9372022478413690945710)) (node (node (lf 8412490009117514285188) (lf 12482723857) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5570601027) (lf 123709890928797) (lf 17249067199)))) (node (node (node (node (lf 172037) (lf 141303419248833) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 29138736029715) (lf 3309861) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 13208364209916567371846)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282405033) (lf 131956831289446) (lf 12282405033) (lf 12282405033)) (lf 132506252353741) (lf 62129722662957)) (node (node (lf 87046200935750735069642768) (lf 3375485) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9298023808193998979228) (lf 123709622395033) (lf 8892402629997261095088))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11342766217) (lf 117659019165736) (lf 11342766217) (lf 11342766217)) (lf 56629748359235) (lf 53332690051105)) (node (node (lf 117108525703317) (lf 3178801) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 119860189937736) (lf 62126769446957) (lf 62126769446957)) (lf 14027432139) (lf 57731273498697)) (node (node (lf 4093911069) (lf 3277149) (lf 4093911069) (lf 4093911069)) (lf 16711688345) (lf 51132995625029) (lf 139104396091597)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 140200686117023) (lf 12765561280206010400794) (lf 17249018073))) (node (node (node (lf 253959) (lf 3211535) (lf 253959) (lf 253959)) (node (lf 3288703019) (lf 119858847760436) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 84023517438318590189256710) (lf 3440955) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 136353669906516) (lf 3557187619) (lf 3557187619)) (lf 5302214727) (lf 62129453998121)) (node (node (lf 8117414157133615939732) (lf 3359079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834533905444192282) (lf 1761367) (lf 132507192058063)) (node (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (lf 12953575613) (lf 68725987057741) (lf 208915598770268))) (node (node (node (lf 1319057) (lf 3424537) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 125356540198966) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 13134568226422340206660)) (node (node (lf 18143619751945) (lf 3342661) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058197) (lf 136354072559706) (lf 12685058197) (lf 12685058197)) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (lf 68723839311917) (lf 119311441764553) (lf 62129722695761)) (node (node (lf 56627600613411) (lf 14630469649) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 9298167940976811344076) (lf 17114587327))))) (node (node (node (node (node (lf 548883) (lf 141304358969537) (lf 548883) (lf 548883)) (node (lf 56628003266595) (lf 1917073) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 1826911)) (node (node (lf 3422724115) (lf 3244315) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 17047142454) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 88520954929301) (lf 3424585) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 15705309280) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192781) (lf 136904835670185)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 123709622509721) (lf 13577312604388730732592))) (node (node (node (lf 1351813) (lf 9482761497348356702400) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 15704719384) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 140202833862815)) (node (node (lf 46732801155093) (lf 3375401) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688375) (lf 16644915320) (lf 16711688375) (lf 16711688375)) (lf 8855446076609772716176) (lf 13429734148748914294828)) (node (node (lf 123708011454623) (lf 3506557) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211759) (lf 9150593986187843141784) (lf 811059))) (node (node (node (lf 237585) (lf 3383707) (lf 237585) (lf 237585)) (node (lf 1342097980676988962) (lf 15704850472) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687883331) (lf 1585320401457250336)) (node (node (lf 7822230220957683957892) (lf 3473717) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 131954818023496) (lf 132504104607919) (lf 132504104607919)) (lf 14832771277) (lf 66527500755017)) (node (node (lf 85837127663781805736280084) (lf 3440993) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998272919339160) (lf 12544200348022960848916) (lf 9298226494919463764140)) (node (node (lf 11208532131) (lf 15435874309) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 53332555817045) (lf 2072795))) (node (node (node (lf 1433735) (lf 3490067) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 131953475846196) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 6913040483)) (node (node (lf 118209782161559) (lf 3375425) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 1540278906820018198) (lf 131407411994831)) (node (node (lf 99517413499043) (lf 1917063) (lf 99517413499043) (lf 99517413499043)) (lf 12953559201) (lf 123709890978005) (lf 1711436585126035516)))) (node (node (node (node (lf 1335431) (lf 141304224751857) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692867) (lf 53332690001999)) (node (node (lf 5570256915) (lf 3522847) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 117660227125306) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769480) (lf 129757943210148)) (node (node (lf 10268876937) (lf 3162443) (lf 10268876937) (lf 10268876937)) (node (lf 1396146124410372118) (lf 126459138850916) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 101553901350691461298487312) (lf 9150666052578913616040)) (node (node (lf 53328528793625) (lf 3424633) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138605) (lf 123709622493385) (lf 132507192107185))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 10920940892388331929636) (lf 17046896664) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125908377215173) (lf 140202699579551)) (node (node (lf 83418980840616371454885892) (lf 3506473) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 130857454854310)) (node (node (lf 837756402579759250) (lf 3424599) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953493657) (lf 138554572243056) (lf 12953493657) (lf 12953493657)) (lf 5704933395) (lf 132507057873069)) (node (node (lf 7084274890716363292816) (lf 10200743941) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11732417495893935505438) (lf 52233044189259) (lf 25233924200))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 17047027752) (lf 129204227498147) (lf 129204227498147)) (lf 118210990497987) (lf 123710025212065)) (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084346957107568115856) (lf 117661971955796) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906611405) (lf 62129454227529)) (node (node (lf 14832345243) (lf 3539297) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 121510330671253) (lf 1648379043718479918)) (node (node (lf 1351717) (lf 2080773) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 68725718605909) (lf 2089147))) (node (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023300) (lf 6913024035)) (node (node (lf 118209782210711) (lf 3506497) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538661834773) (lf 138552827412566) (lf 33538661834773) (lf 33538661834773)) (lf 14966989007) (lf 136904835915977)) (node (node (lf 4228112407) (lf 3309935) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 125906229469349) (lf 11274616849) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 121510733455517) (lf 1153060608667254972)))) (node (node (node (node (lf 1597603) (lf 141303956250849) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 105563317338136) (lf 127005875314855) (lf 127005875314855)) (lf 55531042021443) (lf 12913153249393756454942)) (node (node (lf 10403111059) (lf 3391779) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 50032947060803) (lf 1892455)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 138553766936676) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353743) (lf 1071986469458493610)) (node (node (lf 53330676293661) (lf 3539321) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 119311307448473) (lf 141303419314385))) (node (node (node (lf 1368199) (lf 3293443) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 105564391079976) (lf 11342766245) (lf 11342766245)) (lf 8412670172896167501956) (lf 9371950412022486253726)) (node (node (lf 99516339626131) (lf 3244331) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 17047224384) (lf 62126769446959) (lf 62126769446959)) (lf 6241755205) (lf 1908841)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 16711590041) (lf 17047715964) (lf 16711590041) (lf 16711590041)) (lf 6107586627) (lf 139104396091621)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 106115691372703) (lf 12765570287955625001034) (lf 25233924200))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 109963242962996) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023060679) (lf 141302345490593)) (node (node (lf 47832446984211) (lf 3522871) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827363070096) (lf 126458065109076) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5436465223) (lf 57731139051561)) (node (node (lf 12684861589) (lf 3424613) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051482) (lf 118761551593620) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 13422362631) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047702560) (lf 53332555767885) (lf 1144052859522465978))) (node (node (node (lf 401425) (lf 3277079) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 117659958689846) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077006856) (lf 59930162520101)) (node (node (lf 1253401) (lf 3490115) (lf 1253401) (lf 1253401)) (node (lf 11363464594523139899412) (lf 126458467762266) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972615) (lf 132506789388489)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (lf 35738221977645) (lf 999917878962077846) (lf 1974385)) (node (node (lf 8412526040113556504708) (lf 13422362641) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644342851) (lf 139103322218653) (lf 141304358887647)))) (node (node (node (node (lf 303109) (lf 9482770506747171700960) (lf 303109) (lf 303109)) (node (lf 6715398561535624495238) (lf 119856968712216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 46730922074131) (lf 3326245) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 120410282221763) (lf 13208364209916567371814)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282405017) (lf 136354877866086) (lf 12282405017) (lf 12282405017)) (lf 132506252353737) (lf 68727060930637)) (node (node (lf 87046201075363972919820304) (lf 3391869) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1564735) (lf 136904298930329) (lf 9445818464107209818288))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879653541) (lf 119858042454056) (lf 11879653541) (lf 11879653541)) (lf 47834058006599) (lf 53332689952801)) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 123158724870216) (lf 62126769446953) (lf 62126769446953)) (lf 13758980293) (lf 57731273498665)) (node (node (lf 6241394717) (lf 3318163) (lf 6241394717) (lf 6241394717)) (lf 16711491737) (lf 51132995624981) (lf 139104396091565)) (node (node (lf 3422871587) (lf 14362001413) (lf 3422871587) (lf 3422871587)) (lf 105015911309487) (lf 12765570287405265141786) (lf 16712016089))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 123157382692916) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 9445746397716005191840)) (node (node (lf 84023517546408279781031942) (lf 3522875) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187603) (lf 138552693194836) (lf 3557187603) (lf 3557187603)) (lf 6375989323) (lf 66527500509225)) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (lf 12819341499) (lf 47834326425623) (lf 132507192058031)) (node (node (lf 88253503491431971867082756) (lf 15033171975) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953575601) (lf 68725987057693) (lf 208915598770236))) (node (node (node (lf 1450129) (lf 3473689) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 126456051843126) (lf 15906218149) (lf 15906218149)) (lf 110514274869385) (lf 13134568226422340206628)) (node (node (lf 1261025489527685140) (lf 3162439) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12148056213) (lf 138553095848026) (lf 12148056213) (lf 12148056213)) (lf 1712209) (lf 128108474212521)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 136903762043093) (lf 62129722499121)) (node (node (lf 30239724216359) (lf 15033171985) (lf 30239724216359) (lf 30239724216359)) (lf 5570650179) (lf 8265136760400524181660) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548899) (lf 141304358904033) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 16643981329) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 10268893333) (lf 3457353) (lf 10268893333) (lf 10268893333)) (node (lf 11437260579116744491030) (lf 131956428636256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62128917192777) (lf 8855486620552901755048)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 136903762043081) (lf 132507192107241))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 131951596797976) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 46732801187861) (lf 3408169) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (lf 1053962173263995074) (lf 128108608413863)) (node (node (lf 120407060603027) (lf 3539285) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711606441) (lf 16913350780) (lf 16711606441) (lf 16711606441)) (lf 5839167571) (lf 132507057873125)) (node (node (lf 123705863938201) (lf 3539325) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 9150593986187708924056) (lf 679987))) (node (node (node (lf 368657) (lf 3178761) (lf 368657) (lf 368657)) (node (lf 96218878664867) (lf 131952670539816) (lf 96218878664867) (lf 96218878664867)) (lf 56630687948871) (lf 1585320401323032608)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 136352864600136) (lf 132503030833321) (lf 132503030833321)) (lf 15906513101) (lf 66527500754985)) (node (node (lf 10805813403) (lf 3473761) (lf 10805813403) (lf 10805813403)) (lf 1116998272785121432) (lf 1531274456545656852) (lf 1957999)) (node (node (lf 11476967587) (lf 1916933) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 53332555817037) (lf 2072763))) (node (node (node (lf 1695879) (lf 3178773) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 100615985488019) (lf 3408193) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 100949364644900102929465414) (lf 136905372803303)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 125905692565667) (lf 16107044871) (lf 125905692565667) (lf 125905692565667)) (lf 12953460897) (lf 123709890977997) (lf 17249050861)))) (node (node (node (node (lf 1597575) (lf 141304224751841) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530236715075) (lf 53332690001951)) (node (node (lf 82814444134824463330082835) (lf 3178785) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 119859250413626) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443753096) (lf 127558718357668)) (node (node (lf 7969714099905612644488) (lf 3260747) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973036613654) (lf 15705342052) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 114912858317001) (lf 16040960235)) (node (node (lf 53330676293663) (lf 3449251) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 136904298930389) (lf 132507192074449))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (node (lf 10920940888539839889416) (lf 98967321215016) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125908377247941) (lf 8265145767599913156766)) (node (node (lf 86321931657363) (lf 3522857) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 15705047104) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 3473751) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711688373) (lf 17047617648) (lf 16711688373) (lf 16711688373)) (lf 6107619411) (lf 139104127639781)) (node (node (lf 8265006124671624773776) (lf 11274616837) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 52233044189211) (lf 25233924200))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 100067638165556) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 47830836387863) (lf 3424567) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855234388183685070992) (lf 119860995244116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8707854109071898132676) (lf 62129454227497)) (node (node (lf 10805813397) (lf 3195235) (lf 10805813397) (lf 10805813397)) (lf 33539064487963) (lf 120960776315076) (lf 1648378493358686254)) (node (node (lf 29139809902627) (lf 2080901) (lf 29139809902627) (lf 29139809902627)) (lf 35738356162593) (lf 51133398294557) (lf 1925339))) (node (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 105565330604086) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 13060754226330580041762)) (node (node (lf 6715326495144419672198) (lf 3522881) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387141674136125476) (lf 17047404630) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040730831) (lf 136904835915945)) (node (node (lf 6375596055) (lf 3342703) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 122060287959238) (lf 8855513644349823500462)) (node (node (lf 125906229502117) (lf 12080021521) (lf 125906229502117) (lf 125906229502117)) (lf 4765294659) (lf 123709890928845) (lf 17249067247)))) (node (node (node (node (lf 873787397950718084) (lf 141303956250817) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 109961363914776) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 123710025195735)) (node (node (lf 84672462880915) (lf 3178789) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 15704997946) (lf 7449600047) (lf 7449600047)) (lf 50033081278531) (lf 61029808365639)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465886920854) (lf 17047519332) (lf 104465886920854) (lf 104465886920854)) (lf 123709085556937) (lf 1941613)) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697948) (lf 136903762026649) (lf 9445818464107210014928))) (node (node (node (lf 1630343) (lf 3326211) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 109962437656616) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 1843297)) (node (node (lf 117108525670547) (lf 3260715) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 116561655005256) (lf 35737416605737) (lf 35737416605737)) (lf 7315497029) (lf 62129454243941)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (lf 12953395353) (lf 6107586579) (lf 132507057823949)) (node (node (lf 3422855203) (lf 12885426181) (lf 3422855203) (lf 3422855203)) (lf 140200686117047) (lf 12765570287955625000986) (lf 141303956185305))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 116560312827956) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393151171) (lf 141302345474257)) (node (node (lf 47832447049751) (lf 3359035) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 15705210964) (lf 3691421747) (lf 3691421747)) (lf 6376005711) (lf 66528037642313)) (node (node (lf 14832345237) (lf 3457381) (lf 14832345237) (lf 14832345237)) (lf 11584834534455803985946) (lf 120960574849172) (lf 132507192090799)) (node (node (lf 55528357437477) (lf 14227767303) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047604256) (lf 68725987057749) (lf 2072701))) (node (node (node (lf 663569) (lf 3375385) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 119858981978166) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 59930430971973)) (node (node (lf 18143619768341) (lf 3178821) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387141674136010772) (lf 15705260122) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 16040714439) (lf 132506789388457)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 35738221977629) (lf 122060220711062) (lf 62129856946257)) (node (node (lf 1368103) (lf 14227767313) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 139103053717709) (lf 17114718431)))) (node (node (node (node (lf 565253) (lf 9482770506747171700928) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 123155503644696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681079912863791333380) (lf 140202833862871)) (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 17047175226) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 13208337187768711561254)) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711606453) (lf 138553901154406) (lf 16711606453) (lf 16711606453)) (lf 8265082710607389065360) (lf 68727060930605)) (node (node (lf 106113677910173) (lf 3416479) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244535) (lf 136903761928345) (lf 9445818464106941382832))) (node (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15637749925) (lf 123156577386536) (lf 15637749925) (lf 15637749925)) (lf 56630151028807) (lf 53332555735073)) (node (node (lf 117110136348821) (lf 3375413) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645491191824) (lf 125357748158536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14832738507) (lf 66528037642343)) (node (node (lf 4093878293) (lf 3342687) (lf 4093878293) (lf 4093878293)) (lf 864791196094234776) (lf 1531274456545771588) (lf 139104127590605)) (node (node (lf 6644097059) (lf 14630469637) (lf 6644097059) (lf 6644097059)) (lf 105015911309471) (lf 14832853147) (lf 140754200363224))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 125356405981236) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 9445746397716005126304)) (node (node (lf 87421443301523) (lf 3277117) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959873587) (lf 17047388244) (lf 3959873587) (lf 3959873587)) (lf 7449731147) (lf 132506789404901)) (node (node (lf 2214846491) (lf 3424615) (lf 2214846491) (lf 2214846491)) (lf 12819325099) (lf 52232641372183) (lf 140203907735759)) (node (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953575585) (lf 68725718556749) (lf 208915598639164))) (node (node (node (lf 1712273) (lf 3490073) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 15704965174) (lf 15906349229) (lf 15906349229)) (lf 119311039013063) (lf 13134550210374361710628)) (node (node (lf 1261021641035644936) (lf 3342663) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103366241058964) (lf 17047437402) (lf 103366241058964) (lf 103366241058964)) (lf 53331750412361) (lf 136905372803273)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 119311441764505) (lf 13577312605488510992464)) (node (node (lf 56628003282983) (lf 15301640209) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 9298167940976811344028) (lf 141304359002361))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33fe0ec8b8699fb1b5c67a883d907a1eb267dc4550dda161c2464cf9814a0bca67bc2010d3933d62838640919f263c467495f931e257a5edc1d905de2f0c5c4492997b61502422c4410a0e1584494884512821902420cccb108225e2679c9311296234a62ec92b133e25f248fcc5d123d2d7e2938441083615845af853e99e3065c3d88643107b20f44c64c499892335a677c20119db0af41184ceb81a2065c2b18ce9925221144a0864299cf065c3214ce5988e2622671c6dd0f653386068856299b333641784cdf857a1e0266ec5270a7d336e3a3869a99b3311c45f4cd78a4e15025a0c7a916821eca66ac2190d65334e10c86b091df065c61d4843908623ba668c0d1199f0b7c1854ccd8a0e1dfa665c5070f0933262e18556998f106433d4cc58a62209a661c0d119830e7c1854cbf8b86102c2ab4cbd84021a7a65dc52b0a5a2d6a465c8cb135221da65cc7470d5532de2b2846901fd32d600488a1105726644154cb3832a213e4278060996310dc2b24caf81a21592656c26704c20f62655c2d7061532a605082f097f302945fc4ca786ce0f52652c2d906ce0bba651c6f10d55328610a8316909b21340254c9f968a263264ec527193702942a04c998da2106c33d4829979e19ea413c829104d325e220856099271eb40528c93132532564d28c9397a21502648c3790fbd323e05282f092af106c33d89570a7d216e072885a991b2f0c33e4397932e24321cac397009a0e52645c4c709861a2a644c75d042e1ab262bc45d18ad17d626680530bea1d12643c1230b81321626484309907005422d86ab0d621d7410e4c8199022af42c18ab89903161c2cc8ae298e331c46408a370d9e2afa640c6db0d9a290263fc75d0f3d31f656586d5162d31c66388b1098f700e40814c7995de15f456f4c7785ae0b6463aca6d18e71f345424c71958a1b545234c6f98de2b0436a8a4298df1aec35e8a3698db15c423f857698d705dc0c183ea98d3166c3304c6788a61aaa632c7590d55318e30e865898c311542b94c5f8dd21ab262ec83b1286190a62dc98b0f59316660287ac920f25dc4834c578eb61aaa62ac7170d15314e216855898a32f144c54c4f83ee1ab2626c42d0aa9312e34587eb0a9d24b64c7892c98932d7c2b04c47935224a2622c2bd0465310e5c5895098831ad437386f3176f27145db89c291c3217c4b588e097ff2ffc4e64c3f88821a6a617c1ed0dee1c9c3464bf5803e006436b8c2e90c3007c00d8bf49073018441c8860987b0dbc1aa4c3b8a0e191261cc52f0c0e16da61bc91f133e250a61ac83d120930ce3d385429863100c2304c2f8a0e11d2616c73700a530ae11788af908622ba454c98f115130a65a187de976f007c00e8bb6984f10b43454c0f8e76303a5a1cb43118530965a189209847199434f4c21842a1ab260fc953114d307622a86aa98370a9c037483d907a251260cc6e70f7d305e47388c1933e230260ac6c50f65304e30b85709823240c4a9c99f12a5303e39e8052914b2d544524c0d932621fe4a5887e98171bfc3df4c0988aa15d2603c4290a9d239646589a911c9301641e898c9107265c4414c03931a263c4744c018e321adc5c34bff8f92271a5fec01f00362fe25fdc42f00a52fe6293854291570da43ef483f907e22aa5fbc7a9117e26a44bd47418e82014a5fac5d70a8d2fce3d98bf18fbe2fbe4c58bed933e26725f5c5c9107626743ef4be98b062f9e40c87be97cb15f43df4be38b0e1efa5e0c58317812f862bc8bc097532ea41174bdf8e8e1ab2464c84311912f762c18b9497b72f5448f4bd985e62f5e4608bd590762f4e4c587b097a321044924bcf8a86255e4ab897712452f361798bcb924a2f264a588c6978f240c5e2c99f123d2f0e5b788c49783187c2b84bbf8d362ef65c58988977726344c78972906720cc08e4bb98b921f7a5dbc6650cfd2ed6483897713212ece41488b10489228e4c388a291af211446b4bb1908a26243d94baf803a006c1794bad88aa2e725d4cba911552eae37087be921321044844ba9907e26443d94ba78b261efa5d2c4470ac2139434d4ba38a5e18442238560974315845cfc4370d612e762bd85729737202c2c0861f0cc12dde3d988b796ee2302419c887106622dc1224b998b062e5e3738b95902a1efa5c9c4550dda1ac25c8c2d906de0bba5c7c2d704020bcc34f8b8d917e2e2e4d4895a9713106c33f4b878cca19f25c2c42f0a960bfc1c7838d00a52e0e2be857097031a3c34684cb0e72014a5bfc68f0d1a132c2184b7b89ee2dea5bec76d09ee01ba5bdc2ab00dd2de64a98b77933e262a5bac0d701aa2d2a5b9c8d112c325dc4b04b71839a1a425b7c83f12ad2db6068830a96d7106c29f4b6984020c225b3c0d1014a158c2a08b5f96be24a25b2c83b11820bc25b1c83b123e15025b0c09f0a812d7e422891c96bb1a4434586fb03e1216e2c48572909f216c416c04b105a213a413c82700112d6e004804b104e265c4264b5986122d5e4c48b559352232a5a9c71916a30de43ee4b4f88aa15ba5a6c41b15792d2e103820916930024030882b1332216a5a3c85b00c12d163ed8b43907a26825a0c97b1352262259fc0e50ae52cf636587ae96771afc3d64b3983da1a3a59bcad50d7e2b6258ecb3716262c7435b8b2a966f2cdc58686bf16212cde35c86cb1635) (ReplayFast.packedGroup 6 0x65c1ec493584de07c2498c2df073e0804184891391ca0f4a487ca910b922a3a471c1d7170d0a6635e8d54802f26cc00b407d939e243a037c9c911c500c614c807c80430084018403f804200fa020c021008100ee038803a807b01c401e403b805200ea01ec0290079003e007806e801b0034037400b801601ba00bc9d3002d243e4f5801691c7279400b406580ca005a031c063002d00de01b8016806b00d400b406780ce005a019c033002d012e471804a8013238c004489d91c6227241ac93d106901864b58060906f25ac41b483192d620c247ac96b121d20be4c3882e9133261c44c4873930e21ca435c98710d5212e4c3884a8cdf266433748b3933222ca434c99910d122c64cb88b0913f265c44f486f932e21ba444c98f111123ce4cf897c8387267c0e1408f933e023a478c99f126d23664cf88d890cb26a443244e79352139a46ec9a9126905ce4788172912b23c446e488191e2220242fc94b10bd214e4a58852911b252c498440192ee10023d4c9850f51222e4c187a8911325fc3d4486592f61ea2431c9810f5119be4a7866e89cf244c273440191e6100242fc8f50801070e44a81c282e722340b94857911605ca0a2c8890289023e431808e90a72194047406190be0182025c85700952146428804a906f214c0254009906e002241ac835001120c64188008905f20bc0044c838d7e1ad43638a4703da1b145628b85885a1a3a013c02717092f6e36a8bda9887199462149578d76255a618c00f19052dd60158b74969700b45a54bbd806e35c25bec66517792dee35e8cfe8a4b00dc5be40db8056036a15fc075057d06660398198833b01cc0ce419b80e6066a055c01b015502b600d80ac83c300740f041dd803a07720efc01d03bd037601580dc841b00b4106420b805a082a107c02d041d11260178448889700bc225441f803e107a210c01f0841142603b85088077006401d450d80ee1432285c0770a1500f600c803c8153006c054407d80fa36ba03fc07f1ac9148e01b8c3088c7009c642445f806e117a230c03708c5010e01b8460806300c4021452180fe149228fc07f0a3d0b5603f8522818301fc290402380460302061c0230185031601180c4859f01f416742cd80fa0b32169c07d05a506b603e82d480f701ec0d6403f806200fa020c031008110d601b8b7a81df00cc07740f1806603c2079c03301e5087601a821c8863009c21842d180fa0b420d7c07b035d088601a8220844700d4111421f806a087a219c027086507d60138434804b00940fa41f3804a07ca0f8c02503e136260118d889aa712f46a94d699ad635a26d7c26d05a136b60cb83d4873701441cd4dab89d61aaa6d4c45d0d65369e3cc84ef0f4136963688c58933b26743d84da3846e12225cfc1f7173d230e4c788c2931b263c4c687b0933b26744c54da18a5e2b326cfc72b0e5a014a42cc85900c135ee2208d7a9b3b11cc23a83ef0841366e2ee83810fbd0a5e14b829506113666050838105e1365e0a082f090ab012c49e88549b2b14bc2b04d938f4619ea6c8c5c9159d363e16b80d1061a33cc2b34d8d97da24aa415c82b001123e64c388f89b170a2414383089b13024c0a480c49b0f10dc3554d858b921f6a6c1c0d114313606008809506c61f44129499d933e26743ee48e1840e19b434e43ad8e921d2c03088e1075935ee6bd869a9aff1c646bb4d7d8a5e2b3a6bdc7a30ac935e640d851d0f3d35de3c087dd12e32fb44b84d7588561a2a616c739185923f64cb88fc9ae7060c0c38b829a7f26844a285dd1a7e1f7a6b8c45f09d613dc3cd4d6f8bf217dc0294d6d89aa15825dec6b90f5e2ef434f4d6b8f961f4c54f4d6995fe1f345474d67952e0da45574b7f96fe009c3474d65898e147a4abc66512ad358e16f839f061135864cf852912fb25f43d44d5f88ce19025e3c53f178e11c2608cc1108e1306e01a8c1a85870b0c3b0879e96d72a9c5518aa10a522daa6aec5871815356e16c82d714d935662be85529aab07646aa8cfe9aaf199458c4c1f983e08ba42cc99710b135565e182ee9aa710142514c5d95f6164c55d4c438d36310c33d49698f5231742b04875932e25a206cc06101b2217c4b588749aa30b641774d4f90021efa5a2c2bd0f09255633d8b4512a9353635b867a9a971c6420d8d498fb6309429f4921931e24826a3c98f12a921ee4c7887a9a8b205c60c4d3d85ae34f46484d4388e62684482c98f120935062bd8b4e9a7f04ec3214d3d9342233c18548d591e2235269dc5071a73065c3234bb192c224ba4adcbb112b534de4ba88ea9a6b08443564d33915634c65f787ae9a5f1b843564d2d8a5e325a4bac97712e934ae36b8c518f5a314429f4d298dc6309a693c6f5184d2f260f686e50d1d24964928bc905e1349637a87a0860b0c14350485d90ba0182502ca051415348e0688d21888215925dfcbbf0f59347e36f868a921b265c4868498907b065c41e86429293252c4a44d1d884e1a2c35184089a3714bc6704c2998520bba68cc7170d19345e1b787de9a2b311c4a04bd597aa267241dc83b133a1f6a64fcb3d0e32327a65ec6651979344e3ef81d91a23269c46482ee9a1f327c3d74d0d86f2342e32187df1a132fb44a14d0785ae0bba66dc43719b5341604c8d00908321044a44a058f922812681c341017a0d12680c40b0aa9)) (q (ReplayFast.packedGroup 6 0x1ec45998ea71d5e28b47528eb5150a0ea41d58a0913d227343208db1165e1bcc5f28d1b15dd3ad61928ce715693ac667a8b2e9d4f29343028dbb1ba215f45f2856f0d6a1be437984371d613a267448b0a9b23175c6c8446f905a214447c846e9c7f1264488804b13a2002231cc36f05b20bc404c8e3f141227a44e68d170b86176c6ac85530aae2bbc2cb8593081628b4565809b00723a4c29884390c72381442a88b91aa2073c16c835506a63a9c7454b7797ae2ddc759cbd51a2d2dde1b782d905e202647028adf16ee2c5c71f8a09139a170c2ed898d0aae214446d842d10d60d543d88acb1d16020c4c9816702be02ac43f803902013ac64d98b2e9c533ac423984411c522c82758c6b50d1d3abe1948a85073e0cec55a46778f9e2ca2237ceaf168e13fc21e846f0ac211cc33b83f3084111be27f843d08dd3abe0b8860d168d3ab633286bd0cfd3aae2e18a0913d2273416c8d511c0a0bc40e78855013222e46ac85530aae2bbc2cb8593081628b4565809b00723a4c298843912763aac1ac863991b62414496846f0c721582755c1691d153aa65ea8d171b36170c2ed8bd706de2b7c5bb8b1705b2263446d8a0913d227346a88e0505e2073c4288855013221ac45c8557081610b43d88acb1316264436e89071d5202ac749803908e20fec1fc88f29d53020c1ac893b851e09122f1c5e3106e24ea71fc2d906de38fa753c05d048938fe6cd89a11336230c46b8e3e9d4b366c5a18d989d4726944a486429c1f176c7074ea1836a09741224e9f8f9e291274ec2c90f413a6e27f86449d3310b43494e97918e21fc07f4e95885a153a749cd511c0a3a460e78b5a9d1f14cc04385629d1b109c2a74e8b85b2381417888370106221c08e4e898bae345c4d08c051186248450489e9139a0b641b787b11aa2391c70282f112d62ccc0e681cf013e029458b8a2d1ba22bbc2938cdd1112102c1fa868f104e1be44268e87882e2b2a742c4eb0f2d39fe16c89a11336230c46b8e7f06a93a0e3e78b049d03162c70c4e7f85b2391c178809f02392d862968b609cfb25844314e7b89c61582208c85908222d1a73cc0a3020539de3748c1c88232134208882a9ceb11543594e618cd2199c415463f918e21fc5e888c5120e2dbc05280390836398463d863f08e939ce205868e9ce337ac22d8b7e9cdf07241284e4d86ce3932736c59f1ca139ae2938aee9cd32ad41cf8a849ccf21944a8867c910b2214443882f106e17542084c618b123182732c21908ba3902731c07100ea08ca730c41b0daa14fc72fc7a31711397614582950459396e1fa88f2882314ac208853e9cb314fc72bc40b0d21395619d8a249ca7161c6eb4e518df21efa727c59f1bad39360528dad182e0bc2725c5270ac539261b3818f07a9391e16c836d1c8b029c1784e4382f60faa720c00f001600d271fc2f1026a0d5271ec03904613826347868b038a382271dc7271c6938e639986909c6f00e423a4e358dbe1a325bbc1d90da62ddc6a84e3383b21a0242dc45510b538c63358e2f8cda2d22716c7510d5538ae3978b289ba3162c3df86e10de60ca419d8b211ba22cba702c2d91c0932ee0e781d519752f360528bcd193538a6370868e9c4f14ac29688269c4b0c2c5184e238a6e20ba4f0ca0113c2213a682c1d91a09388636e8abe9c3f00e470ec1970201386e49b893d145a0ca45424d0592a6230433f8d0505e5386607285709c2f14d44794e1583fe07ec5a44e139ba62cd2708c5c71c1f140c3204e0d839a1a32705c68f0d16382613e81f09c0f322c28f4e0586d6380e0ea82ee841f08cc11881b3041d380615e89369ba32a146e88ab49bff19046fecb230a0e2b0a6fdc993129219026fcc40b039a1a3a6fbc21d1beb00540e28b7e9a2b345467a4df3814a17142a04df189fe213a6f7c2bd07a537b627b845e9bd71b843554de9857a332a6f3c7350d15379621384089bc72bb43e18ae881ef03dc3214de1815620c44364ddf82322d6a6eec7c31489376e3e18a249bb3164c6ebc6ed0f7d375603b80730c89374e3e18b2891eb221c47a84989ba30d9c498c2bd1261243620f800911f5119e20f890d11ed112e1fd84d50a8214fc04f8467095e112a6e7c7c11b9b1f2459348ff8cca19a447f4dcb89be2d1a225c41f11ee23f4413866d089537263e18b049b8f06646e2c837112523fe01784db0896002447f4dc38f822bb26e0ca5b0c0e29626dfcad1159e181c5664dbd8a5e158a4a5c367129536ee5858aef0c0e2bfa6dcc2df061136de315862d001d36d627684f5091936ce1cf836907a536c62828501109d36be54b8aaf073e0d522b3c0d10acd35c601c82329acb2c2c2e48afe9aab2c5c3698a4c99ff0a9415481ca997b085c3594c858dd21aaa4f5c037006615ca4f2c18501e5274e58285c915ed261e4c38b22936728b45858a4d159626a6283803908e5267e58b8a4d164232f4542499999e60c324cbc429090d263e211848680f31b3c36c8b12804301e401049878e322c3a4c2ca7b12d6293a4c0ca1d01a229da487c90f13021f6a4c1c55502ae153a4c0c7dd06de29742e48a5a92ff345c3ed871914bd25f61b7871912d62d0c3ee497b806e00d4359455d8aba0c3249ac1c7126925de36c87ae92d707645c8494f8d6e290a487c90f0fb5252e16c81d905dd24f61cf83d2926f) (ReplayFast.packedGroup 6 0x1c643bf4f1389723b9e42a8ee69e23170c68b4f0f933623742da4895912a269a62cc6dd18b13c365e8888a9e170ad41e94f0983561972783cd590aaa17bc782c47b1dff100c2194efb8bca154a76ac65d0cc613b40604ecd9796150a75cc58315d139462cc8e509d57188430e8e409d53076411747418e7e1d02731ce6303b227fa745c16103393a1e017802b0ac9211e423803a9d0308cc1178287057d39fe2848e478096246a714c4fd0cc5386e2c28e189977252c5794b4f8b022d3a5bbc9650bba21342ed871d0fb517762ee8a0b86e61f7a4d9c2b90f0925961b888858e3e1f7207bc921125a252466b80f71c95073e0e78a6a8c7b0a2c14a82308c7709a43ee4639832e0f5a2afc2011b71125633681fb0d3911be2a7822b880a12f421941cf892a384c52681cf162e25ac46489a71a2e08a659487cf1ac9073e5268b7716660dbc58581cf118a22fc46388c91182241c46b8c4710fe25244d388e71a2e366c3ee85c31616175c56f8ed315961c5c1b787d7149a282c4e782d9045228b42cb8eb30a9e02cc05d840b084e10bc03e805303ce1a3435a86f30dc2208c5978b21079a141c115846d0c0a10dc220856f15dd08a62e18b0b0bae2b7c7698acb0bb60dbc5268a0913d2273416c8039045231e42af8dd1126e0e841d182b708dd157e2e18b0b0bae2b7c7698acb149a00e407a8ab50456205c31d8b2f02021b6c2af89b28453170c58585d715be3b4c5658eb3045202645978c7b102e065c55a422b9616175c56f87170bb6170c50489cd156a205c597871f106e215444988b9045628b42cb8eb30a9e3a540598427159601f428381b10c8a066402e8163048a0d4a115c2290b261edc565868b0db63b52114c54f1d2a3b5436d8aca839f29345bb8b33161608a456f85d71a2e26944a489a1119e0b641b78a4d191e28b47238b91039a28244f489cd039e18141158e81156a32ec40b8b2e8457248416c82f1013e391c50489e9139a14fc444840b07ea1a3c74986f91d0d073e4e68a4d1722073c2eb8d17134224847238a091c0a27a41b782d905e2027c44289a7108626944a488cf191e3bac751822b031e386c4cd88dd1342248415883cf082239fc26985290b6908ae55a88171dfe2cba114c965149a2ddc5998b91039a0dbc16c8ea9159614e450489e9139a2c2c31c8ab50452165c63c8a2d0c0e183c3068d99032e08ac2ed85031a2e3424323422b9db63a2c5a383a11d7108a65c881cd06de0b6417880991d522b2c5268a0913d227345858eb30aaa345c20589a1134e24144218e1b056208ac114847108ea138431e850307aa0e7c1d18a85168e3b6c1948a2c8c732ddc5998b91039a0dbc16c82f101323aa456585391616205c59785070db63b342cb8c79145a181c01c86391a2e26844828ed51c5118e616c8d99172207341b782f101323aa456586db0b86176c2ab8ed512062fb475586389d9b2c2c75985551a2e26844828ed5067628b24b2ca4d0fae3b3455a88230eea29345bb8b33172207341b782d905e23aa456585391c0a19c450489e9139a2c2c77d859718f228b46cc809b032e3a8c2ed88551d26259429884390ac224ac5f687250fb93a8e7518d169df702641b78a4d141227a44e68b0b1d66345c77589a5134e140c27f894910863bec3218e1b105a063c1588b469d9b2ddc5998817165e2ddc5998b91039a0dbc16c82f101323aa456586db1616141c29c8a0913d2273477585c30bb61774759859718f2155c5168ed5013624047498c471df93ace2e185529d531be45c24b779d662c2c76685c91d522dda740c52715de162c7408571150a031c660484b90962142781c64102ca191a282c505096e1dfa65dc1cf1976389c282888f1e05395e0e68e569e07191c0b281989e0314a429f4eff879a28b450489cd1b8a190c3208505106e224c0cc816306160c8c5424efd88723bba77dc1950282190a77cc42d1def15ec2a74ef58102036a76ac40b085a3b545654289851208c2030c061033507060e082449d073a0c6dd4ef397da23325a1cb431a2d3bc65a182f09ddf14c42b04eed8b923bae68b8d090c813ba63e78a029b6301dc6d84ee792ca1c92772cc4712013b8e391884c9dc314bc4794edf8a4e158276ec587169d250646e89409db732a4702882c9db30d9c6f74ed78c8a38440c6884e9dab141c71b4ed38b263a52768c4f109453b3e393868a9d9b175c7594ec78b963b1a6e2c6430c8205840cc85051b893b2e1b38dac9d93141c67a813d0c893b1e08a85b69d8b1b6c71b4ec3807211c20c0c181012d018603088929d83191425886429d7f086c3594ebd881638da75dc1490126008a75cc2d906ce36b41aa8eb791b2239a5abc7af16ae36e26cbc2d91b2d3ad63718c1c9b2f0db46cb4ca985b20db46544e4d85b2393224ac49514d53abe1b887dd04be0d4a753c4ff087a11ca752c72311c53a26063857096b31b1c1008b590f5d37461b48dac90cf1f3c53144959c2619dc526836f1aca345c4cd88d705b23a9457f8355022a04647448adf134a252446e89a1180a241446788c31616354470282f112d6073c58b87b116663a9c24a8eb5150a03dc1854495941227a44e68a2d01563744433886d15de209c41b852f092a16d2752ca4d1d122b7c6b28d17134a25244d08c05125a24144618aff16160b64702896b162e))) (q (q (ReplayFast.packedGroup 6 0x29417b4e7b89ca39ea82fc1e905fd417636d8c458072311282dc5cd20b3029482bcc91184a3ee282ac5cd1e01414e1b487dc89af135c272877ea0a30af41ec504f911e066a5bcc6d108362de2619c0a51865413613283d296f31eb45bc867ea097062c1ea4fa59f4a1eb2723ce470a15255638c8954a093311c7f750479f960f52822c9a30fb5410e47988cd16d9410621b8e2ca07f361c2b0503d88161a2a62ac40b18aa1f6a81dc0bd0aa540e61b48a6ca06f0b2c3cc4c8d8daa0764646894a8abb1e9c2ae503582ae118c00980c287130e241c58052a06720e44b750318fb61f7c38e8373109940be1998335007d40b62be854ea05713340ac80529c4714d471150298eb6187427d50278fda40962ab868905fd408e28e858d0cb14086375901f84261ab2663c721198d27c670786410c8613fc09d884e802f27c4006800b001e005a80ec2cb0f41406e28e881b0cc5406600f801d0d01405e35686ab089e086401b4cd78cea3d3261bc0a7202630dc66b4f8b85ae3e2a80ac2d70611404e0ca85d90c8540468068309061608040688a22a01f28bc5308a4f14ca294c4988a50a01b2b9c2af8a8ca017120c2314829883620a2777c2bb109d27261f78eee872727241c94eab93923aaa79ac9c91e691d064e487409ecb27247b2468593921a12732c9c91cc939064e48e4080cb272403240639392018a019c9c90065019e4e48066806b272401a49eb939227aa01bc9c9006d25ee4e4897a9adf27246b74c2d939230b26cfc9c91b3d17d64e485f4981f27246074b8193922e025aec9c916b9014e4e48052a013132c2195007931a23a2137cc05167509461378250a00b106c6285003829e0faa79dc4d71e75400617f833303e51f961bc87e491c719940eb88e31cba40027ffc56509c2158a471cb8711c63ffa800ce15168e08b4132882c9cbb07fc72e869c83af075c7ffc1d116b53ff606880fc9ff71bfc7f94ff98b32375a5e7c0a5179d3fde3808b9496872d0c5c84fc3807238dc7e1847098431bac6104bcf8daa106c5e78ecc9feb203c7f9c5990f7d3fc62208fef8a5e3fb6303856082e7045c1d181729fd70adc0eb822c9fb700e47ed4fe986ce0b6414c4fe781da0c5a7f2c38101420bda7f1c5cd18a13b360ec8ecd0f4a2e227f0c40f0cce19fa7efc5150f2d3f760cb80fc9fb710ec2384fd98bae3a6c3d38c9a9faf34246484fd58a5e181c2b14fd38bae337214ec29d05a13f4603d86609f9f0af41bc8d769f9b0af41e987dd1f972fb44734fc9834a196a149c293050e0f4a7e3ccf30ac93f16171852d11e53f0e26a850c9f8310345ad4fbf81a2392a7dec5cd0fbd3eee4068c189f7314a42e685409f6f0af4701c5070f050dd61ba8e029f6b09841e94fb384ba2d6a0bdc10f02f615c27d8c57f0aa93ebe37586ac9f5b22640ef4fab91ce2fb46484fa985ae0e9c06b830a9d2307547484e4586ee39127d3c7b118060f527d2cce5192d329e1cf8ca69f4726246238991120e110464b846d0c0a13f432c4fa1882a20ba7cec60719c13a6e1bc80a50bae3e72306c60d1d3532de05285271eb20bc445f88c7188e21fc65b4f9f8e020cfa492c0a5124a32727cec2f111863e6e4d08c908c7f029431f4f998b0615c27cbc0ff11960c326c7c2010882363a766c1d90daa3b327cacef10fb93e4e1b28f918b861f7a7c7c083023522161bf88849f1b1ec467285649f1719944b44f898bbe1f6a4e7c1f9048927264e489ce87b70f6c17f4f8791aa0c327c1c5291f053e1606b856291bf2d541864383906e237c1c14f83814a3d0a4e4c7c9139139261d18e489b17362c3c14f8187ae04ec1e94f7f856a0a5c3c04f7d8c0e33d2339cbed0ce61f6a7bdc7511ced19ce5e288f30ce614fa7bcc6ab1eef1ac43ae821c9eeb199c33488268c7f076431f82f29d9b106c5c482f30f463b327b9c2bd04593dc678b80fe9d2f3a5c179493d857a24f266cc527014a33646704f6f83b21b3c15e8f4f11d20f4a422c52710893db60cb8f6b86f2191c68487e49ed3107420a8b5a96cf21944cd41af8a4e2d9a0bdc17b035d3d9e2bc85529ecb1ccc39880529ec70804335830d01aa20ba3a2c04f009a1d127b0c36505fd2ec62b28bb10d3d0f3e10080d108821b2401c8caf125e24cc41f888111aa08c408083cf061d3d7e222844716910e4e1c8839300a53d7646a87a89be714a46f94f5b8e4e1e5a7acc527014a24942a14f578a5e22227aac0d114592d965b288cc875b0b5c35b866516f60a64100895106f22e2c5aa869d061a0c240b683ac9ea70da44984bbb97761eba7a8c1ed0d1939fe15e86d90f0512c63ee87db06fa0dec2588e7e9e9f351c461867d1e9b1e941774f4b82f601ea7a4c66905b6222279ec02f1e793d1e2be856e9e7b20b479e4f458af2153a7a1c36f0b9a3d061788bcb0a813cfe0be80ee9e7b138479dc171168d3ce6185829306193cde29884390ac92fee04d82dd05e11a162a9855502b22fea267c6850d0e133a79ac00d001e00ca799c7510d59318e28a8c629e6315cc797c4f50a453cb636387ae9e572f0c7564f29885e347a4fac07700e211d44fa4f278aae2b5a792c5290b6d3c8e04880229e430b243ce48b7814a1ec445b82f09e3f1b2c5204f1d8372077a78dc6d70f5934660e68d1885230a445a34f1982023c5e44089329e2b) (ReplayFast.packedGroup 6 0x20963fe87c11049461605e8fb097772eec66551838f9229fa8c0c6e50d59377e08a8ddea2ff0a9c10e4db78c5a36da8becbc50a7d36de3158db680c3058c030517b8dc6439289fc7fd22c60c5c8a6913ea2f318b431587fb0fee25ec65ec21b062e437c2b68cbc862b0c543595177912a0d528bac57b21c945ce441811aa2e315ec86b516f8aaa260c011516d8b86153a8b5cbef20a545a67f390df078a1fe48a186b2a2cf1b443da51118ed644427d7c7591f5d45960528a871ce22aca8b1c0ed2259437e7f3831721be44b48ad80329fcf0f1c7f3516186f20f528afc6e50d61457607683b5062d456e22d86b2931f198c30e80c089db35042bd84ed131d4566005800f00f93ed67da82b7046539e60c88e78a2af1d9c3b28f34a2ab1d6c3ae8f34a2a71e7c3cb8279059945463e48aaea29f2264428514d8c5a03b43548576a2971f2458251498f922bda8a3c75910121ff28a2c2bd1aed450e22d845d001600da6d4c219001a1dac6d451418aee11744bd513f843639942bb40dd8102037289ec5c91a152fae1b48dd117d6239a89dc053085e153a89cc04f029e44e20a8c399009e05440ac91398182196a89bcbed1b09303601c87b5181a03fa89ac881134d44ce01c8ba898cf1ab410d8c66a26313ac22f512f97de22aa896c76b0eda3cd2895c40b12a9227e0d9828d04ba227a167c29b059d44a62e685baa24f0e3c1c68052913f083444f81de982f0f4c60b82ee9e97198c7a58658a24b164c37f8d4ea247078c3475121857a18e288fc94b0cca2fda6f6c6ad1bda1ac288ec1e90d2143f61cf90fc849f093c00647958d661ab4371845e870f1e5432e4385870e0e14029511b8dc6319a681cd0305fd44662208968a09b09ac8264fb584ce3ed288bd11714821b1c58651178d721b4c521502b962a1b4c5254a05940a40aa817ca05205d0e4e50283929d5728147554741940a1d027b2ca051ec91a1650286849ccb2814732400d940a0032005ca050015003e502800e9adf28146b74c2d940a30b26cfca051b3d17d650285f4981f28146074027940a009a292ca050a492e065028b80807f281401f4041940a010221aca050869014e5028052a22b09ac1c151138dd21d6c888c4530d5d443e3ac8c5f0d56114c60d510d8cca1ae433d510b8e4e1c522fdc64b0bf5442650285ed0bd6014a883c27d05fd44165028d6f0e85440e5c58b5521c61e94186510194f2080458150ff8cba198426280c0a1fb2ecc3d74389940a0e2287dcfcb20a543e650286ed091212142cf803ea1ef1ec487ac39f176543ce3028cf4a1e325c43bf50cda19a3742877c57121db02440774c1f983e3ab2875c43f09fe11ca874c2a90439439e50285ef0be6014a434c86910e14396502842d1d2a1a2c3478983099a09f402950e384021b2434f50e189e2101c25050df81d60c5a078c06900da117c00980f0a053117428a9028820b041486ec14f00f5436e36f86aca1b31b8c35650d788a215ba7c0c2af1f01227e44f88969ac30b7c6b050d58402081c0ee437b86f60aec1e950d3835619827c7c8b110992ece4ca884313122d544c588d917da0da416f88ab20a625946dc835506a612e409b884d052606ec5d9416b8b7616d40b58f8ea1a31c0c3d050cf81d2018a866cfcb1155432e0608658a193073c52850c784da0b32862ca050ca606a46cf879ca187160c2b750c184361ab2621c41b08821aec62150bf94a20b7c52750bd8c0e190285dc6650bae1c6485cc527216f2d9c3ed4985930a28c2807ca5314a20da480750b595321c6454950b394a6293c5078a5121630e7c6e84f35940a002c79a50af8cca42ba6a6c6651a9942be34d86bd0d6e291a856cd9115a2173457850ab81c615c248fc197123e326a7eec0a51fb942a64a58c171db1429e1dd83c315660d9c54e4b6596ca2db2819c2a91b6d408607685709c8329bc74d8a109b6f28147204017940a18b46db800d0016005c01a8033062d3d0e6c887da88971e8c2254e718a523d0a66cc2d719b117fe3708e708bf717ec02785fe9b8b37546e24f838d9a40ca766c6d51d9918fe36a863e83af00740eb4f5f805e3d7a7a1c2d91e8538560168e149e530b647c14e719d6a39c24f0c9c513c123fe39b8f2887ff0ffc47f4f3b8dba35c2752c6bd1d4939be3ae902084bf01dc79d41c184be0702128c2a11cdd071e0e382509e7f025479f50a59a9629c2633cc6712f72814005800f001a25ea60dca05183539060068e40a147220449350a197aa324284fc42d0aad427616f830ca1370de468350998b9222aa659c18f1965425e5e28cdca12b026c17950938022008a07bc9a101ee2692848c36f1f29423e1b4893c9a230de4688508d86de1f72131c26704c608b2845cf8712c542261b49053210f3f2c49e508583b238cc5e18d509b272f144a98d92a10700440624ccf873e333a1d6c7190759420638c87da9b27364c29f507f85ae0c32819c41b0bae255265ad0330e9d082e65a820a98bf1d6462f48a5861a2294117507d85ae2db283dc013004541e637386aaa0ef099413583d8a0eb212401d50738cca1a72838c1c503e52dc638b8b70a0df04f41ea506d86f20b5c178483b907624aa835c37d20d317843ef50678bbe105c29f4eef856a3bba832c61f0cb524fe339841e8c2b20e449f8614a0c70dec38f899ca0c3)) (q (ReplayFast.packedGroup 6 0xe0a957c9c313fe2c445498aab21fa29ea901d1d90fb61f7c85a871906d22ac2840cb1b161a480c84052ad8ec24aae1dc87fca55311045b9d23916e6438a953c5d715a94a9654592651b7229ca14cc2df06de0a6279ac7611e690c0e34f830310c947468e88b26a547252c51c52a180d601b43af83c90ff94a7e8e891d4a4e3476c3ee526b809a49aa839c3b924e103860708032850f25844ba874b20e60a1c3c04dc59b8a392a781c74b0eee3c0c5a3419b82c2066a111c2a10392088a94ecce115094a462e19290a537284c50a88ab14554a662f385170cb14a5e3e38a9ea52b1f44594529392c2267a2a8cc910b861542948c5952075462e713918b104d19fe33f8bc31a0d390e0c38e42a18b0b143ab90c4875f23541874385870a0ebc1f540c38022030a039c07700e6191a947c07700e227e4220847294171784505528d987e2ba2945ca9511562ab28ddc24d23754a26039807507ad135626a869a9f273e4c32f5287897219ea837c9951086262c5f6837d20de1f7a834c02f005a1a7a1c0c38120d14a1620e87210cf531a60ca864682eb06ac634414782ea051c03d52838a3a160432c528185ae23ca0b3c0c70201021e16f91cb1982059c0438b4aa4ff291453f8cf7163149f62f085df109945161b49144a4f719ac34d4b7191822fb48468b7117210c1622083051af549de16f8b58a4d702fc9354f139072246c93b414182823c4a93cc36f05b20d4a7b1c66d1ec50a260ff8288a4ef11c423984af0a1949d654b836f14c549ce9398ac89b1b36346485273956e175c55e52718ec20b14156526f8ebe1e72936c75f0ff949ae8848556a3d3179c8f448bb8a9e155c05e85a4857f216445d82bea4d305dc87f526795a2141c55b52659472080453951a9a3521a82931c369153d49865b99238a4bf291c5968b11153229940ec8b42a4bb2a2451b8ac114e248e4550463f8c7e29a2915c815245518fe5648add14962c54584863f145547468e88b049c67298c7198a44a4b7149c5e74387870e196a92cc98b17da495e6b387dca4ab295c0ec8a38a4a73efc50a523d94ca2bac56c923d150206bc51351f58ec220248fa52518496072a927cb21149a2b2c5778a85156a0f3c51651f7a3ee292a926c2d714fd48f691e8ad8a0a32c8c55790511489491e9238b34a10b2c5c54f8b35165e29348428a6aa4972bbc5908a4d15962a145168201007203447cb5249955e29fc58c89311489491e54f8b21165e293455a8f531509421638c9084a48b2c345218aad12962982795c1d91e56252a921c7192111363e6c78a64a48329fc91fc39f155d480e9018ad4a47b2cb42eb8b06a407480c58f523b8fbe2cd291cc2011ac548de3ef91db14a23244543521fa3b6487c52852358b2240ea919c4f500852ed63d68bb51c6d025604a8032a46339a454f522f953a2a442eb8a8a9cd739ac56f522b8c3648ac2e0522d8ca60faa915c1750cbd48a61a9922782d20472912cae719c2288a8d2ca271502469465742658f0609943bf5223943228e47008aa292770d6449d8354a44312e4749521f86f22a1a90ec7530ff9486e5d789b0a4332a3453a8aa5073e403290bca71192e29f25d9c9f713762a2c56c8a73154648145d95215964e2ba45828fd315ad484e56a8acd192e2ada801c155200548466ea89fc916f22dc528520f919e236a906d14f03b9482e558839f150148169028a72a36f46dc5205209841203547af5207812200ca902c39f1545480e2eb8b02a4032a6468b8a64825704ac03151ffa11a29728fec1e5039609c417f51fb834a406a8fcc36f06b127ae2b9809113d542fe6ad90bea3ef076453451f5858a1e728f9ccf5154147c637986ff086547be0c18f34a017152480551eda01e29a28f5cb0b15be29ac55a891f145947a62f48052a3cf2b742938aeca3cb055c0ac82fea3c7298c68b8a96a3c32a340688a1287c30f7c1f08660a3bf0da455151dd82fe025c03151db86de0da452951d9952622ac555406f801e003403751d793162fb48eacd670fbd474e1c482fe875b0eb459751d18bae2b5a202c4bd080a10c2806ca75201a28ea8e7d12705fd473605a8096a3970b641b38354a39301b41e451c58af247128e3c627001e002c4f551c58ae215bc79a80eb08ae00da8e1c47b237d470654c909114c946fe201845e9edf359c8de412d86f23dba037c00b00dd024e049812ca37b261c3ee4399809e01441cc51bb83ca0a026c7cb1b148e2b145408a271b1e2baa8dcc56908bd46de15e8aaaa36b261c59348b795362a2c45b8a12a3671f2c5944149a0a62ad2096c149025946c60e78a9e987b0b6461e508586de42128d7ca99156229945838e4d144d44068808a3ea34f469c5774483890611ec2b751a1a3422b4a8d6c7cb0ced46ae0ec8a44875b28244f48a4d162e2c8453583ad150946a62208ac2a34f2c2c5658adf1642175c42251a5963611045624d579aae2c3a8d1caef16163f4c56f51a18bae2c028cfc67b161d46762eb8aa8a337130c2184c658dce3192869c81b21a5256e35c895b20e546661d483ab168d465e0c6864302de04028cac7cf15fd464e310861d22b300348ac519189861324331518f99ba14fc2948ae098d31474634518d8b1a45ea8c5c2e710c945b6205916c97771b5c15e8bbaa31315bc2b8845d01c63cd28c3c57f2075) (q (ReplayFast.packedGroup 6 0x4c4c5765161861623948b05397a1161e9c1e74dd196da23946e85395955a28545528aa1146a422c53752a9a5522c7a922d24515294d462c99350974f1be45d35393a11611043d18cae93531b0c4d4508b88820804068908b21c5407e3b3901ea723117c279538f96fe382c0f8805108614e3640787bea4a7494c551538b8e2e1a2c8da5389953236e4540400d9912003261acc3519e94e1e7359378a70b13d427c86aaa7072cbc58b86cd15950a7e14f829b0d594e0632786510f7d0a9615082a50d594dfe5778a6b150a41f4516537d88ba430a9bdc4770cb50e6e027839a886b2ad46f78a4c806f13cc60d84350d5900d601a80370d614de656f8acb14d629345168bcf162d13ce35890330d5513c627984f10d554dde35684f70d614dd62758660a6e71b0c66f52e796422cbc55a8a8514d629341bc82bd0402244a929caa524a629ba637cc6f157e4b9c586525b95da2b7458a8ac914d2292c92d8a2aa6e30054705438595be2bbc5428a6b19b228b2160c2c107094dbe2ce833d0e0e1efa9b6c8bf1a0d4dae9b3868b0982014a9b4c2d7191d4d9e347827d0d154d9616b8ef0a6c707bc17f520192fe48029b0cb2f26bf1c6458b535d938e278c501884ea6b7270c4ef89ff109d4b5e96b869e8e8713343a15311a6222a7a9acca91155229e491c8a3ea6af2a745598a4b24722a0a3d0c7a10f2e0a7c166463f95ba28ac31f8a69162a292c56487a7179d47468e887dea26744cc5355355985a1a2a16ac48d0916130c16a52bba5762a62987caab14f648e45204e4d953e48c456f8e4d161542068408b1e995732ac52b52eba61e2c6c52186db158144ce16b92ea82cf059c2bb46278c4e18a40069132a6a7161c9a8c7050f7d3bc677887de9e1b3c3464d534f8f7e472619d85a09f432484444853f05c60b847d05051955e47248284c498a4e312206fc0b101be025a9a6c7371ae94d2e027804d0e854d2629385d719d54d1e02681ef1701380e3608e02a68b0de470043d7874a0ad41eb4bcb86f21a34345840b039a3f4c5e58d06a4f7111493d49a9888226a29a1cac30d9229129a0c6f31d9d4cfe16b8888a67b17640c9c1930c8531a6634882c9fbb3f7478b8e4aa6770ad43c0533985ae2d9a904c8cf125a3ea480a830b2412158262ac5d7178a2fb462a8fd2933303444cc533785be29e299ac7c510454cce6708cf319854cc616f92cf19c14aa69548aeca33b414c8ce87da9c5738ac58b532f991e28b2996cc8f14414cae3cf807f80fe1e6294ed29d1459378668382f103a63782994c36705b2323c4a58a0ca64f1bfc2cf8d4ea64b131c16a45318a6211144b451c7814e17642a049f1803a27c2818c96520610c16362830496cb0b5c5b251338c52471a65ec3c5197944a636e91329f671db48604d7f8a5244a2471c6bd11c527c616f8fb2896337544f8407780ee12c2225c02f0895307e35e8c1e93e71adc6bf42878d6e0a1a15fc9b513e501d603a82be997b1db465e4c0d8dba303289cc1572271005e3158016a20708048814c378bb230da7edc6c91fb508163368204a18b195486244ed88a213b285ec5c52179443e374910ea1230b648484cc185ae33028fcc2d923f1386e30f8e1aa20b13348824e6584363992956c809255946e627a91b8a327187c8c950358a9a40d2502c27f14094c8e416884d168e0814413532185b2175c5b38d168a0b141420f531f8c1e063c32142058e96081434e531d8e922d1a98dc08312754c665b39236a44b489453e5317959a2a8c50c8cc314e539365168a6b1c9a2ad296dd2db14d54c563d08da70a3d4b969728a58a6273b2c472907c9b07360c5665311956a2c2c5169231150a29349688dd0a5db4bb456f530fa61e1b243608a46a61f2b143618a36a5db2ad45358b35153e2c2c9768a2c998b14cc6624b65814a2d92986c1e916fd4c2e6d88646a61348145688acd154629cc50c8dd1260f23946614fb3a0a6266c46b8369073e45dc1a980831f65330e16f8cc2a60b200c3df53038f922c62980c7c915d14bfe3e48ad6971b2c6c5328a81148e19944b586bd171a33da97ecad314ae2b644be8a38a5f7269c42190b0a5f32a8c9028dd0a5ef3a6c50952f5865e0ce48d84f839f061e8c6a552f3867a28b2975cab525d629aa978c0c71a794bbe46792b8a5db0b6474d52eb9d3628b2974c66508364b8a973c6c914814b965468acd15c62a947268a1aa35f46bc56c52e39e1a14fa970c2d914c5244e48990149cfb39f461f4087873e021a96fc0a5171d4b7638c8298a5b72b7c577892514594af646792bca5b317942c7854ea5af080452252b1a5622a5a96ac41b15954b4e13a827705fd49869308cf6a1e343c43ed52d191ca48e21d7ccaf01a20ebc49952cf911a222a966c1c500692f6e16c836717b54b2e02181832593004c07752a9953a2b245258ab325522a0a963c0d106194b161cf8e4ca173175c85c517785be0da4829839f22ed35fe15a874b1afd4b0e0f78690906720cc54b52c189e6128a95fc7b513122d5495ed2b9152d4aee58d8ab1150248e452352b996322abc53f923914894ade5748b6d144947265828197144920ce1cf8a7e850b01ac8e4415f87a60f54142815f10654ad65398a4f19362842943c4b5250d4ace52f866514c14ac66b392488edf01ac034876e84e709cc12a49f393e6) (ReplayFast.packedGroup 6 0x992836c201087e1d243504025956a29ac542906d1669008e0278051004600440125233a46643b2a21c18521d950a63e38b2f156a2c2c5358a85153e48c466088e5285145be8b787ff1ba551062e1902c9e6315f4798516f8afa4d445f2833d0df61bbc1998327012245bc798cf31170545be2be916f246701ac0c285231e8d45be87680ef0aa6004c2fb8432812315548b7809100262e0c91985729eaf3d5c57f4da58f8e2cd2619cb17186636945994e5fa35a2bfa619c46515be2c5c1748d4718662ad419c8a4d0676076463e8e5f26f150fe38c932f8f862cd2619d29708ca4b5456f8b171186351c619833d149a076463e8f4d171130ce4618921145a30cc997529786f20d9c94b8b34a87b257c49688cf169550ee7f88afea8734ec4029543783ee41faa1aca851642080483f54339202311c7f854318b1e4e32a17c68503de014aa16d333150950ae0e28deca8532ad41b38ecb25e610d27a7c1d90d9e1c647a74e739186248456f9369191e029454287a705b20bdc54f81cd0fa62bfc6f98b0b0b320c9c52681d9162e1be49c68b350b9a39cc2a24f558a72165c7aa8c78a84f10ec21f8b48a84b0b5c4a8895916aa22bc464907f045e03e41795423902e302a0c9c5cb032550861f78448a78742b457e8b090b8a2b727bacf750e49232e83e88cb2785507e59187c9165d507623c843108be152c7b3497b8b82321c093897b042e00d2a0dc4f1094550662278425091135d602987411ae92cf659e8b328c67175c59a462f8c5e1f2c31954178a52149c570450f88a6143c244518f934224848c754158f921dbaa09c2b1074218e284ac2dd21295046371868aa6cb13bc27c86609c9b021409f8b5a8d0b1a142c9842d13051a1605f804d15960cd4516832f156a393418f8a850d0a0bfc19981e9149a00e42a985c31ade439c884814d1616065c4c184270d0e1a2403e87bf012e208c063810110ee21ec4a286430c8e18146dd84fd0ade03a421b9103164245548a1930b853e1e6a342ce4d017e01343424e4d9c9a409e18f8a849c9b46b47264e9b820221dc5aa8cc31ad139362c78b0b0a7231e42be832f156a0cd451680bf009e2bfc6dd852f281a33ac59a85c307261eec8134e458c6e2bbc6dd8844995b14a457f43d7864e0ce41eb87d324622ad41998a6b150a2b7c19e8a2d153e0d9c5b28cad15dd0f5e1998a6b15be0c9c542833d145a029419c8ab515fe0f5c585938d166a0de42e6936487af2b7c29483d70f7d32b65358a8505ae2ad45168adf0fa62a7c1b38c8f117e2d5466080c7182639321ebca6b05ae2ad45168adf13d2273431b81971d3617146f98b3523d62f344938bc5101a182c464884312862cbc72283d7195a4c2a5a5c6c11695503631b855b15fe36eca06540f956a18dc2ad87c70fa635a459a8dbb0a5e50362e48ceaa8172ad431b855b0fa62b7c7358aff1b7650262e28ceaa80f02646b480fd1e2e3f527d5c379057a3eac1e9540586f217344925403988e1ac421b8caea8032a3c8468a5a9f3b14bc7ce53ff9536424453353fd82c6058418552d595be4b5458b53fb83b22c3a9fcd14514894fde3e48a96a7eb1b947a853f38d8a2a829f8c2b310b135b626b8d6d0efd3e2638e8f8880ef01dc5a24c4f989e0c229f7c9bb13ee2a2c5398b3721f94fb68ed8a50a5ef2a4497b8a509a93352498452fda5fa2a2a9f5cadd151629cc56c8a3906d2423c7e587e0801f003c9c84307873e0c1a7e3cacd151629cc6c18fc7262d4bee97d88aaa7d323648e553e78e721e6a9f2cadd15b2327c56953e38dbe1aaa655ccab14e5151e2058546a7c32c7c68b8a60a6b34d64581527d92ca49f4818521d901248729d5c1c904393c7e34593670e852b1e428884d105e2b1c06a8f388d2707b43494b2b842a4602563c859104e03547ff4a498dae1b6451b484f832e285a369c417109d01e603c8b2b0da62c4203cc0791e3e2922366c6cd16562c443688ac48d9b4eac3668ac6969b2b445a68b00a7571b2c9d553df91562aba7c2c2df0ce5183e3078f84a7bb1b84279508786d2421a06cc02b01b14f6e377901ea7b3414c54553d78d8a2b0a9eacb030d8a2af29e9d3af15824f463688b0ca6132a2c9848adca79f1afc58c53a18de24e82933d26715b14f369da8ac10dae2c6a888d1170f5d398e10a911093df086c62f49ed93de398c4f6530fa61e2a4a9e5c7af1316254c88692af16291b4e3698a46a793292c38c8a46a78f2c445808a21236e24dc5555107940a441a891c6fd22454f163719366a787065c7fe418d831a36c223ec47d04814f0625a84af0c81102622784089c7307bc71c53bf8e2e3d42500cb1b152a280453e45318cd614c2913d22706b14ef63d38354a777381c3cd53b9862e07dc61153b792ca3f2c1bd4f098b223c229dac6bf0d8a2b125a5c44101a232bc79b8d7b0f461e9c29987490d3e2db41d38b4a82cf10dc2358166a767170c8ea53b183ce1a329d7c6b90d8a2afa9d6d12726c528064e28a01155a43dc58f53ab8dae2afa366c6cd162537c68298aaa8a07140c6f853a9954229c449e8a36a3ff47fc54853a78da21b4c51b53a5842646029d1c44f09094e8610986aea73f06541ea50a99566292c58a8a9d215229a29cec97d14694e6e1bc9364a733351c6005307a60e42c2989ca9d15662c245418a2b14d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2c7aa81970072040443b8b551986501c17f41f38a0615f42c986e7054e002c39d80151ef207cc22c805104fa147ca24875116511cf69318ab48e7737b483881c504ea09f45de8f7885f71eec2818593054e002c373832f05f61cf439d90090f4300542018f788e771cec02892d326291cf666485028e771e842619315053e0b32339c00b0dce0cbc7dd880d0b2619cc1c882fb0fd20e4c3d084c30aad19ce40687ed0e7a303c39d80bf0aae400400a84328a070a9c281867303021f143e18ad70b8a2bda339c7cb0f824f0a281c2a70a061f2c6e493c28a070a9c6e48180875f0ebc0c08fbb0b0e002c3e387c50dce0cd42ad82a7065e2e4c2818a3f143e2b445808af119022d3429480390daa2a3c4918907160a41042384503945a2b7c57f8529246227344f48a09149a2a7c63e8acb25aa00e429f8923124e2f1441f89071102210c4a18e371cf2504c7da91970a0506061d78335007e0a9c005832f0ce606049e18b35156a2b7c5168aff032e14a45e38bdd91564a5454f4bc795be26844d28921129214fc32392d509fa33ea5c9ca15155628d45518aa70a522e4c7168aae972710dc22a8aa100721b5420d8bc6830319cc19783350fa606043e78b27153e2ad454292fb1459060619787d3246219cc1538335245e339c46789050302175c5ee8aa311ce0da45f687cf23a1060637382a700160ebc19a8a2b14962a0c56e8b151b7207dc5c99273030200e436a8471086e38b45934ce791d22cd45eec5d725f22862547cad1169a14fa1d7c3af066a28b21d7c3af0fa61f1c15393c3065e1cdc6dd8673156a2bbc6758a84875f0a9c1978d7d066a0ebc3e28dbb145a2a3c5718aa914f24ccc5484a8f945a36ec5ee8a8d151629b45439409151d2f7655a8dbb285a2bba1d7c32f00160a9c6be83350ce60ebc5164673854e2c2a1d7d309162e2cd455a8a85153e175c85882df0ce6239a153c6e717ba205418f833319ce00541538f79086e1efc2c78335065e36043a886ad03ee1f3c3e8873724622a1457783af1459360618f833319ce005459482a7902a1b9c3ac86ad043a0a9c63f93810ff935f673587cb0e6d35ae5648a2b14962a0c56e8aed162a060401c8caf0daa3b942384d4994de40e45414ce78dce20543df859906662f741978ce70243117c898806d02411cde39b94171599339e3738e2d190f037c3554c319b724784187483b93022b820c0cac908362c5206fc7591651003e2e68ad680171b9c005801503d238d406f93e30f121efc00785990b1e2dfa007c0df27c61d64373800b063e00540f48e350f12060439a8b810e2e0cd4347832f0d0a003a0c0cbe51aba2dfa06fc181102a037a0c0c6e7001607a434783331912005419787bf08f22dfc5f2913108be04863ad915281bf002c0f48e350e6a1c5c3738335063e2e048f2832f10021eec3c480df0bfe02fc6ac40dfa3ca037c05f855281bf1a3c007c40b166a2c2c5428adf15de39ac516940b0bae3522005c31f0016060422d800b0302100c00786e70d161e2486d81f70e2e2034400843702420cbc19a80de83031b9c19981808e6f505c6be46a9884a113c5e481808243003c00586e7268e23fc21380530f76260a007c00b0dce0cbc18f83330f7e0604201844f08b21a3c3458737001e163c7038c7f22a61d64a1740e994362b8c6738aa4801f002c3738333063e0604201868f0d1630b439a871705f20bf49a08459080e113c21b87bf18620cd42d086a90d5a1d643ae878b001e068441d87d50242056c2e18b35150a2bbc73580e9145920ee2f4922a8d53002c3738333063e060422783350f7e30c42d084030d161cd438b8437065e07dc10e86a9054e31fc9c087fd01bf037c3e9883a98bf2acc2e68aa290772cd457f8a8515be2bbc7358a2d0b9a03a641d8cae81bf2a145778e6b145a48c41d740359cd236e2005c6e7066603a406f831f0f7e060401a85930b3211e46f3800a806b44c422f8c7f043a4dda005c6e7006a0ccc06f831f03021efc19a80e9268e0cbc2d0934d00a602d423c845308fe4d0434782f918fe002c10e811f18be47340c181771b02056c6b587d498ff0a7c63f41819eee4f8a06fc81510022034373803506664d1c197818100d23994027811f239a037c0c1818501ce087435687512582094c1c587d51ad6321a732c18100d201ac07486e706664d1c61680530d1610ac22f944b0d61060607486e7006a0ccc9a3832f12f639940c08c2d00a61a2c21591bf177a01b41664e658d5a4ddc3ae800a92f74f8c3ad93dc83031b9c01a80b5009e200440680e906661aa418f8335043a03cc03682a5012e049409384a122161f52074c6e7006a315c074818109e6002c01b903308aa0a7c152944d0e6a30b4393873728362f7499588010f761b9c5ee80b52066399419a832f289e3cfc2b6838b0faa25ec6b5c5c3166a2ad46b58b0b145a48c4866438b87160d8aa27c0970ae2049c318544d8f361e6440a8e0683030ccc034944a81d31b9c01a86ad0d621d748a180e91f3247346168180a39b047c8e64f998c423e620c0c6e708aa315c1999347065e381c3d087bb0301512e18f821ca7771efc40a8d4f1615060671a8c5703d20bf401a818109e6002c22a875d053e4eea0c0c0e9030215c2a24c6ad0f360a7c10e54478c3e1962a22cf310a4601ac876426589c6) (ReplayFast.packedGroup 6 0x2fb43e78bb915fd12ee3e18b35034220843958727162e1c5c5858b3309762b2c8b3898b17da36148ca4813a5aa468a25dc6eb0ea21aac21b8f3303ee3b3454284bb16651cae37582cb048606847668a850ea22ccc3cd8cf903ee1aac21b84eb0a3e12ee19b8e77145a2bbc06887b11f1a26243d388de84871d44028872b0f3612ec96041a18dd61d440d08b5704861cac28d879a848706847668a8510362ad44098b350dd63ccc0fb82430e2e4be401a8ef320a5090e409881b0f9e3ccc0fb87510d562cd455a8a8521c21f4438a8a9f2462090c16f8369006a483c1a94b5790362d5a960c7d125821c525abc7510dd61ab41578ecd16ad4bee2e68adea5f31f4454f41a18ea21bac3568ecd03420b2c1578b5783ee239655a8a850f861f4459a8a9f1b66239401a41a19d9a1bac3a88b330f321e7c38b87270e52367c28a851d162e2cd456586d11cde38bc0d08cf903ee1f4454f8d310da21f748298365156a2a1416583eb073a2d5a960c2511e653b3610a8cf98dd63cca5e1c0a503b20b5c67c8bc31d9949ce2ce8b96a4c7173457f522b8eba1d6c71751ff8cbe197428e85a2a3c746d48f194010b9247fa642c453190947963e58ae0a3c32a545568a7d1986288a8e8ca1b14762ae45668bcf15c93f2e6488fcb2689473657c8aeb14ca289c5838b2d0c0e065c2e48d0c9fa3511c5f0861f0be603b47e851598a9e154c21480bf00a545562c68e94a2631d6473b511f900e187c3fe510b8a3a442a5b5cb6b0cb1442e30f910b288e19840348b6aa21714743e685810c3e4a8487dc5710cc205dc71750e9817e3d2a866c1c50439425e0638be0a0e3454455a5041956a1f2c5534e63878a0f1c7318e2ea07308d434748b3916620ac08c893aa0671bf4613502f8a0e172487850018c3e0ba4401858326fa430c3df90ff0d461bbc19f83df0ff93b4e2978e7c973f1b6c41f890719da2e7c23846578df210b45d3902f091e195c7694fbb948a0c9c53f4fb5964a1f245994f798ef20f627bbc58327193dd61e38e2e9caf0ba41b382ef1cae4ca492a4cbb954e32ec51e4e57a65a2b4a6dac8cf111219949874d718f82374a423ca2515ee29fc2978cea85ab36d416a43098e323612182cd711cae38da144c0391e2503564c48b55040226444b086c70d3a1e94186830902da19ac3508495188e20fc18280d101aa3d7c4138847051139665e28e589eab074c71188f285a309e416844ad8b7612b43ed4bcd8b8a14a45e64b7597461afc2978c97088234843098b749e7f0b2c3818d789c5f38bc8ac4857822e062c1d18613019e4fa442b485385b214bc08c80cb01362fec42988c69e4b0b6488f4f1990fe223408085630312181487f43cfa72e1e8c1e74ee98c0e33aa772ccaf05ae4b3a74dc2d710ca266c6484e6b84020b5c06893931cd333cc83f4e658b26508a717c7c900dd265e05d81a7021d145e28b89969c071b8c3574de78fa22c9a6e8c55509923562604c58118112dd606a8b750d421a7c3a58e2e82b305643014dc98986132432f46338c662b7a3f4d32b0fd2454a03fcc7f053e1d7403f4d938ada06142794d81a70a13cc0c28572875f028c2a041f383e60c7c1d74ce78836364a664d0fb1b6531d66f58c61a1d21ac2607cc611cee038c8aa45fd89920bfc8f2854d0bf92f1e32c866116d7054c03d493f9616140c33942ed9dd227ea002cbed178a14a47de87db0a7e09ac09f84b7109a20dc025886d11f6259c5b5800501520bb47ba88f2800b0014042893e96d72f14294853f096e106c3924a8f800a020c6bf8f2509bb137424c49a99ab2155421786008d3350cc4d44673857a1b042838039032e191c4a28947115224144ba8ced08e61a64701412d8e3204b22ffcdeb08b63ad437085ff038a08d49c74181854e06048a58b0a83031f5c19a831f054e0cbc547860516d628b454281810ab619cc1a4940e8ce72a1454f82df0ce52dae199831f054e1b9c19788011a9e1d643fe8c650f9a0a1401b806922a611fc99587e98a3e01441664181981e2a3c30287d706660c7c0f9832f03022ad45268aef032e35045c18acb018e00e408087e910f12a3e0f9832f181e2dac55a8197151e190a5b5c6e7065e002c15381f3066a2f1c6078b6b18e9320656b8be515d131d63e48c5d8f9a47525b5c8010f9626844d289211292190c07481971aba2f945b58aaa978f2f1c607c335145a2f763e48a24978f0c7c0f986e7065e2f7455a8a6f0f9620043ac80d1178e2a9c7ea8641125613f45f687970e2e36125eec31f03e61b9c0cb864312862fb44558c75178f251449685671f3a10dc7168bbd96521f2c57b4b939f3a288213ec27d153d2bc684b892a951f250c3f4cbed17b91cee57f852f281919ce9188b0b156a2a1459a8aef145a374454f41f3863e07ca281cd6516690bee5718aed0b922b820f9c33303e509f63e98afe83e7170c15386e7065e140c33981f30f9620046a79125066a2f9413e82fb155229e450f8af115c614bc3f4893311aa1cea3f4ccaf086e319239dccc30f9a2a4217dc7cb0f56172462e8a77143a2a9c51e8ae10072065c0688e9a84fb28ac5258b0915662a0c57e8ac915da065c7ce803901a23c620f9c5c30a0619cc59a81f304fa172472f427d8dce4eea0f9c32f054e140c17d81f31616164c2cb8539156a2a145268c79145a)) (q (ReplayFast.packedGroup 6 0x41faa3ec65d0cc6188c0604d0585ae199435e8d04a6db46b457c52cd84021af47544221838a0882736c2d703b221949b64e6785ae07647334df586522eac19e86e11cda165c19a92cd1bea31daa3dc37905ae30a2689c37905ae344aa3cc7ff0f7d51de00a845b18e915d63768e53183a4c143ff8574a8eb061c01b54738dda13e2a38d16f28d951be2be833d06660242a36cbe50672208aa35c9a1119e4dfa27cc4f9183951a62cc8b96a8cf1ab411c879e9a2334445a84de9956a2c2c5268de91595519622d86aa99e72ba45128cf3256d518e56194619f6e2912a2fcb2f166a2b2c6a58b16a8bb1bcc6a7545b821243fa369cb5306f23d3c4d042b385661b4c71b5459839a2dfa82bd0ad20ad2f3e5e78ad4a6cb01ac0d2862121fd42a68548b2c96d7515c277d36509de2daa931d45702f243fa5b1c5cd1f55173e73c85cf16c621e264ac0a5192a324264dcb3515be28b493192371342248464d8a6aa8af43fc865807aa8a3010c275806b178d3b2e7658ed914192f6e56a8bdb15813e7e7cf87bea7db25144d0923728a14d169e18a5b14ae4d1453493ed28ab34247de54539546326c50a5451965a2acc5158b091a762b22962cab314562a0c5348b0915ba4b1454e5165954628545299165154d345668a8ade931f263c32e48ad97a222b29a9d3530ffe2032a27c921289b2b5c5828a2515ee37cc531544b839e28caa24c2d9111550e65108a0d142a252c5075433a1162962a17d2e914a92f3e5868bcf15812f6e5308b0d155a290c5ed8a94a85b0e7c7ae4bcf94c2290c5e78a22a85328f42948a38a8471e9c3d1852f157628f450e8a7721162bd2a0bca750a5e29daa07caef0a5e2bfaa06cd5711e5502e4688961107e23344a986650402438c0ec8ea908d23ab2a04c88d192d501e5728a8d14b22a9451d8f2515cd491655f8a55151228dc5508f251581474654f8a2d285a2ad28b1c52f15ed44b62948ad69dbb474452c4097812e018a6e0ca5914ba37045299333141d36d61dd83ea81cf2a7c16c8a6a8067039c0194cad995a2b7a3fad0bf118636d492242a985520a6c3cc44f98b0e1bb422a8edd09f2459a2bac5871ca6115441187f50aea458c89680e3067d500e3868bc1162d50068c88f04a19743fc027815321954d3637a934ca7d31f2452241bd8cda23cc0de869e98c331843554841908234ea0c6c643031a19029ddc11506a9151e3e48a628913151c244486790ce3702422c60710894e5e2c1930485ab0b542b7530d802a4c329b8d249152d213e4278aa0a63f0b343cd4d839b06159205ac0b500c5466e23b919aa497188c92545af8b5e34ea966ce0b067e393c63a938f08b246fa7dbc6db1f6d33ce6798f9ca49718947174e2b8b1e2e52114c229166902de59a8b0b15fe140c6c28d091ef901f68e48acb153e0b6433887bf016e293403e87171c561c9c7b28733166a2cbc4c1836f211a1b6c20589a111862414925855321ce2c2c4118507067638dc516407da65e1a340e68a9f259a28b45a185c30aa602ec059807ca59b2a7c1b7868d039a02dc52687bf23922b2c16c82e905de231441f81cf1f2f205440c8b2f20ba2ad205bca9f1f2e1a2c346842f084e07340f581e300a6018c05b85530b8617e45a18b349f2f2a7c33887171c561ccc59a908d1342269c4218f96a497026417851c98b2643927cbc8cf11862cd419e8a2d153e0dbc16c82e9064e0ce41788a8524622ad404c90b126fe35648738b0a815b04040818081015931de9bb86b11bda46fc9b84757802a004496686a50d191d563aa87571c5d21de526855b15960cbc192833b14d62a1463b8a2d00720294068924b01fe3e5c43b81f72805405e8e48baa8ee30044669901709ee1dc2830c17902ee0c5a787cf0f0fb5135635b874909aa1dfa106c6650cd20832209c82b082620b27aec2df1eba36e27fac37920c126062b085650c0e2602746c45d270a3d1a03ec54f1d1a10bc7b2943900f93f767db8ab4860b0af436d8b450e2e0c12722ce451a2b171457f48cb9a2a3fc2406c33311962b7c1938a850e0a164c3df8811101a45bc5778ff5067a28b4068942891971c141998a6b1fea2c2c29c8327067a0ce41eb8a85145a2ad42c380a515de232c06892311fba1f4c6dd48f58f922c8a269d31f0c82046c26988f4a3e72a945298a6f035e285248fcc9b178a250c48f91f2a72718b4717534594ca283c52e8a531a7629529a0cb0b156a34ec597532d8b1e44ec2a98e8d1ee302dc0314e4b9ee2392a994cb21156a2a145269239153d3f062948fb90a7e419c051809d1f814c562e48f0f1b094c3e3e790e10e29385e3358e16a6130eec1dc8e2ea24710b48914485889e108c24252c19c5e085c127876705593f263108fc899ff085c67f86aca41f116c8d1c56f0c3a459a125c05104960e241b151678ae6364c2b7513ba1ce44ea81bce2f203318842b88ef382ee196a67cc68d0d1607bc217805296af02fc2f9855291bf4e14279488fa032270a3b2c21103951cae3b287671c5d1ca63e08b2880cb15dc2b884550b4d018e031806480cf223c0ce406580ce019471744bb93162fb43ed8b348343068438b8729166a1f4454f84bb13162fb4829908d156a0cac53544bb8f622cca0d0c4bb03422c2c76686eb0ea240dc3cc82af0f862cd43e88ab5150a2a7c1b48db311ce) (ReplayFast.packedGroup 6 0x135e2bc84d69b6b06946da54afa1a652b68fa924a858f0b1c8684cb38c82190c2598cb298d31d243bb8c691e0552ae26484328b0b161459f42eb8cca254c5f688f318020bac3ee54a9814a415aa53c5871ca6115440c82d5067200faa52c5ff1a5d528e2c78b96a94334ec5cf894697cf163c5f3549d8d1a33e40f781e9265930d661a8e3683cb4b6487387d503ca5272a4fc58f065e40b45ab8f4b098646720f8c1c503e12e7e01c883f173e37e482e50a3819602742a1c543214603fa422c8191ff10b4e2e2884485371be461341cb849a0a040e5829b05a5527612681ca972b1bcc5ca4fe5818a3cc27f0d325184d33a62e48ce89a130c246848d3a99d3181c6748ff096b71af43328953198e3f845ad4f13888214bc481892b0aca2e8c0678f1296b7254c4608ea51fca2fec5ad40f78c0e173407b8308a933200c9b7548f8e060b0aa46c61f0add135e22e856e8517141c666878509ae0a2c42c4cfb8a5234aa241c587272e2f0430f88032186120c24085550cc205dc87646518b0e0ccc01f8e5319f61bb422a82d50ca2430aa41ca970f922a7aa3dc5790cb917862f080a31251502e1848a9899cf339c4c54005978a00147dc532385ba027c17944139cc219f433d81d3082547367b28cf88ecb02ec3a0868b085e109c8e6805283c7078c3b24895912a49e290bc7c91649479e22a8581234547369d880b2a39300cc8d3c11f012d467606084eb0c3a15ba160c5ef21ce192c32682c0a2c341a49914d6ba3ce35aa7b6c3cd29193dae3eb919c8b9f028c2e74f638f4a3d8a622d2eb188939362ad921689ab199426a46a980363932183c0150d5107ce36a940a806b0c0401a412985b20c1a05cc33303e5018e05c8062824b0494031411f823e018a075c12900c503160758062815f02bc03140b38166018a058c0b100c5004e00980c4825f004c0974011802204ba077c01101dd31165218a2315822c6c6228aac9dd3292c8948ac89c8b2cb45258ab3188a2b226e6cc5f154d31e627e81890cb5314e59d87af0d8e291a4c7c5f31ece053c4c747e5817617cc62946459b9a2cd2306c7cf0e5e1c5ca4180610c1a19143e48b350df631e419d832914d638c40e6868f08162bfc56f8ab50b9a1f92718caff150a2b7c55a85cd28f531e619c832714d62b7c57f8a8515de28b455a82d7280920ee57e8b090c0e2bb2322c72f0c8a1f2459a464580c21c5c39787cf2906183432287c927860cf43ed89a112422b7c5358aff145a37cc585464580c21bec9cb858307ae183603086fb29063d9439380b70c1a0cf42be8091064e3cc43e494710be63d9ca2290ed0c423d1a306c061067a018437d94830c1a163c98286828c1b01841938061016e520c3e78f6502661cbc39387171c62473463c8e450c8a26fc4fd8a5b15fa2bd44ed8a77157620ec5538a1d05ae141c1bc8197287a3dac8b088e9128a176c1d383d90c1a3bba722caed14b20bec55c8a1b154a141c7b646458a5e181c90b892d128a1914a478ac88c8b181c2838f7d0c8a1724a494e318672018263cca5d161227044fe8b0314f22af45548a1f15c62d445a2d43d134124fe2978ee88d071f449b140b78df64722030ce310e5e1f3c3e494831eca04cc3938717165e2cd45908a6b15fe01f405b8cad15be173403087db134224847dc80a5145a162c2ce91a680c32bfc59a85cd159629ac5908b2f0fb626844d28921129201845858e4519ea37cc3028e191459018659a87db134e210c4d18975165e2c8452686c3141227a431b8325156a2d141bc8fcf057a3eac26c874b192a01841ec40b794d601f4565872f0e4e1f3c7b28717127e1a0c4c18539165e163c05b8c78927f29ac03e8acb149a1cbc3938b2f0f9e0ca419287d1145a2ad49b1858f127d01f63e78aff0e5e1c5c37c94990b261f4403e5499865228b459a8adf0b9a0c9455a87db06f24e8e73989a09c6338c419d94990f92520c39787170fa24e8aa4cd4911c621f24a418f650e621c9ca4c949b8fa246c2a4cc8190be6163c0d48ed49c631cbc3e48727290638c48c7c7d1246138c69738b3496c72cbc7188b3514d62bfc5268ab516c62b7a718cb3513d227345048b2114d62bfc5268a85156a32b456f85cd0d860b5c9cd83a71f9e0e9485b809f0e9238c2456c53f115a08b23f2d18f0fc9525e3d18cf6a92b0af44b88ccaa9272c2455981971455337e6668cdf154147368e68ab0a9231be48e447e1a43e1f82a47cabd1576285c5388aa10b923ba290bd225242e158c64b80d1142d520e3e49482a65b17cc996548d9ea62baaa45c39f17d552265968b071532289c558920b17d62be27a9ca7515da2b9c5468a3b1ea62a92a43d3a9151152160f481ca959f2b745678a8b14322a8c5f58ad08f77196c3dd865e968b1b0c5a28ab4a9071f44a4151a79b76469aa41c72f0e4e0ccca414f979f2e28b2a41c32f063e491a847d08f148546769179053233a2a8a319c63316151a2634480270aa54e8e59a8a9f15be28b453580a52121049e093806297672ecc56e536380fa29aa884c54d26c644229b6c425274514ee3d187db0a7619ea881c60726d939ee4c8898901aa25845aa8c472206438c06b87a30f4a3d8c73d829710b9520609d81430c8538462e486070a5e262c4c48993180a2fb462389491a7e1f7c3078e110c860dc46e3547f818e))) (q (q (ReplayFast.packedGroup 6 0x1c5c3848bf30f321dcc1b282ab07d5127e2358ad7130e206c1e08f0902ea005c561926f0b22434c28a85c307fa0b249568e2f1b6a0d945f943c1930e206c3d580170e2e2ca492582c5066e0f02244cf2121cd11ae4c38717236611ac28e859b295e2ca2235cac3002e49bc9e88af687fb439c78443cb8a5e2d021e0d1f50ec214743848798864714546d3421585ae2fdc9b4419b9f3a2ba200bc017165104be2cb8c1880bf3e74640401780be2c943e58af7025e2c143e694831226298c19a8a2500be2c9400b8a7f1226298c197948b155d04be4c3805f164a1b9c3e58af7002e528c15393970f9a2b5c53190bf15d2520c2e6836f24e62494512405f802e29fc02f8aaf16521f3454b839f00be261c0978b290eb21f3454b801714fe0b7c0cd88e9119e30143d786b5189d066e38b8987155e2c1440387cb15ee08543e68a97138e0394944904d105a224419186b50f5e262c4c48bed16aa47543ec85cd199e0f5456b80c7033603445f08ae88647261c40387170f320abc6d987cd152d0856837837d0ba61ebc3ef86b5134e1e644218f80825f52f402f87b113162fb48ea85c91779037e59487cb15ee172462e405f930e037c097898700be2c1459481fd8c4a52e202fc12f00be261c38b8b290f962024a5c8af70f2e18142e484fd02bb37ec3d8412f80be261c38b8b29101204bca5a405fa366017c35a89870dd22b0c10a87af132625244c48c47079a005c53f8af702ba38bc1918b290eb220248a387cd02fa18b454b8b0515d237540fe432380be0c8c4c3415d80be261c0ae83238c0a52da0aec15d160a1ad44c386e915861ebc4c9894915ee1724039805f1312311c1e6801714fe2ca48a387cd0c562a5c57481fd9a36271c708415d930e1d6c02f8215103605f459440d38a52106c7f1405fa97a0e7435a89870dd6291410a87af13122d544c588d9002e29fc54b82df00be36e40fe8b29161e1c8c1ce80e50f960eec57b8e2f09a24d741b993ba80bf2c3c39189c7152e0e7453f80e502ba0f2c3e58af70f5e045c02f82df1316262446c88f116aa0d541ad8db906161f641b981bb01a605bc2dc85b707fa38fa10ac21507722ca210acb29130e0b143ae86b5002e1c5c3e58809228e1f348fa8af70c0a13f410a911f0ca6146c57483eb0a5e0d9489387b314c642fc4c588f31182335c5874215960a17246fd87ae802f005c59440e58e422c3a00bc0e5076e2abc38b8987298e0f141e38e2f06462c9400b8ae909a20f041ce87cb15ee14bc3d88c21131626245228bed188e08548ea86130fb2158c0b08fa686471b9c4008e8518c90396a63848908ca261c38b80e506461b9c4008c650f2e1e6427a9381053e3084a5f43238912005c5748b2501ca18143e58af70a5e531c4c387cd1842291436e87b3131626244c98c0517da23c462389491dfa1584743843717fe1acc75f81f724962c1490885c91a7e383c8ea85b70c820c64747846b14c63a445d440e58f962bdca6389870ffa451c3e6880710022c1459285c923ae1ec200bd4c70912261c0728b290f96447c57b8b050b920c8c5928017228e1f348ea8c21134231645224017860232f400b4323900245e43fe42b195ee3ef456b4215932a210c4c58bed155e475483787d909720ac2072c0e508ba0854a648e2e842b0f1459440e5a98e039418a85770d663afc6db8b2881cb531c0728b05042a15dc75f9192842b261ca638215148a12240728b0517322c94671899310fe264441f898b17da33542c28a250dba0c8c5578039018e03b406281010d663afc0fb8eab1c5e08c48e2902907a22b5c24f8fbd15ed03964c394c701ca41e459240e586462abc4c394c7042a291424483010dba1ebc594899310fe03942bb8ebf002d085637582150d5d039606380e51c3e2892191d4c706460c4c3594323a19a0c64531848906420c5c5228325064607dc5928a2527f644a2643c75b190912265618489190d0ac61e982b1296153261e38b28891310dc561848915d2532458294d1164a1ec44c48c471fde2ef2a68cb05299b0c7ca668a62a99f44945944d8d8a5e17246c68560a99b244ca65d4bd290553264c3851d0dd21c5ca638797100e2ca2a63c0df130d53162978bbca96f451c5944c87930e1ba46434489930e1ba422a8cd3091203b4a5b4489930e5314374845510b600fc5128bad0aee15cc56b86050b02161c5828b250bae1ec4678898b13262abc5e289490632190453184fd014a1222a62c98701be30844c354c3930e1d7c59453d18b9a14a4628841b161d49be9d793d09b4f202493747738f32369c3b94913922629141b782d929862bdc2e493fb1851530e48982e90c6e53063e581ce92272ca44898339155d244e3e58af7130e2004380836f05b20d24a608ae90f962bdc5dc89a1130e1c5c29788891aae1d647d78799184207dc1578a7f1066244aa60c9870e020cf45128f2915ae15f46a78b28a97f0c943f454bd8f9a2ca2a5dc5ef1ab1407635a901d222d3f7e40d922b1fbe52d2a5cc3bb228d52de9159465018952d69158e2f058a1e62a59c45b08ba03b400680c497e32fc43d848df8ae615bc07188dea9632c3c391935ca19b0edc5944dab8b36406a1dac3b3076a38ba154c801165105f692587fc825f20243ac8dab0f2d025686d82a92199004604a817d0021025604a817d025d) (ReplayFast.packedGroup 6 0xb4592926f144a386c53f87af0f9a262c54b82df2819139e3e58af708ca005c0168b2524de01c42e487ad03eb262c5f68c5c82cf119400b802d164a49bc0388aaf066e355c07282a903ea1eb44c5899113262fb44b0887f12922ca43e58af70a522b5c2bc857f160a28942e48d39107a18240cb87df0c0a182c1be81672962134634f82950d350aa6a628ae883eb07d43ec85c30f4e119400b802d164a49bc0388aaf01ca261c3d7898b13122364a5e8a9716521f2c57b85d30b5617242d885b3160a0d5430f8807073a0e841d1856f0cb2447ca58843709fa1d1c27342158b922c120fac017005a2c94232926f00e21ebc4c58bed297a4752016c46500e2261c0168ae9235a2bdc0fa84d10c5a08542948ad70afa0aa47cf421594fe298c16b8071155e0de451280171aae08544448ad713421dcc648462d805a2ba43ae857d066618b23aec3330eb91e4e82387de8ee7005c2e185c91ab240b458294451e62510c861475d89a22894522801703ea29fc0388aaf235a2bdc0168ae9066e355c59487cd29060e7c5b98beb086e5234582465383ae08ba316c4d1144a291401c81f514fe01c45578337235a2bdc4e380e515ae14a42e685cf0c5a2c3a312c62525c518b6391841b25d2278c501884d0c4b14fc17082e31246209c4838fda89a3149c19b8017161e1aec0168ae90b1607d453f846500e22abc6ab84d10816106c33c8ad7213651bc2aa88c5148a026441f8b8f08d24b32268c071155e0de419b8017161e1aec0fa8a7f1aae19fc0ec833d148907d60168ae908ca005c268862503ea38647978b3e83eb01c4268802d15d211943128017130e533458288150ca607d4316861f1651194e027851b09923d2a316cf4708065142268d1ad15ee00b45748071155e15f42c5858315ae2894a5484d08c4b0ca418f8a63235a2bdc0168ae908ca01c45578017144a024482d8ad689ff15f418f8329012100b65de802d14fe0cdc2208071155e005c6ab852f09fe291487183cf12ba289447982d70a4f0cd453144ff8a5e00b453f83370882005c6ab833d144a32bc49583332502298a016c02d09a30c7c531415d8c0e2ef2016c327066e119400b8a4518de057401681fb06522894587803900e22abc1bc83370882005c6ab89c7130e1c5c0ec8a0316b6229c481895d046611cc61f82af09fa1d1c154879c82bb05741948a2482bb005c2328c6f148a0cdc2208d570d3e258c45780391d522c3a038c071164a05741928a7e82bb0cdc27f8ac300e22c940ae85270afa2ba42cb8a2509a2298c735858586722912293c4ff158613445318071164a057419b80171aae271c0728339064a29146378a7f04020b5c2938ae9067628940488039235a3cc457b80c720fe229446681d9118223cc70b89df13fe366429b8e908a4f01c4592832514fe0ce452284ff1586134453183371cd6395227fc071164a0574732898689a301c41978b2482bb01c4592832f15ae46b457b85cd14c62ca40ae8a25014a1f34a41927505b23bc2235c7cd29050f76197809082bb01c419d8b2480e32ca4038815d15860cdc9d78b050f5a26444b0899312922c3c1ee872313122d544c58bed002e355c4e380e5130e1f2c4048af713a601cc3ef8ae908d6181430587cd152e49d42ee84d126ba1d7c3fe839d076e29fc24fc2091b7111ae07289c7002e355c0388b050f960cdc0ae93af0f5a2bdc0398ae913162fb44e987df130e20244c98949132225843d587170c8213f423587cd24ea1344195875f0e121e5a1eecb05066e005c6ab843f09fe2ca434d87cb09ca274c320415d965201c458280171aae271c07287cb15ee057457487b100e7181c2e4807282bb261c40480170e2e127c80e87ad0e2e261c00b8809093e40740ae87cd152e01c458287cb15ee17244c5899117da258468b8a6309a21d7c6d383dd0ff913464c392ad10120cdc00b8d57261238bc3fe87470d3a07dc8ae8a7f19ee0cac522449f930e05749568071160a1f2c57b85c91012144c9848e2f0ffa1e4c6368c6b06ca2fc20aec071160a1f2c57b85c908d613f4302815c88d718140388b050f962bdc2e489871012005c6ab89c701ca1c5c80e91f504622ba43d68073931626244c98bed188e25243ef826b00e508c6315939280e723c429785632902190c03988f30b6e0584044884d069e45ca038c9870e2e01c4118851d295a2ca2118c07115860cdc9d787ad1312311c59481758c0a0cdc3e5861f15ee34b45744071930e206c19b80171aae1c5c59487cb255a2bdc0388ac3275e1eb44c5899117da25840ba83231c5e4c240d28db50ffa0d943a387df1f7a30fc2e18ad728f62ba20bac33700e24ebc0ba8a2515861eb44c88961107e261c59492ad1036005c6ab82af0596291401c823103ee080453f83b70ffa530c18b87471c5e03b4946407196521f2c57b8175144a261c40d83cd066e005c6ab89c701ca1c5c28e901d078229143d7898b13222f145f6883f093e0abc16483fd15ae3ef42e6852908d6324c4798a63063229fc10082df046201c488a449fa55a206c1918e2f034a3e4c6da43c190360b2c1e0446b930e0ff456b813300a6028c2f085271f722ba457b858125310ff68739022878314748684337802e2c620bac987103606ac2358ad7078205d41fe8f090592170c24f8337002e2b0c93787ab130e)) (q (ReplayFast.packedGroup 6 0x520c22f841b0f961f243e08d57260a0c9419486b5064e14441e287fd0c0a187c5748ba50dfe46d45d4ca6322c62ea458c886512a2266c33e8b7b23ee2d4c51a4ba99562291c7928b1a974b0c9c5748a6315ee14bc1928d5729062e945e78b1f155a290c560815d19192e96192888b28124912288d24b02fa0f1c7178bc70a2a14443834b978f921f349709482825b1f34a41812d05b2151a096c7c908be106c0968b3f172e2ea419287c114c62c9c5d28b22975304b48c14b3f8f923eea096c12d0f92106c98286ef148904b6180812d0a8e1f2457488031ff2106c5cb8bc10c3e4df4a2d9000825b1f245318b3f0f820e742ad87cd29061f2422f841b172e2c9c4b58b23117e04b45aa8aaf06764ada59fc7c90836200c0be87fd0f8201b430f8b971ff2151c57487cb08be1f243e6948315ee106c401852f167e507c5ee8b2706762e963698aae967f0344593896b1586231c01c8f188f7b069471743e187720eec717924b083614541f0475da76e3d74479888910ca082410388e711b6268445f8ca706a62d441788139048a1c747c7445f8f922c3a20dc7c108360cbc3ae441b8eba0c7c2c1858f0b3a166420d87cd167e1f243ae82a706662e943de8aaf050a00dc034845f0ff21aaa22fd1b518e2520c21b845f1ad60054591821d17be4fe25d2cb3f0eba0a9c3e487cd083616642c785830dc21f0418f832f0ee60a1401b9475173246fc0bc8f1f0f751d763e6875c846b1b843ac8faf1bd608d48df868e9733322c0604b3f8b064c043e08b3e924b285c5508a5505b20d9c4924b3f967e1f243e6858f0b3a520c3e58b27063e1a7a59fcb3f23052e3e2e688aa967f4c0c3e6948308360e742c1858f1afa16642ce87c914a30b7c44a8a2513ff24cc06888d50615261e3e4940c92271f246ab48af96362a04457866505be4b3a457d1a515d5106e3e6841a837b2bdc0de8a6115aa3ca451148a598ee22940368069042e4e449ee84031c1522966fb8c768837106c3aecdcf29061f242c7859d0f961a7e57b8ad7144a3ca4531441b914a373c3ae869f0f92163c2cc859d0f9622bc4958bc5125e2c6457b8ac315ae289419985cd148a337420d8b0f0dc20cbc5cf8aae915f22946e7869f0f92160c2c78d7d0b3216743e5831f115e2f1458c8af715862b5c5128a7f066617346578cdd086e106c58786e1261a31d2457c59d0f922894466869f063e520c3e48a7f19860cbc55748a59b9e1d74a41869f0f92160c2c78d7d0b3216743e5831f037b06f444acac3144a348c53f48758b9a3f020dec92f12c224ac5f68bc513c6280c4e38af715862b5c51285cd08821b040de8fc106e21c7c3f1483d8f822c9a3b9c333261a31823aec7c91646520c34f87c90b3216742c787cb1ae21d745938b1915ee2b0c56b8a251e52298c199832f063e291455783cf14fd1d76401875902fa1ff4373864f18fd1a7e3e48eb88b630804a1645ab90064c14383936f219643fc19c807a89bf16643829304858f29443e88a6283eb225468b417b92a62fb433d87db08165102072c32914fd022659480df164a022456180e5144a4c9c4c340e581122b0c4c380df164a0394a678ad682bb037c592898701122b0c2c98c0a81cb2ca48d68af70b9a01c4557905901be2c944c38801235a2bdc29485cd01122b0c0388aaf14c60c7c6ae8ffb14fe2ba4582815d19d5037e0388aaf066e005c6ab89c701ca261c3ba8b290f962bdc0bd82c7148a445c888898b13222fb4478883f12c241a42d880df15ae17342948fbd1156314449488f304d62134441887502d60fc435481b7092a397426f874c81bf037c00b82c722222624623817b16521f2c57b808915860cdc07289870b562c1428e88070b1a07d42e18659288e492c5748283174618b4a5841f59652005c03882c703ea4442316c52f0c26033c2b140df82f616c400b8d57066e0b1c88b911113222584834898b16521f2c57b80891586271c4c38775144a001456b859501bd00162e680048b63039402a805700b252c206fc01700e22abc1639111132a210c4c58bed1652022456189870e2e037c582851d100e18b453183791922170c32c8663249606243b085b107b118b631685c3207518b605e8b29130e037c582880701122b0c28e8017058e44444c88961107e445c52283371aae1c5c5f9836505fe0c740e68a7f19ee08043a3822d0b630abc3ce40df802e01c4163911113162fb406f44e79fde2ba2163c07116521f2c57b82c7160a172427345ab96521f2c57b85c900e22abc678860b16521f2c57b85c902f601c45578089138e03944c38775032e33c43d8860913262654a5889491086015c32390771c8d0b1e4c3808915861c0c59487cb15ee01c438b851d100e0b0c163924b07fa2b5c2e684e783ea1ec20bdcb290f962bdc0388aaf06fa174c5f8417581c205ea0b3c61d22e10366310902081132ca40b38465002e00b4592926f00e22abc19b8d5701ca261c3e58af709ce2c1440385ab15d21eb4220899113122d044838961188e4a3c61f8ba509a2348464b81750e8e0c0c04486130ffa52c406c839d06fa06447d345ab89ce2c140b38465002e00b4592926f1aae16ac07a87b51682262c5f6861f130e201c3e58af700e21f3454b91d505be170c2e68a7f15ae15e45f085530cba03b486e45ab89ce2c140b38465002e) (q (ReplayFast.packedGroup 6 0x4c1437d86f90d6a2eac5ca87cb08d61e94038831f23b62c64335866d13c6280c4e38af7164629145748aaf144a298c4298857105620d441388b9010e3f3c38e871f1bbe213449d81910142174c46b8144810f1d2c98e407186924af44748071163629f48478aac80e30d24557883315d229fc3d18a50802f106c00b874703460cbc98286b5066607243e487cd054e1f0403891b520e2520c9fc8b2280e3200c00b81c903460cd4043841b065e1dac15387c10f9a520c199831f00e22b2419b8a4b15662bb45418a2b007203446618f1911a507ce02990e70cb2130c2a741c98346106c1999305063e0cd4197808700e2005c22f87cb0e0e1d4c3e68a7f03e60a620d1c08700e2005c3a3845f0836200c3e687c90f821fdc98294830556355c21f87610ebe1c043c3878f0f2238bc32c8661034606942e18f9f072a2ba4830821f0392071414090e724b62f6c56b80891886249221fc2ab1006106c98280170fee1f2404394990e0e1dbc19c84ef0b550aae401841b260a005c3fb80870eb21db43b586a50dde43fc71790610346069419f408780e2106c4018087065e1f343e48dd7064a42fc3e08ba915d1021e03880170e8e117c20d88030f961f243e687c1260a3fec6eb84df29061ad46ab82ab066a0c7c0438ab315062c7c9308a4a85572ba49708ba482bb0aac8f740718836187c0ae90d70c3e106c2b8815d09be4e5c37688030836005c03886b50c3e1d1c22f94151c5e1da43e08d570f9a46d48619483086e120432c86610b8604245e3832f064a120c2a38a7f087e47dc58f8a4b14564b7c56e443f86de2e343f189a112be3d3c8578a4282bb200c20d8017272e01c430f815d0eda1dac5e092691c5d0576401841b002e4e5c038861f218613dca0a85aa80e3187c3b0875f0f1e43ea00bc41b10061f34038832f066a0c7c0ae80170c3e1ff48618985254215c415392ca87c34b24021401780e20c7c8c18071065e1f2455787c915d201c419a8017066e200c3e6948308360c7c0ae832f08be4c1419987cb03e60a6415389850c0a1f049998a2a866f1f2c3e08aed0a5e2bf200bc80308361f34038831f02ba0cbc19a845f260a0ccc3e581f305320a9c4c286050f92520c00b83e1066e14bc57c908914790f8651d908915d50cde9998bdc8533520c16f87cb15ea2b9c5568a230a5e330c4c388cc83e7520c16f86b50d2a19949ca8d71073e4aa40f98369073e199434a82df040240442d888cd11a2508c4a988d9107e2b8455c89f913b2286c66383550a6a14dc01c81150ca5057640187cd083601c4197831f260a0ccc7fd86ed066a057422f80871b9d07ce51e8a0d147614bc821415d9006106c30f87fd218615c42408183178d021e3e59483010e1f249204087810e28d45538aad14de2a94100852f0cca3d72043c7d71eda021c0968af91502291c58d852f0cca16c2096c71920a5021e1b489a1134e233c42192bb07a60af45188cd1141901c6288812d10061f34a41845f08364c145de807114c22b040438aad02ba2b9c30f8bc10ffa1f040c18285163e1f242d583371aae1c046468a4282bb04b40388087155a2ef42888a7d0f962bd420d930510061f34a41852f02ba1c0419e898514461814999415d8f9604b40388af50a5e144453e87cd290629840438aad06ce117c52189131cd9021e3e5812d00e22ef4560851114fa298420d93050d6a200c22f833b0672288c3838a43178635c41f08ad5163e1f2488f815d1aae2b9ca118e6680e32ef420d93050a222e5c09687cd2906117c3e58665010e0cec19c87071ae20f843e4911f03e629fc21f8a3b15da01c414c443f8cca508ca24886310ca22344b088bf087e28dc4b58ac8887f110465790e3141907ce5278a55141e50cc517408788be19945de841b260a14443e69483010e293c52a8a5303e61c045178b73086e1104a468a5883e7294c5de8511149e1f2c52d812d10061f34a41841b26de283c4c286050c3e29642979332810f117c3328bbd1006106c98286b50a222e5c09687cd29061f2c0f98701067a2614302861f010e1f04a0b843f15c22bac50d8aa5157227e44ec8aed0a6a0d9c38c8b5313423e546888d470142074c66389f0887f14bc57e89fb137e2be455d8aa7143a2d145a940878cca520c457808714e2446453a40878cca222c1cf80871572410c50b40878cca1d7421f8441087627e44de888911e650b446d88cd010d1d761cf83670cca25a44fc89bd0eba370a445caa114de2854445888d1a462a924c2c7fd050a498a0f9c45f177a106c9828511172e04b43e694830f961c1c19f8d7103e6261488f8bc10f920e740638aaf281a23349ab80891fd238920f9c7cb10061f34a418a77083614a429789ed0c3e447c5e0856f25420e7408385230aaa4a94a148a7303e62ada53bcabb14ee28f455381f3247127b655c921914ea07cc51d49858cca1c1c6b892a90d6a520ca03888910c623cc432924511b62dbc41f8961119a22fc2208e7d1882331c4f6906919762e444b5898509a2074c0ed8a35073e3ea48e581151bbe20b42078dcb08012ef63e087c909be106c98286ff0d6a04b43e6948308be355c8da8a4514c6076433e895911922e445934ba989be106c98286ff0d6a117c3e58a6315ee46d46ab852f10ca25448d5867c974b46d46ab8ba88a232e5c09688030f9a) (ReplayFast.packedGroup 6 0xbce1638b230e0e46b419c8ac3164e0bcc19e8a2485e72ca400b8b05161e274c57b8d09155d0b1e59186f9236a1bb4593870516522c3c58c8a450f96005c57b8b05061226846a38b7b14c60c7c3768b190e0a291437c8b0f0f962bdc18489a11a8e2dec53188cf065e4ae423542c18dc251da153c9a1120a0a9a155c6e10d150a9e5228dfd15863b14512429da6822b2a14cc6710f56355435c81a116410a461bf863b1e99092e9da8fa484932fb47c8421f944a2c145618a631fae34ea109c6072081079e0558003263503e621c83f51e6e03e423841e5885a1be42c9848f091613ac7f041cb893216d20e4c2a5218e1e6a0d6cd6f072235bc0f781ad05fd06f62138690835b35bc0f785f90e82153434841a397ae0bda0c8c07f0fd105162a38a6a8217291436182bd1586518c66587490e961c7438f935c8063079c1ca87d51eca072a011c2490e29004600985830022042c011864b0bde17cc5c18f471e463bfc2aa40238022042c40788190026010400b902d1ece026475d81a3080610cc027805100460e6c84992071e623e648a181910dde4f6c10991b504820a740188363028a520a0c8c0110216203c00b88190321068e00980111ece042c40788190b06005c86185730c4243b4193819194d6028659a8ab5162e0284597410b8026160c08590c30ae618840c8810921da52ea0c8c10b2186188430e8e2f17ca005c19387071d7e1d9c5944189a0f6424c4f5415d8026160c8168f6721ba198c8c8919c8217160c5f280110026005c0c4809902ba0c9419380d90e0e437422e86a721fe38bc2b68317073a0ef4a41810b280240b2085c5c30be242a4a01925f0e32042a0c4c5831e0d05762c18be50d6a00440098017013205742058403206a3c14a229009009e464426186ef1e960f943f6908506921f448da8a45161e38cc4ac88c9058e076492682f282bb02642c18be50022004c00b809125b2153c4c186ef08ba1a8c22d85ef21ce17c4849833f0942481c9b28b831c5e0b04a4187d504921c5438b8145966a042e8488a6a8023004c2c1801700222f94a4f831f066617bc87385f10e0e0424782845b0d4e155403182fd24a20792084c583218615cc31080b3a1da4b2421985548023160c0098011218615cc310864b1ece0c7c8764011901e0cbc00b831f06660044059924681c7005c59440118b061ee4907845d002240b47b3843305fa018c2618cff206d00462c1920f06660c7c4078b57065e004c00b85e50c9617bc8738b83086600442aa806321de35cc1259483017700945974013866a004a059c017252901c60078af6804b2cd455a8b17150a490c52640138026005c6e9401380e2004c19d941f002e00943778a6b064e2a1416b8b35156a2c5c5658b2106f21c645a88f95134202646a38c331a9a102c7d8402580260ca4a0f8017004a005c0098de7283e2ad458b8a6b01431b4c5264071802e004c5f48f7706520cf494a941f004b520c9188b35243e00949af9270804b269c42184348027160c19e80130f7e0ca401291a3241e11745cc80710166192c873857101c6028407040b38b06483c8d1845d1ab2042405d80b30c4244ec050ce2f03ce33fa038c0130b060cf41948025241e468c22e8b9900e21efc7bb8be90042005c9c78b7f126a079c0e281ad1a5e028480c803725821f5408486550ada043c8418d8902aa0d8a084c5830ae204243dd40a196fe079c2fd84630ae242ac345815d25821d0a038c5830c2e304c08481070f763bec8f4846326cd00967bb8be9002e0282009c7b90dc2160c19e8021002e0cec1948025182615c42b9861d0a46010c00a80710026069c085864d1f6205143488b5d04f61fb405041458e2e1d045b1401386521b8400b810f0cc6055c00985f101434a5492340718182131c0288b5c804b005c53580170676507c19e86b50dc20ca406380710f8e18dc07a8c73166a2ad459089e914122b2c526943506f24b9c15e88cd11a2233c1d383a511822584474802520da0f6442c8139209d01c600b8dd3248d005e401841b002e2e5498286f900e202845e08109031102869808017100601c4194841b17561f245ca941f066a0cec98286fb0df21ad43e58af7148a2c6453187cd0141045e2e98850814329fc10082d71586110455789c71406278ca41883306ce48e45b988cd11a219ac33688c111b225841ba8daf06a646a483688b3022e0a42038c8030836005c5ca93050df205140c48071064a0cbc3e486fb175602820c4c61f0ade4dd487f414580e21f2420d8017064a0cbc98286fb0df2200c5d583df034a05143fe80a10ade15c427b83e081432ba40508b18828b200c20d801700e20624192832f0f9a520c3e487c1260a1bec37c8bab172a1f2c302861f0c9a2c9c0a2855301322ba4a1180a1144629f47fe8f1719c102865618a45014228920a2cd8f1afa06f457440a194fe39ac53140718f92005c20d93050df2200c5d58b9500e2187c3e680a1130a1dbc5b540a18c3e005c20d93050df2200c5ca80d92186515c2758bc680e3200c20d801717562c64557801708364c1437d8a4515d201c400b841b260a1be435a8b950f96278c50189c715ee2c8c5618a250a5e110401c83cf14fe0c7c3e68a6329060b6442b87c1164e218c4328ed3120e266c45f808708e2345c25a8eda80e320f4401841b002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1655a82bd11c909f60128acb017628b4594807d162e1f0c5268aef1afa09f455a8357150a493c06886e1173e0cfc4978cb10ee50d5e5168d7d15be2cd48d68aff0b9a3254089427d864a35f4577802515962b7c05d8a2d00fa2c5c52686db048a2c843708876848b2bbc54280d1088208046578bb112661e9446a83e081771dd4594807d162e1f0c012859d00260ca45d5833b066a2a145268ab50eea2b7c59a91ad15fe17345908d7d15de28244e689e914d62d8c9cd8c910e3a1c7c05389a110a2233c7b1821e80fb2ca403e932e814317348ca407da52a520c3ba87d70ce201f405080bb02270c7c535407da52a520c526832f12fa29aa012c637149a28244e689e908ca0094590807d162e09f44078819102a2cd455a8b2f16521f4415e87190d7a1994a41836920a645144f989a11346266c3a48d4712ea235c6008ea50cf61e140e884af0a12245448b88b110b220b412283a302260d5a14dc5ef1e9509f613e8a6b1fe61bfc59487c3063e00943e8832f248d09f603e8ff30dfe106c7f986ff16521f0c1928a85165e01f458b80251642293459a92dd075901f637c8ff30df200945908a4d101e206440a8b35156a2cbc59482bd0d860184345829b0d1a102c8d68adf039a2bfc65685cd00fa2a1410088ac82e345f4453407d863e0ca45358a2d06f24e8c64840258b32009403e8baa804b51a42cc86ed271a00940b88325014105c65268b17004a076417494690b321bb49c68b350c6e28244f48a85252a0b5c050948317ce0ceca53836f17222b7c6be8a2d15de4b6c1c28b65117e03442e681710752311c7ff8614804b51a459785990dda4e345948a6b065e0c7c012848280fb2934a348b2f10322ad415e8b290b321bb49c68b3500fa29ac18f8657150a09f438b8cc909071f44a41427d95be2a1419a8a2d0dda5044346840b03d231d421b845515de35f40688565125624cc5e288d50a7e330c2e6827c80fb206455a8b290b321bb49c68b3509060ca403e8a2d28220a6c346840b15be07347fa88c717a251cc5fc8aee89071664376938d166a206455a8379149a51a459782bd150a4a5416b94832462332468c8c16875b2cd41748b29075a018437c8e51184e1a3440c91ad039a38c220dcb290f860282154c2d710c9087e99f8a84821b2cbc6668b0a821710b40868fb0819f033c0658b4881c7106c4bc405f81c6017c10f8ae880bf2ca402f832714fe12d402f833d06722c1455787cb144a274c26f405fa36612d408582a900be2ca455787cd100a0cbca418dd91c9e1a7a085ca45160a13bc19a84c7096a1f5c085848309ee1c5c8da8a7f14c62f2c56b44f7898e13bc2418335096a2c8c27b84b516521f2c7a189a1124242b43eb82a900be042c3a38b0f21b238242058cdd0f9a4faa27bc6d30a4d120e25a8b230552017c2418335161e1b4c53144ef898e2ca43e584b513a62c1453f8a2509bf1f2c49f8af6898f0f3425a87d70552017c08584c70f96208c6ec87bf063e1f4c2cf92ec898f12d41e687d70552087c02f810b098e503c6dd8d65104637643df831f0b3e47aa263c05f05520ca425a8b23079a1f5c3e6948306d20c7c263848323c626844d388c310862c147009438898f10d425ac729164d122e5788ede8907164c8bd445f95722bb45668d4b15c90aa610f8ae916521f045938b0515861d1c591805f16521f2c08582a915ee181c2e48f7d128a24b481f42a9843e0aa221fcab9143623bc552441b80721b6c0cb850710fe24244a481031c6e34ec04c8cbe87cb20149a743e195de4b1c542421f8216087c1f2841b00be087c19d810b294e0f8419c832f23662ca43e087cd0c7e10d634f94828837017c10f833b02160c94a538339065e0f8400b8be7161e2b2c5168adf150a29ac5e18a4c87c3042c10f83e107cb2f944028b2887c31d1c085805f043e1ab419785fe879f26944a48aaf15862c1469d8a24877b0294414421f9646042c5948aaf0f96005c10f8329067a0cd42c58a4514c651e459389d30f9a20cc7d5421f96462ca400b805f02160ef441e87cb155e1d1c4e98c1d043d0ef65128b231652005c5828aaf063e0ccc52282bd077a18e43e68832877b28945948017160a1f2c57b8aaf00be2c8c3a388e711da2fb44a48729164e274c1848d3b161e3ad4561405f965220f4a5e8b2300be0cec19e83292561017e5918a2500be359c1de8a6306660c7c9b843bd9646289402f948316521f2c00b89d3160a2abc57b8fcb17d62914193883280bf2ca43e58af7002e2c144e9810b0f9a20141978325290649d45318a7f217e345c77889a1014a24b402f439b8db60ae438f8cca872b298c1b392488723296c5078a4f13fe3e72085cb290f82042a0b9c0cf02e50b1e0ec82bd06ce305a085d1b302161b8437782c7164e29145918b0f065e298c4be94ca86eb181c7648ed685e73e7453842c781c6042c37091b50dde0b1c35a8b23164e2c3c5618a4515ee2abc582949506110a9e55385c91565042e1638b2716462b0c17986fb16521f2c00b82a7160a2c645228aaf13a619cc5128527148a0af464883791346269c4ba884307b206540c7810a854f0bcc1638b23164e2c6437d8b2915ee005c3e689d329060a9c19d8337865e1a7a153cb29002e2c143e69483148a2b0c19d8a250d322ba42be832f14c6024468b840b054d) (ReplayFast.packedGroup 6 0x170c2058acb145a00e45978b290db61f443e1847129062cd4481890717da251c68b829d065e29aa059c0310afa004c5858acb145a29347a385730c0a06148768d590aaa170c20580b3165e1b6c2838c34816715f42b98f47030a43b42aa842f1ab24b240098d7123e225ec59a87bf1642205c19f93110d0a0e2488489a8806315f401880b31e8e15cc0c290ed1ba102ce0188a4d18fa2c5c5168a850afa2b2c01c8013161610dc05980bb205a15542fb85eb01322cd457f80e7165e03fc55a81971a26040c535887d03024a4a07fc57d1a8a0f72073c5071a860c2205dc4370afa2c2c5658a2d081613242388d591216241c04c94451102251c07f8103018e065c2b88ab50c0a351475840b396521f3c3e185028063028401885c31dfe40b2050c57d1e8e15cc0c280b28063293463e8a2d0afa2b2c01c8013161610dc0188b2f0a0e11cc480890b120e2e2c4408947133e116c2198555013203fc06390f30ae100c621b8a4d18fa2c5c542857d006229ac19f8d451642267c03ecd0512b900c66b88b3500260cbc0c0802596424a549884013949a00945658013165e35c440a8b350062528c2c78b210d9201f418f8a85066a28b4122832f172a2ad45ab8b170cca02840848437133e2dcc4ae94830fa202240bd40a18a360a6a03ec025159629340098b2f0062528c59086c91ae22cd45358e2b0de62c5c0ec807d15de11040508a2d06522a140ae899f156a2574460909a81432cbca518b2115de110471586f3162e19940ec8d71166a1b2431b8a09139a27a401c8245064a2ad41bc80a108164b6457f80e705de0b6c5ad895d0175039e22088c51182258405dc4d11e2502863648c111d5901f65268a6b00262cbc0188e2b0de62c5c0ec8d71166a528c590858f004a2b2c03e8a2d012200e42058c1f1d5a08044ac8b6f150a23244d1832512d62ad4a4183790fa20bdc04480991d661f8a03ec03100262cbca518b211c561bcc58b8665149a07640128acb0d92163c6b88b3506760ca455a8a8506f2341433f88a712ba4b34234899e8063004c59788150062306403e8a6b235a32b40098b2f164200c40128a4d172a2c5c96a937903b21994756895106520aa4542407d95be004c5978d71166a46b457f85cd195a2c8401880251596293450489cd13d20c7c5428335065e2e545168ab5162e4b5401c866512ae173c31287211dc500c656f8013004a2b2c31b8a4d0b0616745778a2d00622c848d686c9048a2bfc0898d71166a173422086c9007228244f48325193a2ad448e8bc5280a2e2c78987a509a100c652680251596167451680390b0635f45778adf00262cbc6b88b35141227344f486e7017229ac9c380a518ee02ec70489271242102c44088c91342428c2a180d1150a0c9410c8ab5271e0de473c8ff507da07347488e350bbe1c5c3f14013804a2b2c5268b2900fa2c5c3e18b350062206455a80130b06163c2ce87b71afa2b7c5168357173e248c05d827d0d16102c050853e81772bbc5358c7717f2102c70440138062206455a8b2900fa2c5c3e18b35004a2b2c52686db02e200541248a6b0176004c38b80610e621b842188e091f9e1d1c697401396521f4405d824902e20054594807d162e009400986e105561a342318405086224d40e28715191631dc9bb8767206d004e12480e70eea2ca43e1948301762b7c59a803110322ad45358379149a05c40d88025141227344f48b21235a2bfc65685cd1f7a326c7d58ef11686268400983a10746027c05381d5124224b45778ba3082102ee594807d162e00c412487d101750e1658b86e10d0509260b8803100fa2c5c13e81e9070905c60188b2900fa2c5c124827d075a1f3c0b843ad8f7252720b8caff16521f0c1248031166a2b7c65685cd0f7205c21abcab506ae493a0b8cadf04fa00c403e8b17004a2b2c526868b0d1a102c0e6833502e23e5a13ec03110322ad4594807d162e1f0c59a80251596293438b80611eca1f3c37083350d0a2bfc5168adf0b9a2e7c8224249949a00c440c8ab5057a2ca403e8b170f862cd40128acb0db629ac1bc82490e2e01847b287330dc24cb49c78e0b1aee100c65c4249965201f458b87c30062293440c8ab5057a09243e88b3510322ad4535837901ce09f41c2c7b90d1909f60e68c17065248c2124ca2d16521f4459487c3166a29aca41824915be02947389194849300c4594807d162e02ee3dc936280632ca403e8b170f862cd40128acb149a1b6c50489cd13d202ec2c78bab164201840188aef088209241928329063e2ad45168a6b235a0de401c8aff0fa2520c073885304fa102c238890317da230470b923716a232a4910427d8d22153c0e685c316850926012807d162e02ec2c78bab164200c45778b29149a2a14100838502bb2a140ae8aca848b2a1457782450f461e9c845415d86760cbc5168e6b14d500c603e8b170176163c5d58b210eea2ca43e18b35004a29340098031150a0eb4100832f26ca29ac04882d71e621f4406390ed29060c347b3836f04922332018d1ad0b1e2eac3e1832509fe0c7c3e880d9084e10bc7f2815d131e00c487340bb96521f0c59a8adf017628b48d68aff195a173413e8325063e2ad464a8a6a84fb01f458b827d0b0646b457f8b2915be02ec51687c3166a0eb41978a6b1e52120a1d6ca4d17562c8454282011652)) (q (ReplayFast.packedGroup 6 0x46b45908aff195a08a47dc860b0a7e04fc428882d11f2021c0cc403195be1c5c345840b0062314209dc6b50db229347a880ba80c32c2c5978b3301fa2b7c319813b178a2cd459480e30e3e1c7438b8a09139a19043bd87770f5a26444ba896102d629ac0b78a2d267a214447c80610333119458b840b0a0a50441fa83ef0d362c820b7c32d016505ae5f682e9017504ee4a1898b0c821dec3d6410d97da0e02071cb3316162b2c5978f1b1322241c28386d7016603f459a8b2901c6102c23a846d132625244b0898b11e2230458b871f0e3a1c5c1e68a09139a27a408687d919fa191c2708165027621344288837072e216444c8893033200e452687cf15fe05ac34686e51642081421d81df1c46209c24c90950b7604641c1416b97da07b405dc7d1017504365948b2f16662b2c78d898b17da1f3c11440e3966a1c7c38e871701c62c2c5998acb1e36264c4a48991120e20fc4c58bed0a0e1b5c58b8b35079a28244e68cfd0c8e05943ef813b10a220dc47c88930332043456f86d7141227344f4868b0d22073411f8a4d00723cec23984e10565043658b89cd0a7236743458691007208fc52640fd966a2ccc58587b1131602e65f680b88167374c0598b35156a2ccc3d8898b17da414c5858d851ad102ce0598dd3165e2ca459a87190e3e1c7438b8acb156a2ccc07e87cf0c662b7c58b8b35156a28244e68aff195a4284535810d0d6a1b647a88a4c821b1eb45f98c5113160da41be8bc511e221344288fb9110623e40b583f1083d03f659a8719162e1c7c38e871716662c2c50489cd13d210b46949033184e1a445908a4d0d6a46b40e68b3b057a2bfc281899113262fcc4ba883f12920df41168c6903fe39fc2808db10c1632ca059cdd3156a2ccc5978b0b08ca1b5c3d6898b13262fb44a480b3162e03f438b8b29021a29ac0b791ad0d222bfc2818229081633f414e8365053636ec5168adf0bfa461a0b7cb0b0dae1eb44c8883f12ea2ad40e681ed149a0af47ee822d052a1f3c59a871f0e3a2c2c36b87ad1326252450489cd13d22bfc2818cfd18d2182c3048cb4821b2ccc3d6898b17da2cd41bc91ad045103f65998b0b1ba62cbc36b87ad13162fb405c8b3481672c2c5998dd3165e1b5c3d6898b17da2cd42328671156a141c4c889750e3204345dd8ccb056a0aec0ee92d50832102c4c9894910fe28244e689e916a21f7464f8a6b02860f442e1884d016622ec2ab828b230a02640b780fd1459077638c86d70f5a2644483898b17da254c236867b1a9a1a0427186690e9e2d440ee889d12dd0a6e2e28cfa84fb19a413dc2e510c9092641b8851110e20bc1f8816a848b19042808e3f0b6908a6281923a817702ec54f41c584f60554029417b8cce04646ef8e6109262d1a0b8ca2715622a046618aea82271be45f14109a19e469a071c7cf0a050096071830880272ca4009949b004a044c08483350ca235c40c08b3482270cbc5908013063e0cd494a93111c25042619a832f063e004c8d68a2d15de2a1455a8b0b1b76503c39d8da523a103fe262848681cf46b468a40e3a732268205ccd851cbd009607f8a6b065e03fc5358113145a004c5858acb004a2bbc5268ab5032e374c59a80b90212002c3708b2f1652039c34291cc8173004c6e98b3501fe29ac0898a2d004a293458b8c7d017205c40c08b2f0e32038a0b8c013004a374c59a8113145a2ad4585819715962bbc084cb2119d2397a05ccb3515de2b2c5858adf1afa204c319891d28be311c05c810881ff2ca417480fe82bb0b34028930e81c72b2c5858a4d156a038c6f441139652004c19a949a82132c848d6943a804b004c0128335252a46c2083c1071e6103fe009949a80c314fc018c7cf195900966e98031004a004c07f8a8505ae2b7c51680a50c662cd494a806129050096535832f004903fe192802480c30dbc7784025806228b455a802500262934585819715be2b2c01c806110f2040c0528112804b00c40098a4d01fe35c459a8b0b15be2a1489980b9004903fe5168ab515962cbc59487c301cf0af436d8b0b166a18cc339884116421c6458b86e1294101866b88b3515be2f147ec8112806329345658a2d0072004c585857d006201842b98f47018e18141928ab5032e387443d89451ae208a432140b3961630ec5974061806229345658a2d0072004c585843700c2102c0598b211e621b2406384711216220470e8325156902ee68b8a6a816700c4030840b086e15f45268a2d00262c2c22e80b31ae2351418f86e7156a29aca5981970ae2181459a8b0b28ea0c5c10d86270a063432059cacb00722cbc59486db0f9e11c43e189070a06251c192829c80c310dc2be8a4d159628b401c8013161640b44c1806101662cbc59487cf15fe1f0c59a86db0c02039c26682ab162d02ce2be8555013240b42e18031149a2b2c516803900262c2c6b880ff063e2cd455a8a6b032e040c89a8c9080c313fc018c57d145a2b2c5268a85006202cc21b81091642080405d898300c21bcc9aa4061949a2c84364803900262c2c5978b290a0e018423986911216073461540bb821202cc05d94451ab1042601886710afa004c5d5810916521f0c1c2832f104504260058d45067d02ee018842f084e02cc21b8a4d0afa004c81a80bb1ae247c459a87bf102e0cfc0058685164226a43e993108177) (ReplayFast.packedGroup 6 0x241c7618aca81f301c429c8bed06de00a43ef908d0972221406f88c105d203ec00e80f9044a073c6cb86370bc503e607d8bed211a1c641b787df110a2364082407180e200a407c8ade820b041409b91f9005606d47d688b4820b00745f6908d0e320dbc3ef84b9110a037c46c82d9106e21541148887113622e447981df0056023408240f981f600745f6836f01be236446082d924fa220c458802b01f20bc2082c1b5245103e65f6838106de1f7c84688d905b214f404f88f3023a05a407c40fb86de23046a840f9a4f230f40e981c080e32fb41b7802904dd01be5f6836f0fbe174c84684b901be236416c82a902ed00a65f6836f0f961f7c01487c900e100be75092788053230416c8bed03ba01bc07c8baf06de1f7c6cb80df211a12e45c882690096259c42886370a72178c01489e715620814392402997da0dbc3ef88c11b2e037c16c8baf211a12e45c8826910aa22e446c802900570dbc16c835523f20a3c750402997da423446081dd020a2e44134836f0fbe365c46c82d9175e12e406f883710da215445c82f10a72079c38c86370bc6226c02588fb0b6623cc0b781b9005e377c2108029005500be1b788c117da077407c8105211a2e4413487df1b2e236416c8baf0972037c41b886d10aa22e4178853903ce2fec017889b02de1b643d8899510862644483883f0e3220b445080990cd604ec761829121ee0af476c83d9074203ec10742919556016c550402f97da42344608b9104d20dbc3ef8d970972037c16c8baf10aa226c0b7802f07f63a4a0bbc22911e505ae405876d0fee1dac71781a50cbe372406040f981f204160cc921681f31f240ee816b249623041b782d917da01bc178809917222ebc40587cb01be23645918af713c646f484687df110a12e42e18d9700e20414428805b17f60aa47b38ac311e62ba436b87b1037226444c4882f120e311c07c416b91820dbc16c8bed03ba01bc178809917222ebc3e580df11b20a0c3e48b2315ee278c8de908d0fbe22147de84b91b2e01c441b885510a2016c43688b905522b0c75081e711e60d640dc82290f62377c01c899107f604ec0b541058b8601c47848a2480df2fb4846871700de04145f6836f0fbe423425c877501be230416c88f3175e365c1488cd71dcd04165f6836f0fbe170c0ee88070f9623643eb82d9020a3734553852f0b662a941aa861f0af22f841ce94470cba447c28a81771e6904165f6836f0fbe423425c81dd0c6e037c46c88c105b204146528baf05e2365c134853d0bc621444eb82a8820b2fb41b787df0b86077440385390556187c2bc8be10cba05dc0828f668557077431b8bed06de1f7c84684b901be236446082d9194a2ebc6cb82690bc6214429789d9055105663328ae480df07743e580df11b223045f6836f05b201bc3e4808915ee278c4e38b0f12d61f8c5c88a450ba2174c0ed88510552503437581fd1fbd01be460836f00de07346a8406f83ba201c03783bb077238bc92583230a2a1d7c16483e30f2e197c33090e70dea1a448058405080613ea037c1dd100e1f5c15592ad243a1ff43af806f0d221a3440381a51b921f2c3c8878f1b6a197c330854902b10aae71a81dd100e187c925876123ea0b1428e86490c9e1e6435a869103ba1f2c0cc840b0f922c9457b8ae916322b0c2978fa30f650aa62d98e23036a47e20eec36f17da07743ef429b8a0e367214ac7cb22910816460836f05b2329466b8f54833306641028bed211a0a2e3e48088845309a48a7816e833306648d6820517da0dbc3eb8b17002642341148719165e1c047154199a35a2fb41b7819915fe09be7de8ade848b1c041eb4199a35a2fb43eb8017033108fe9c2947483bb1f2c0ee420591822fb4102908d1a322e42102cbed06de1bec00991ad0fbe005c0eec7c913a5074e02e811c83334f0c68b40df81be281c5f6836f235a27ec5dc8a09002e27f206fc8c106de0b640cc80990092011402b8059008e01540ee935b05ea074c4e889ab11b22fb484687df01be19d447987cf13f616cc71188b5127506661b78bed047e27ec5dc89fd11820124022805700b2011c02a81dd26b606644fb82d917220914479852f040a27e2122c675211908fe0ee8bed211a1f3c06f42059e223d9a0eecbed211a1c5c0cc89f711822e445b881cd081610b434686b50f5e264448389f482d7241c0b5419997da345c2e682ec82df19d478e405b885a16342aa402b86de0b641788099172207346478bfb12d632a411282e91db63a4c44889d713be05bc01587b319c61ad45c289d48057277402d802b005e26444c9890710fe04040b589d5085a06742c6855082df18dc0e78bb90f96276a0b5c6dd08e104ee1f98e5a81ff170c68740fd9a662ad2071c5010c12190205dcd41175a061407740b9965e00c459e898b16162cd45978719017100c65998b2f162e03f438b8b2901c600c46948b2104de1c5c8d685031a522c84216869120662cd44d080ff0af63bdc4c1860100a202ec0f4806081ff140c57f8b3516662c2c4e68aef1b76503c69f8b3b127216dc4a2871f0e3a262462380730cd619b4747824480c315ec8c28ef70aaa260c01f806300a6113407f403181c62c5c59a80fd16522cbc38f871d0e2e2ccc5858a09139a27a456f8633131a25144b989a100c21ec44c58991178a258409d80310dc6))) (q (q (ReplayFast.packedGroup 6 0x11409b8cb4895f04dc0228f68851304dc0228288892b01149064493826e0114563448b808a49f2243c0451695120e09b8cc488eb0114904446d826e3782234c04522c1113609b890c887704dc7d04431826e01147774423826e462a210c137008a3c0a1c1c045070501d609b80748837011409b9198883304dc0228dde8827011487e4411808a43d21fac1371c450fce022903087df04dc25841d7826e01140eb43e3808a04dc471425f826e097a1f0c1371ec50f760228b7687af01147af43d1808a3cf21e0c1371c4d0ef602285e2875b04dc6d84009826e00221d2c13710610e4e09b882a871304dc4174385826e209a1c0c137008a2d1a1bec137008a21721abc045026e2162191c137008a20e217ac045106d0bce02288548097011402542ed808a2142175c04510590b76022884c85a3011470a42139552084c55242c3865e073a155cc2d19f10aa62208c4885333dac3ed4291a74e3884520428f8e2a12fc987426f8ec2447a122c6e923cd0906873858d22b1087e8738f66841b45fc359420b95be2cbc58b85cd193d06ae0d58daa840b390c33041fb8c3a135a0f3d22b18cd074e37884550b12237a0bbc6db205d05be315926c82d3147437a8f5a828315ec626413793c61f244f4411d802e000a08bc6e918fd04161798ab881f7219c52e40f9a65613ac3cf405d80ba2a0a06fc561091624ac4968b4d17da251467a8abb06122afa02ed0a514f501661189188807b1c645804019808a0064425803c80af14547174055835a155c217839305fd0126381851d0586492c79f83c105961d7c71781a51b6a281432f404780022f4a022c05900ae01540248045008e01749ae40b78846153a038c72700e23b3a04dc70f0d5902363e4800280e31d443e78715097a4384716406f81da455a02ec7c91411016e14c86cb165d01063c08d6d27e100be24a81fb1846138c22440298052174c2e8885480531f7c3ed837d0e422152009c05321ce301a001c02f0052004c19c8ab5101a2cd4001837915be46b457f8fbd134239cc9794029802600a40178339156a203459a800306f20ba42cc8225139a27a402d8327165e2a1405b82d7162e1c6419e8a2d16a23e544d080990136233c77d8041164251cc577937f01a23d5c1d2830d1cc2228410640418006004c014802f06722ad44068b3500b62cbc05b8b170e322d444d08d47064e2a1416b83791f2a02642cc8d011a9900be02e8013064e2a1401486fb067a28b4020802f0b062bbc0688dd3166a2b7c5658333067229ac55a82d706f232da02ec04115be00a400992d500ba1bbc199833d07ae0ce41938a6b145a160c55a8a8505ae2bbc94b8f5880bb2c5c0208acb00522c848d686bb0cca32b402e8aef0b0601bc5978b2900822b7c565801306660cf45358a2d287e0ef2037c2450025017602091ad195a2c5c59086651596004c220833300ba29aa020c02900e2206455a880f166a016c5948b2f0b1e004c037833314d601045a98683162d0106009802900de0c9c542833314d601c440c8ab5101e2cd402d8b2900822684461909b039a1a340148071101e2cd4009833d145a0ccc5358327150a0b5c4d088c31b32206455a837917f6426c4d18975119e351c33b805b165e08944e689e914122c5c00893830e32076c2098aef281e3dfc45080d1043e083483f406f805201c440c8ab5101e2cd433b805b165e2b2c00986b50df61bbc58b801116421c64577940f00de29ac07c808d01bd03e602d8b2f165204b497c408d80b600a400986fb00222bbc5658677165e01c44078b35162e1c6435a940f0dde2c840378a6b10322ad44e68a09134250f481340718cee00a402d858f1596004c3df83330df61bbc5358b1700222c843328aef281e01c202dc0290b1e3fdc009404180822b2c33b805b0ce200a40088aef281e023400140df866228b2046c05b16421994038c44100b901be33284410052004c11289cd13d2203c40c8b35156a0bac5a8837912ba26844f98c231a8e3d5c7a4867b05ae0b74207820a80bb004c19e8327145a3b94542404180b619c4014801115de1c5c009833d0dde0c9c199901f17ce50c45168041150a29ac55a82d1166a034416b8b511a2226840e688cf286e090202dc0290b1e2c5c5948f650c1a1a141c2402f87ae004a014cb2900260ce455a8d71166a2c2c3e78503005e28b4014819714d60c9c1bc918f0f2500be19e801280530ccc009400380260ccc535400180520004460836f05b20bc407d8a4d1c0a25ac00e802b01be2fb484681410fbd0006112805d00020174112802901f6007406f88d917da0dbc16c8b0b177242343ef8269097220dc114888711e6016c0178003036a489a02ec8c117da0dbc6cb87de80b72fb41b787df01f6236493c8c3d036a16cc017c0fb17da4234134836f0fbe12e406f801d10aa22e441b888711b20b6449d808d023a01740b4802e80030b6406f80fb003a2fb41b787df211a12e411488f304d2215445c863711b22304178853d0bc6016c2d980011275016e07d8bed211a09a41b787df0972007406f806f022d00ae460836f1aa203e446c8bed06de066401488850fbe423425c80df0ba6007442a88b9005604642d9889b106e21b403885390e32230416c82e911e605bc1128b33039e27a458b86d91d260bc44bb83fb027602640f3899100b6) (ReplayFast.packedGroup 6 0x15d2041c33b00b2393c30a829d0006016437687c9066a175c3e687ef0d5648dc21b8ae9134224b476f40598322000c29c8059283e20043ac86e70ad20cf41f287fd270a16fc3f4405980060a742eb8059067a020a02cc7c90eea162c19d8059050a1db43df86ad28ca1fc410b85048107000c3e687c9053a1f2c2e585290bae037c19d91d501062ba44d08df5125a1fbc6c38fec81bf1dd402f829d0bae1ad437080891bfa43c2041c5390c2a1dd402f829d00061f2c2e585290bae1f5c0448c7101be117c32b93f90105064600187f30321134e62a892b1dbd037e29c87d701be117a142c6ef0dc2017c087897109a5064619d829d00061954727833d0322507c2ef87cd0f96172c29485d70ce626844d1892d12ea0cf472787cb0f921fe414284d38d6a1b842ff42858b961efc355858b086e3fb457441918f9a1d64373833b050a0642041c29d00061f2c2e585290bae14e47a193151342266c4d283f7124223744a485410a7e16dc80980830956134a2ffc0890bfd1a0e3b5876d1c5e45347f3468184e60c5622e83150aed19fe81e853e8cf71f3491b46778bae515467a44678a52175c7de89a11336269449088dd129214fc2da80e3278233d41f884668ce71f248ea444b9dbe2ff422590bc8cbb056476f8bfd217a3a3c1ff844a8caf175c5588aab1f062a8232ac32900061f2432a8325155d195618f80030f9a0f3414e85d700061f2c91b89a1124214e43e4944c826b29540528a168237020c09a811a8ca7293c6488a6e8ca3513c4d040f781ee297a326ca0f14b2293c62a892b1f7d0d2629c90570b950a768a5800282cb1f2c001402b8eea17141e6839f005605945f586450f860d2451b912111da25243e0829c86931dd402f85c51a76251c4ba946082cb0f341a48a0d1bb61914843929a80570e7c1e6877505be0d242e285290ca226b450b83330a0e283c1b38f41014e35c432293ed1dd600ac3c9892102ca182447390670c9919461cf8beb0c95193e2b686448c9b10c41e9464b9ae21912324c3390dc22f9c45243758d9e24bc4968975128a0dd438d89b28c7f1424025891a80fb199403e8cf68c7730b4693463985424eaa317c3251002005c3ac8c6521821fa422cc459024118ae40080170dce1d6462b86ad00fe4cac11c87e88ad320043ac8c190ffa15a463241dd944e2c1c5758a8114ca3e740ee892a87b70f6c583462788620f6209bc09f014e04da312ca3f0bee28ea30ac6150bee2ba43e787c91b7517de30380030f96172a06ec039282617dc06e4615a2963a0a07cc2cb0dd603e4355460d8d8e03543d945ff99be333451b45fd96662b2c5908a2d149a2a1410091288bf72bb45728aeb15de0c248f245f790e60df2246c4530a2612322f9c6e90eb2045c8a945f1a5a242c22f7c7191f99163e816858f1ab117ae49089a11a2e11aa2f1c8050005177e3e4805e8b9745242e545cf8dc20cbc5d583390fee37ac69791b9080638222e5c7ab00062bea2dfc06d00d218ba181c7a71716311c18145bd80da1db43ca45bba8561a322d8c6df00e104e6849855680cf04041ab813900cd064e7638941032516ae7a5807b20ca207a2cece771a822eb4374875b1b2503760cb8e1d01ba040a2ccca71142e2ae455e93071541163e9198f308b1339145154583809623ea264c4c91e0a02822bfc1b503c115b63e080028aa318b41ab45498c5645c22a1c06d0ebe4c7a29ecabf155624f469b8fb68a4f018c2a9451180da01a49c844b197ca45bc408833e87b7440c57543bd95e62e4c53d43999b82293a1aec35d1469042e08581e486c30d84367894e86c3291c35e8b1a86bf116c6f2435d95421b6c558434199862ae211ac8010eb208d49f184eb28cd0a8e14b84b084e70f147ba42718af23f4212aca050aad08ee05f92c300a5078e0f686fd1d31061e37a8e988287050c1de414b81a23032098d1171a1d043e04487da81c3043c11d834081672ccc58b895b164101563a5933a809b16f42dc83f50b960bb201bc45d08b600dc03180bf0a2207a4151868f0d2201a43538f65290a0d7c139403788ba116c0268055006e1b8437280b3018a03842b58555068a10bc34391ce8167116c0268055012e0d840598557029a16fc09840b3809a117422d842f029609c202ad0cf23b9013622e81e905460bfc02a83db00d2060c0c38d7306ba0e642b882710af215fc02681e3290a08641a2404d809a09543e487131c6a02ca288c0630a960a8c0c181870ae10a8e7178c1b05465212138c05303de116c17f91d300aa473c138827f27ea33e48d686e10d4e1a8c8fe930f0faa45a43fd83450afe141607085708297025c0a5811f05fe1a1c01b43e18f4a26245aa80d507c20a5c1be45039312311c4c8896106070c0c2b24501a3c22b9a1d2c3a5110d0dde1bb939e89ef29642978a5a82b3056457344ef94b229540228a0e826f0e1416e40458d92110410080d1195e2ec449987a51f0d010609b8045008100a602280288453011411444e1808a3b9a26fc0451b8d092609b8045049105ee09b804502f5001609b80450009033e09b8045019d0dd609b804506e9021e09b8045010d0ace02281370565135e09b80451cf5063609b818c899b011409b8e90898f04dc0229426898b04dc022887481ab04dc02280d4897f011409b8b74897b04dc02286a88963)) (q (ReplayFast.packedGroup 6 0x96506948b14690026041800300120cec29c87c90f961f3421a4009801200ac00187cb053a175c29c87d7004a51743e6858b22ca04347cd4025814e00ac00580030f96172c14e811b01ee03d4a0f833d25d601142ad85d70cf60b5c29485d71342268c49088a91186233c4448975243619ac3368025154228d4833839b026e1502012c2d70bae0de49cd809f072621240128677146e00ec67740f78236029c004865500061f2c2e58529053a175c29c80f705ae2ffc0ac810d1341056629c85290bae32446cd87db15422ac450a94530e2e1c7428386c11e1a2f3449181cd0452241c75e86908237029c004865500061f2c2e58529053a175c29c80e9067e089407b82d7021a26846488d9b0fb626dc50a8f0d179a2ac438e8228821b000c3e585cb053a24846f98bdc81ef194c61292b481d31be4a0f833d0f92017c53f82d7155e32441bc89a3185225d40e6868d148a1c5c9b940a7801601669818002808b19548c18002804b21c4304860b0702036c79c40098012002c32a8003122600943e68d5a804b000c3e585cb0a520a742eb888913421f34a41836f05161f8a004c02b0016195400187cb0b9614a414e85d7149e29844d892b314be002453288010f9a357485f942e801314a42eb83090e321adc01289a1134642dc4aa81b712be25d414382e3082a1074004839309aa24441c0860b09324c52015c00b0caa000c3e585cb0a520a742eb87d70c2a011407a80e900561dd402c80a7149e29844d892b314be0c2438c90bb0d6e26844d1899b262a24b421d82870606136c307837c814f14a42eb80a71342266c4d28921125a23744a488610a823f4c5b08fd50b6a16dc67a8643139203dc0b088892642046c16d83a481ef3b7c5b083ff0895029e2eb8c9106122c344e182d3014d016653a8a590bf6056499c402b808a0164015833b154900ae02c8045283e03a432a800b0c2a000c14e85d701ee06443e585cb0a520cf419d8a35155629bc4db802a81ef298452f932716be295202cc045283e03a407a86550016000c3e585cb0a520a742eb80f7021a29844d8932700b22952086c29d0016185400187cb0b9614a42eb8c9106f20d246c689a1133626946858921125a23744a4818f1fa616d42db90bd1abe4f0426d865d0a164c8448a8883023503de53a8a5902b23a6a074c0e92602000a074c671008a002c30a80030f96172c14e808301ee0434074819186762ab2086c655001629f416b89c5053a03d400187cb0b96175c29c941f264e0cf4560833b14862ab482b8d8d06f230dc002809f087230a44a18e0f099903de041829d008a03d430a80030f96172c2eb80f70552006c02c40f7853a19c407a865500061f2c2e585290bae03dca0f932714e226e419d82d71542324400289a11256250c490821681ef19c407a80030f96172c14e80e9014e0cec4db40a78a52175c0538bc517da23c4086853f110a3e242da83f10b06107a053c5290bae24ac4a180a70a8224844d08d3f110a3712053c5d7128624ac0538dc506fe119a074c37908cd020e2a3800280b33fc416980051255011632a800b0c2a000c3e585cb0a520a742eb80590106293c53089b114b24d247df80d123e624ac4998bc511e223542a0853f0b6a02741f884ab01d219c419c8a2f008a080422682e1061903a600187cb0b960a742eb86150a52016432a8083149e29647df892b11e216d45e2853f09561504051809d12a64d248f989b1001629849598a5f11e64cc4170824906723a94517408380b2000c3e585cb1e5211aa02ec3bd15c901665ee800280570b5c29886651f16076447988630f5221949718447114e24ac4ae8b6f1192247420e860f2646471c1f1400b8caa016404180e9067e000c402805d0016195400187c9011203a404180590a7200ac30a87cb0b9614a414e85d71e8626844d28921125a252429f8641081613f487c84371302286c6f98a5880bb017401580590a7216843df405d81d2002c04180590a7200ac30a865500061f2c2e58529053a175c3eb86e70dda48f476e805d032206bc07b41918bae285c7c18a2081d30cbc00580590a7200ac30a865500061f2c14e85d70f92074a005c0030f92000c3708285065e002c04180590a7200ac30a86550f96172c294829d0bae03a4205853f123a2f146238943032103a63eb85d70d1e4e2c0f487db18c2269421b894909a603a2142c02b050a14e40018805202e1b8402c86150caa1f2c2e5829d0bae19342f5864d0ce214e429485d70a7e4ad46f9840b05ae286ca088c550e2e24ac4a1844b21710a1604180590caa0cfa041c0590a7200ac30a865500061f2c2e58529053a175c37780830ce20ce419991f30c9a52a46488a11143626844d282d7124224b44a4821788962222041c0030f92016429c802b0c2a19543e5829d0bae020c19781d3821e26844d2892d12920646929884701d1020e00187c9011201643e5829d0a7219447a1402b81061bbc27c808300060ce402c862b06661f3432a80030f96172c14e85390fae520c8b29489268a42fc0158e4081bf1d642b483bb07721fec632914301de4502041c0030f96020c3e694830f9214e402c833681071f5c001865500b200fc041862b0f960a742eb87c90f9a47541e7948881071bb4729858708aa200416a40598006016419a86ed0b3e353c19d808303a6) (q (ReplayFast.packedGroup 6 0x16ec63b83798a2208721a1ca1f15c60344734834286ef04bc19f4363954a3e7450a4347941a3e7451d43438c2a0b5668d8ae2814315f416a85550866100c05043118c82190c283884e81b724b47ce8a24815737d419f40859546295c6558377010a36b4055886901b50c1e9fe83a70f250bde69e907085ab15f46e842d391ce4142167cbed1b0a2c12152ca53145e283c70f8a548037006c00e82f684ab0e7c6538eb7239504de0018b32810b021409b4253a00e42c211fc0c7199d08f634e86a10cd6112211bc7c1039d08463a4842083e3022482941eb8a3a16045e341c5807202b20d1c51d100e17ca05bc0b70a4d067e28e86f50f3d05fe28187b282ab206c28a851b1c5e449c95683b9058a48b20a9d3fd033905366a08bad1ece1884876413fa2922bfa09cc13f0705049637e90e481e719b41c440e196421f2c57a404f8ff2013a057cacf258a0024079404fa74a446c1e183bb02f2060c0bf86e30d56113c21b9181042200c460e8d7d0f9208fc3e5804f16720cc48cd8479012e0ccc3e087f301323f1c3308b25278624a2027c7c9274a446c1e183bb02f2060c37186ab089e46041088031183a35f411f87cb009e0cf43e081250856466c23c80e1013202bc11c860300a6196c9f393c3164a1ec44948bb2824b46043719038809f1aac21b87c107760f0c6be87cb073a013c00b8fc701e629a45768a2b1506429c5b240f3a17e487c0f588b70f62262c5f680011f7a296a027cacf009e0024322404fa2ca4f0c85f92c525ee07ac850839880631b8c613842d0e2e45d487285930b2a026c5e4912300621cbc7b2804f02a63dc484f80f3073a1f240a640f382a6013c3718c27013600c47b280f30e4e1cbc2168bc921ca16542c9918d22ea1a3c38b8125103a04e20a9c6e3184e00c4393842d08121c440d14139a2463dc484f8153029a05548c741258f9200c2027c03101361b8c613870f165500c604d9123085a1b8c8728593231a4f146138671024a441484f804f02723dc43e68d75006104e6371842d01360494347844f03e208dc8af404f81361b8c613842d278a0494882909f2246013c09c86e3047e0e748728595085a026c5e48c27278a0494882909f1d7602642c9918d22ea1c5c9b58d750b821f543fc8e63274a446c1dd819f2625068e04d86e3085a1a3c22781f1046e1aba09cc09b0dc6309c21693c5024a441484f91230346013e027934b1ee21f1409c840883471b8c8728595085a026c5e48c27278a0494882909f013208942c9918d22ea1a3c0e6871708ca19c40298d751e4612a465090bf00621f2c8c1819f166229a45768a2b16122a7457e883b034614bc0688e9703260dac00c419f833e2684487419f980a1ec49ff4155847a0faa0a6c5c309760b54a3587da824b1b8c613809b185a03cc8728593085a2f2439a88ff224616548ba93c50e2e053c737814d024a05542278f71023e472484f8097217e170c2f680c713ca060c3ea875921b6460c8a381f7061a233446a8bed132a1f8416a415581361b8c216868f184e4f8c8af878b1b4504963e9813908123dc4092809703060d8a0a6d22b223504e627884a481e70554502909e81371b8c87285950b2610b43478139013607a41a1409b8272026c3719175231a43942c98595085a382c6138c2d017e155c1a282d3029a49ac3938735278a053c18380970faa03cc1d8838a82731b8c613809b185a10b40cf81390eb227bc70593e3190a38bc05f844f2391067e3718c2701361c9c6168735085a4f1409c8e0b017e49ac2ab87d5029a053c1c58311077e48ac86d414f854a094a09cc6e3184e026c61690e50b2a164c216868f03d20864644834721b6444c71783b5033e1e243c6900304aa0faa04dc6e321ca165401f8593085a4f143478c2703e2026c39f872f0e8235bc2ab80bf1ee207140a787c102721dc41a387e7053e0ecc1f541398dc643942c98c2701361d0421693c51ade155c05f868f039a05143e390bf06f1026e37190e50b2a00fc0f88593231a10b49e2868f184e026c0f481390f924734387881d017e155c5028153029a025c356831322fe0b3c1f5834483e3463421686e3184e506420484e9264904e6371842d0d1e07a49e28c27220a4d2c2ab936b0812018a04dc6e321ca165421693c50d1e309c0f88e0b013644149a5813881371b8c04d8c2686f302645ec8b3286df013c2bc898e86931d443cd4337830a3bca181c5c919f90b8e4ce80bf1ec10a162e8828485c3528c3e4949a85b7460c54242d78eca154a16ac7b116610b4e3ac90db22fe08742df9146812b1b7c71a875901290aa674f8a3c851712dc2704285927226842564263932a210c4c48b55074e4ff41ea41638ef2021c1e9816307b109267458c0c842f160410b407180e21d440e442298e3e098c3ee421788aa1ba4669920f018a15ca0f5ca2915362b6c57d8f2914cd0396586833d01ca0cd45218d1314c1074e37a842d0b1a14740b0848f03d600fa0c8c5c322a905862c690e71d2905668a88002826f0204185411b9c5e18745e3410d8e3a2c8a07bc6e11149029e3708be9064a1922004c11d0011027e52c8ae514761b4c5524083a83e28347a78a20808b0cd4512403b803e006c2a2402b97da19ca005c7cd0005002600187cd0012000c19783330016195414e94830f92175c97789a127bd) (ReplayFast.packedGroup 6 0x38434a818d0016191490f802d008a15f414e811d23621f2c09f85c9177226844d3895f1086064c2a4827306524f1c92f86650d6e255420589830aaa062479184372771064e022818103322a820c6c02d008a060408e800b29060c9c194803f03ca0b4c0e740e1808a45bc07040dba5fe2b7a022c045077e0e2c06d41078c8a03863e0809a81b70c9c04d40cb86ce0b6449088c30a7e395c6fc82ee808b0c9c022409f9dda1912022c3290089013620c804c808b41c40c0811d0016036c864809f053a060406d8a0f032e00b45328a2f008a298436189b10bee002ca4187cb027e041c27b81932922297c95980e111d223b4454892d12be25245d1862d1fde158c7608445019611a41688fea81c30af414e800b29060a9449b40db853a027c2fb8181008a00b4005948305b20d9c00187cb027e041c06d852f292226bc5218a0d148e29040cb88570cca512444489690326252447484471d82189a06dc09f03020114016800b29061f2c09f81070a5e524407080db16363c9458840e194463c9451040db853a002ca4183671c02239c000864a813f01140168181053a002ca4187ab14b2286c5528a3b15d60d9c09b8e01020e23a4a4888c312962b92022c0450137002ca418083823a06040e74045805a060414e811d0016520c3e5813f008a0ca46ec809b0ffe1914a0f921f0c2a1724900809f1336269c29788dd10863b1c9e38083273a294a041c00b290600b40c09201134e210c90f829d010628bc7008a0e810704740c0800b243e00b4a419201134e210c9e389a512922684461829d05b230a40418baf1d96076c1d0818c808b0ca43e487c1005a1f2c09f8181053a047400594830c8a507c90f86150b922abc1888943129a011400088431c0228ba016c0031ae2191414e87cb027e172400481810016520c0168a57154600045a188cd11ce036c16d83bb1ac636cc19e82271471036e07080031ae2191414e87cb027e1724194833528e618aa016c0e100062004373912517ca00b419383b4805b35c4322811d01c21b9c001880117ca04bc89287c9053a1f2c09f85c90302002c90f948305b60ddc2cc8235005a1f8c4d089a701b6210c50d90b11549038600183c3224a03842be859703020a7417d907081c335c4322829d0f9604fc2e483c3224a0604005921f28ba353c38080e1079e1f2404487e31342233c3fa852f24310f3e0c0829d02b20ca417d43c39ae219140048181023a002ca4187ab14ae46b49e18aa311560b644d088c3026e0f0c1dd83cf28ba0c9c72b43cf9ae219140048aa3023a060452b91ad2786002ca4188ab1342230c3d5813707860cd41dd8587064e03821e1c00b290635c43228001125646b400483c30b16167c39b8dbf24250f0e6b886450012002ca41945d067a4a8c569408d811a2b0a18fc05f0c8a46d4004902f156d06060c0808d163246b418f813e86670024327431f863e0cca1dfc08d15ad0cce199808d148a0b6c0059483011a48fc005948305b60b7c046829d16d223345f68d710c8a17249ef4335823a00240059483154622ac4d28949053a28640cb86150c85013602685c70b7106062b6831f06660cd40c080030f9604fc8a880258c8a0a742e482db023a002ca419489004a421c45543bb8c8a002408e800b2906481456743b98f96522c09f4181830219121dac6e70c5d0ece58287c9026d0a7608e829c8763002c8d84107823a0bec5718b03157a297430a84410f9604fc297800b29061584495810716090bee98183b114b2286c0cb87cb023a002ca418d710c8a0bec30a8ea287631f2c09f8607076211041d98a0f1ae2363432243b38f9604fc0cb8ce90c950ec6303800b2906295450b8d7106ce065c89e864485a705642ad805907360b6c0ccc11d0652002ca4180e10f921f04322836914c6066416943a7a7d2000a152c3691b9d041e00087c30c890396981813681c335c4322800901c2041c0728ad4820f35c432280dd01c203962be945d00050376004855b023a002ca418aa315a228e48d68ab71b221b2445589a1134a269c43d88cf120a2524421923905b60ca450c803921d6465c06e40e19ae21914004811d0016520c0708aa315a228e48d68ad515a6364445589a11186233c4a59239054a295a070cd710c8a0474005948301ca0cd40838aad1606288c070948b054b0c7c16d410781ca156c18f82db0736000a072cd710c8a156c08e800b243e039452e8a6121921f2c09f839b17720b6c4d0832909fe21ec79880c7054903966b8864502b2156c3d583a705b60cfc08385c3026e0e6c3e480e4874f002ca418d710c8a000443c8159023a0ca427f840b1e62031c1d383b30762290c5118e1f15810ece5208a211c3e2afa1d8c30100160474a418f2b167e512a1d3cb03147e3cac58043a58f9e04fa1cdc7c907360e9457440918afa2f9419e8333020e1bec2648090874b16141d2916f1489041e2be8553205a041c2c743a5802e1f2c09f8aaf160a19142e48a450016520c1cf86450afa0ccc19e809114c64bc4798439b8f92373c1cd801716090e6e574839b0afa0e94512833b155d011600594830002011453143a58016520c3e5813f24720da44668931226e507ca2e8088873715f4100800b290603d42f88aaf065e298c04880011e622334a3f4399a35a04fa1c9c7c1026d0e2e0048dce86ff))))) (q (q (q (ReplayFast.packedGroup 6 0x2c048808a5d143e2c140ec94250f863004322402d8032002ca418819100a073a012c019064a006419d87ab003602341c980191cca0b6c005948305be18dc32280252922000c3e5813f065e14bc2e49201134224b44448f9d077a199451140258032002ca418dd9100a0b0a00dc3390033002ca4187ab023a0a740c0804505b6016401282250036294c552821301222854068802d154200645519351026e1f2c09f87ff1faa1914041c001125500660688cd9035e02942ea836b06da0064725402d8f5604dc3e587c1053a016400d802d1562141c08e82130302294c00594830c8a0a9c775401b804a0cf400d408187362b9a00dc01b053a00b40c080590016520c022811d0f5604dc3e5941f027e02041b382db073e009450d92e51b5a065c47388ed04aa00044a486450ffe4d4455c85af087d006e02282db0102002ca4183670106230c00d88cf053a06043d581370f9604fc1cf90bf0bee41f42978db9010a0244511820708e9024619e8024810b002ca41804505b60e7c04188cf1b7207dc3d581370f9604fc297829d0bee24b401286ef1741020e3d5813700160a74040948306ce1f2c09f89a11772373a040c18100b2296402282db0016520c1cf8025217e0a743d581370f960cf41c840258136020c02c8045005a060414e800b0f9604fca0f80250102021433880310dc202ac63b87ff1c121914213921f0b920dfc38b913711ce250ca438f7d14b204a455240858016520c0168181283e02145298a35155625f46e74085805a0604a0f808514be28bc0708dce810b00b40c080590016520c022811d0f96507c14e82db073e04fc85f8367010a392449e83d31476189452089af05760ad429787c10c8a4f242e4931922ee3c3c334817a810b002ca4188e70002373a040d303004b00b40c080590016520c022811d0f96507c09f80830a720b6c14e86950f8219148f68f53243e18542e4800120e24c1c46588e7004a020407493a88107041c04d87cb026a04fa02cc09101060164042818100160114016948301ba19143e1941f0d2a0e54557405980b2020c0168181012202bc2c5941f01361f2c09f810b0dc251e4a5286450ec6036c557410b812202140168c710f92042a09ac00901b62a8a085c7cb027e020c042802d053a1f0418f40af8302024402281450106021400590bf05b600b414e811d290602bc1cf8367235e3b2c47488c31cae341c37080cb85825162057c181012201140a28083010a0b6c0168aa315622a8450a8a3500122f0c3228aab0f8a032c09f40918006020c02287cb0f820cf41dd408382b202142ad804505b600b408e80af0d2a0e6c041916f10460242041c00b2906011416d80af010a156c34a839b010502be02c810b015e19c42be80850ab601140c0811d17561b84746916708b604d409f81290c8a45bc2588c4b05ae00842a68d6f0bf21fac9d881748253002ca41804505b60d9c1cf8181217e00b414e80010b92522c3c988cd11ce4e6c61481f5283e063c49e837b036a227c0ef8129112e21bc77a4135805a04743e59334821706040a240af808a0b6c0168181053a04740059483015e2984085916f0dde0cf432294710772283a085c18114be00b45328a2f01c219143e1818114c5038602282db0016520c1cf8181243e17ba057c0af074e0a7402282db010a1eac8b78645026e1f2c09f85c92736026419e80a0815f00b4a0f804505b6002ca418367073e0214016829d0f563b6447488c3129614f42ef8136810b06040058045217e0b6c0169483010a51cc838839f0216044ca0f80af14c22c341638a42815f00b40c08045010a0384085833f283e03d408980af28e641c429c87cb027e373c040c04505b60a740c0800b29060e7c85f802d243e17245dc900f05ee1e4c498939b13422ffc04081951482230c3fa853508d9042e0c08085008a0b6c05780e128e641c40059483073e1f2c09f8587217e00b414e811d0ffe191401291ed243e1724778941f02163eac04c8a43148215541b086652255038605780e107162a8a070c085015e1f2c09f8dcf01b7011416d800b29060e7c0168181053a00242e48ad914ae3eac51c40858016520c05787cb027e156c0c08045217e0b6c14e93530c8a002490f85c9177226844d388c3119e210c06d920514ae2a8c17883070109036e14e800b015e4d4c0c08645243e1f2c09f8bb9134e210c4d088cf11861c142c38045217e0b6ca41833d21662e4483882f1039a0e7c80a8cc11b6602640fb80c7055e155423e8b9c815f060408e800b2906073c057802d023a1c14a3840af808a002c918811d0302520c0e7833d235a35c4057404586660112065c29d0b8a00b400486450f86017c37081810196294c52a8a2f2942283a065c29d0b8a14a40c08539005a002ca4182d917fe032c50a9453154228d41ae80a5179a247c49185071e820754304860b12ea241c3c1836d0565032e16c853906ce032c7a08973014a04d47db8a0c808b01140168181053a0474005948301b603840c48a5715462b5416c836706520c9ca398a19244628e455b926711d223ac45488c3120a25d41828e5683130114001818922f21a0c7a38b830d021ff422d80ed018a36a43dc8fb28313000c06d930281c300b4a0f40db864e060408e800b2906073c06d84650d2a01140c0819902b1036e06d83270302) (ReplayFast.packedGroup 6 0x36c51541878f62262c5f6800f23a905860b081930c7505860e981610e72061a0eac52f03a90ace4c4866b188e2e2c25f42b181ae0f82157c52916ce3ef2154c78109661e0a153c1a703be196a017c7a3005d001e35e800683b316040ec40718dbe01c20b5c75902d50a9622084d684e3386c1384173831605ca14ec5a90c6909762d4860084ab16a43ea424b8b5218c211bc5a90c0508d62d484a6827f16a4250412b825604fa093c127027d08be2f6813e8247048c09f4227893a04fa112c629027d084e30d813e83eb186409f41e58c2e04fa0efc5e9027d07762f3813e83b7179409f4059893604fa00ac01508b63182017c7a500b1001e003802e83b3201c88540718e4e01c20eac4650495073e2e68a8e82430484230407f80da01fa0b9c61302e506ee8ce852081b73ba406d41b58806507203ed3e500f9039650080e4814b4abc05241af846245020d0d179227d06660b2899e8027163400941978dba38f20c6c6dd1769033e5ff80ce803f007c257401d803a1252027c18d009d0656374848c8093202402441938b2a1f920c7c6e326d906363788e6283131b8ca0c41818b1a145a0bfc591132d05ee3ac90da82ef09742bf405b80b604da089c7c9022505d69ea83b282df40ac06d41659aaa04da06fcbf501bd057e59b807c82b3170409f41458cca2d0209ac1bb02bd01e63cd8797058a0372001c00300f102ce00180b2825f000c2d54129800617f205cc003017101960018064823b000c8ff411380060682085c0030d99041e0018fb481f7000c68140f780062092074c00306890386001881e81bf000c4e540dd8006208206dc0031661032e00185a4815f000c2d140ab8006169a053c0030e1502960018b128143000c386409f80061c2204dc003163902462a7840b22190176222805d24f50236031852729561552042c20711c22df4271874c81072c0c58f85c9251502068298d851521017e368900480bb13443a640598cce19a42494045888205fa016ca9314f6157c5204025859e262a00dc7cb00161ec44c58bed056100663a6832312dd005e88f816f0ec238ba008c53f0a82028c257400b80062c92004c46f0e29000e00c832f023a006400183390761000e0018011005a009423280190016520c3e58339008a1f0432293c30012295c02c8b430dc2032c07b4003802e00b4008802508ca00646a283250676168406f8002802f00b401284650032029c0088d710c8a002400c802d0dce0cec50c8025003628e401c8a570016520c00088a715a6495436a822f03ee3ccc56b401180320ce4016800b2906005ca518011298204fa008c02d002e0b8453185a9002e35c43228081005a006419282e101120b6c40b812f2946004400594830002423449589a111862c145c8805d03b20d1a00bd41f002e04740088a2f004a28fc31285070552002ca418ddd013d005e040802508ca31c400880190016520c00b805f0f8a1f0c19d811d064a04fc58282db217e141c5ff8ae919e628941d48f9d007224bc1ba89071d4d017e00b8011004a002ca4187ab0c8a25f438c8a59023a297409b87cb027e44dc2e48082802f004404080190016520c52f8b0f0f861914000800312561f2c00b833b064a01745804011810200b401284650032002ca41857d1a8a004402f864522de08da02fc081004a119400c802d0afa3514008800b010a1f2c09f833b0f920ce419280a10112017c63890bf013200940059483212247048178a5c810b02043eb802508ca0064016857d1a8a00440059483039e00642be8d450dde51b2040c0190bc60094232802d0032029c370833b17ca0c9416d800b217e0ce463b81f7235a0204042802508ca00b400c80a70dc20cec5f2832505b6002c85f833918ee07dc8d68081027e3824213837f0e2e520c3d58c31026e0e743e085cf0c8a451c2ef8001068607744958177068d02160059483119a0004327408194b203ec27b8a0f13323382016c165005901f697f8136805b0ccc1df87ab026e1f0402287ab026e01f4012846505b6020403e82db027e00b432285c90c6e185400c833b004a119400594830a5e39344958bed00024f842778339145d020e4a18f7c80fb000c2ad802508ca00643e4832505b60e6c58c402d8666009423280190f5600b42ad811d15a22c0c09b839b064a0b6a016c11d160a047409f80250016520c52e8b0315c61f0c29786450c2a00044958c96804b000c012802d07162ada016c02d05b601161928018805b00940018045005a1bfc00c832f0e0a1f0402cc00b00fa1912016c019100a01645f1802c80fb002497e405986760062016cd7d00320cbc00b802c808b00640018805004a0cec089801700320cbc6be832505b600b66e7800b2906002430a8acd1432295c0418ce0804b00940468003003239940059483100a0cbc19c8ba7005a29645758a3b15ca25f46f1402d8b26006440287bf0d6a37645d38339065e0c9416d8e650f92017c58c802d148e2c4403e8a64805b006419c87c9148a164c00c832505b63994197800b217e20145d38dd90f922c646ab805f0f7e1ad4a418cf7040225744b18bed11aa0c340638b9d08f63bdc2e187c112fe1912012c025005a047455e402d8032002c01688451bb2201497a402d8b260064732832506720cbc19d82db292200b43df86b50006005c5838b03147e)) (q (ReplayFast.packedGroup 6 0xd1639085db1a1d09ce2ae8b7c84e309cc28a827086871c8c3ee82670cf90cd640d87550f2e1e6428a834284ff14742448334840b1bac3ac81fd05961e7c737805683571634374851d03560d14873827f04f21e7c91581a504090d8e2e487c9021d0d8608b81fd221e02ba1aec71d0ba2343a1acc3f511e50d1e2bc8346828f076c32d814702b20e942788d530a9d0d1e375920f0ea238b480f8d352286464c8678570868b206c37481ab0a3a3a7487341c98a3a1ba40e441ab8dd216340d591fb007e48ac0ca8d7906870b14717433f8a3a1ba43cb433d8a5203ca05ccd7101710cee1d2808881f31d6440480f8800300045e943398d722c8219ac5810a3a4a0c33190c5232500060008a968667201c3ac87c90dd2166c28e81170f3e1e5c92582790bea1962002c00513150cbe0f28b4e8327064c2318d1e845b0744116432988362da218fd117063d01966358e4300c904160828a16864f109c0934325818e3ce20cdca25033629fa16aca7905aa287a191cae70a5e4892047c2df0a520464064809d011d0c7e3d9940d13150c5e2948da0862b182c9fe864281e7385c07988f2859f1824167414595322c6c078c2df0289007e078801e86271d4486d401989ca0062188d1290151001e296852b132225844c5895305ba075c47e83c11712001a183cbfd13790c1620b840d04360b72178c5810dc60bc217bc1e50add01be17b806f0ece464a037c2f700de302217bc4551d7e0bda178c45523450aa615482f085f711549d082f7a3262d3a178c63f0f05098e221849710bd092e1d08f0a818b2eb46a0845510b603b466a8ca30496031401f84ec84b74dec2b740db931626244ca88d916aa311c42183d3139a2c5c5428a9f15de2c2c02d82df04c60d4c29782d301b62d0412d802e85df1ed44c48c4715962bbc21e86111b290b865378aa90f6233941b142dba4162a6216ccab5145a2a1454f8cc315dd0b5e5098f9d15190b4e3038aee85a3130c0dd42cf8c160e02163c6f70d250b0e371845518c10b066c0856e856b238434e869b0412131a13dc8e1098e1a82123c06316ae5214123913a82570e2448c40eb825603ac12a426f9c5e48ac75f421b84f6108a0efc6d51d85010e0218523037a15540f7907a83bb09cc13741d383ba077c02941b98dbe3f7a0dbc51503ea197a0d6c51d1a49048e09181588343101c76840c1a7ea1b7c71a817b0eb21a2c0f4917f043a4f8c060829f0f3611dc70341938dbe1e84345416f863231820a8d22b00f2450a08ac201258d0406213868a81ef0de46f640618af610b477b911d130606b4030805104b903c62ec83ae81b723c446c8ec7022a4ef200fc09d003d030e2e68d3280d71f243e081928067151c3e487c10f9a00cc8bc82c10636068418e87ef00d6002c8da8089162a05bc3d7911f2262451c5258ac91456524c4c889930072241c43f8101018e0c5c2bb81f7086e036c33c847080d70b0418d91790e2e3ad4035911f02f61b7c060914704364d1c703931e80d73ad4160831d22f201ac078831921be0c5c7f386b301ee52140f4856b1c5e091c0a882ff227244ec06140f1863a0c6c8bc871703ee086c71780ed063215dc353868d039a06dc005406ba2f2117435983130aed00ce3e087c90e2e151c161831b001600cc035806d0ed6064c88d80c101e21acc0fb8b2302ee1eb44c8883f148a2b0c0dc831d144906e638b9129032e07343be869108160632078c06b00da1dac88d871701822ba414a852f086e0c6c0bb87170f5a26246238565018e0c6418b81f70d4e0c7470681b681831dac0e993e280671f243e08033032502be403817c80671c5c2a380f10eda38bc01986e328221094215868d03d20b1a019c547058603c43b68e2f063a1fbc3fb871706360b3c3e487c100161f3414a817703720c6418b9061018e1eb44c5899117da20fc019858923aa170c2e482b50cbe43fc06080af1b92155c15dc2fd0d210ad64c48c47155228fc55e82b5057500ce2a380f10eda38bc3e487c10e2e0c6c16781cd0d22354c593871704d2151c16187c9001606e418d817706321eb45ff898b17da0c5c33887cd052a47542e885d30fb20bcc00d889b1a3a07840d8803283730c7418d871703ee1a9434681cd063206de0bb87b5132220fc16841779492291c36e8ac481e3151c38b82c306360b3c3e487c100161f340788cd50d661aac0fb86b50dc60c743d6898b132220fc189831917fe05dc5598b2d14962b2451582bd032d05de46c8bed0ce21c5c2a3829523aa17442e987d905a20734134869105e6354c44d801b03c205dc6f28063037206dc04b88f3022214bc1ac8a8c85a30b445238ac52252289a168caaf1ee62912078c2d11c5e430410d86e3062e0c7407842d18e2e0c6c167800b052a0c7416891bf27161a4435a81cd0f5a0c644c5899105fa2fb441f858923aa170c2e68f2685a31b8ca0890d9089e10ac3468219058f07bc16342cf8eb24f8c36f90c10d164d1c8df847706324c7a163c053016a47220e9c4f509d6451c0e942c38f92002c13983c70ff21fcc1e283b7073a1f343e087c90e2e151c0c993f522360b0c5918b271ace2abc5228ac31bde300c78d42c3a7c61b7c22c42c184e61dac8bc83148577287c7ea8a1a856b264c43f8991107e387c82e8b0683a74fd436f93470a85064e0448b2681b7) (q (ReplayFast.packedGroup 6 0x28b40948197019200e4130807504f6138c26c847282732b7c16f86c7139a2c2c1c587af16b22fcc687899113260ea41d5837306e225844a484e1096612dc3208c510032525a09ac42f00a21cc4009800119f21a440f680a682570c1c4dd40fd8d8e2912059c0fd016630b4095805d800210bc213868700b904ae00081db0d22155c11d80630a36089c26740fd8002076c0d4838f017e056c2ab905f064d02ce155800081530e4c56086dd1485027e37a8395072100d6000842d1df200d40a0408b800215e45ab913b00a20c641c681ef103630b416481bd0502088c8e782470476464c5c0854d18c61ef41c3405d80c6473a01ac23b0b860a22003ce13162e00d459086b90f5e262c4a9866517da0d0c54f8ab503e204b469992871312311c4c88961000e2bbc4e683a5005214bc5d185d312da23cc13e805d05ba01661738384806b00d4709404b85be03443d9898b13222624479896116aa311c2998b6d213a3ce41d5820707ae1a6c00c8566806b2c5c174807b000e2c844e68aef153e2a1433286b905be1ebc4c5898912a62fb44798b55068614bc13982070906225c86a833b170d007e000858d016d001e58b80071c26007c918803516422b7c54f8ab5150a199435c836905be0abc3d7898b13122654837895317da23647e28b5510860d0c1a98355026a36e200fcb17009618dc003803516422b7c4e68a9f150a199435c801f05be1ebc38c8721131626445978fc511e6241c2948059010a2b2c96a8a2d16f2024c0458a4c813b0ba47de81391f71022e0e88fdb02563f0a042c32d000101660f2881b0b0214741ca866107ce0162025cb170f6226245aa899112c2262c5f68953000e00d45908adf01722c2c4e68a9f150a199435c87750bba0d1416f834300960b7405988f312de02141e040079c2600d403d800715562a4c04e8ad2800f01ec0038637006a2c8456f89cd153e2ad435c801f011634ca04ec36917e22674045c5cd0675004629485cd1f7209f404e801080f70c64000401f8cca1ae43d7898b12a64a1468785cd003d016638b80890eaa1e7200fc6b90f5e262c4a9866517da0d0c4c48d0f0fba44341b98143082a0b7429d821a800f384c58b82e900b2445c888898b12a62edc5f68bc5131200d42ad8b2115be2c2c54f8a4d07163a9433292850bba0bd4003886d04fa23cc4948c5105ce007c0544059806a0c843d8898b17da016403d86b9153e0e2c07e407ba342476202ccb03254e4a2a01ace13006a445c1d885790f5e262c4c8898912a620fc4b08b55176e01645909329150a2a7c58b8a4d033202441e682df0cca08047528b6901660c3467b88f30756138c1fc808b00ea0df4116838880b3000401a91170f5e262c4a98bb717da264c1d8857916ae18dc06c83b700b22c8454f8b17149a28b404886651d4a2cbc03d8ab51a66414c0f885c30ba6174438b87550aa6153c176804b0816246c75681d107ea23cc17381d707da018c131850d031a2b2c009842902ce093409f871480f700042bc80d916ae206c5948d9f0eaa0cd413f809e80b315e40ed855300b2153a01ace1306720ebc54f807b0f5e262c4c4895317da23645aa8bb716422a1458b82df0cca385c1a18093006a2ad4103836902c622aa048cc9f0e32170c04840938656000203dc001076215e45ab81db03ca48d4049809b27a6147432d832b203201ea049c7af1316254c2bc81db0a9e102c1d280891aae467a02cc1e501b20bdc0498159074a354c02c81a08763384c1d88a9f1cbe0ce458b87af1316254c5db898916aa26444b083b506e20dcc5908a8501722c2c33282df0eea0d1405988f305da0bcc1fa896d01090ec670983af222e0ee454f8369076a0ee41d7911113160ec454f43b980020c6455a43b7863a000219cc339162d0ed65f983b38b922c2a1d8cbed0676414a1d7c31b00010ba6174800085732cbc4e68acb150a2a7c36b841282c717442e982dd08320ae209ecf7902c604f417542b9916224ea14dc80b0c3e15e40fd856f26ca38bc29292aa84cf1c7c15c87dd04ce3cea132c29b11ee23ec1ab826500950ace14b8d8a856336143ed85cd15a10356100898b131203544798b550e920ac418641378d7e04dc15987b2874f0fcc2db81190709035e30980d71b790e864bb8b3b148504962c68124819b081c470830d019a021a12eca9328162a42027c759100e068c28e804f022e05f2022c6c5008908de2e48ad082af1bd42bd8141085a3be40ab848f0a32097209bc6c50795011e58c89c715d229fc5619343148a0a943d9400b852a147409b934d173606a411b4001808e1f2400580470f9212d402385470f921f34000439b802e15e406c42898e2e343a023d295008d07fe144803903fe18f43504395834a206c28e86210b0219820d6ca950d8a2a2209bc5810a3a206c80d86590352464c61682c50359011e709813714d6011c54f43938d8e1b1451b43918e4e0cd208dd34325ad015e02b811a82a335c40a840eb9ae203aa12acd7104a909766b8825c846f35c411b40799ae201e2041cd71010504be6b8812e871735c431943819ae23d4a1bfcd7118bd0dee6b88d4886f335c49e5407d9ae201f2072cd7101c90dde6b8938a86eb35c494d436d9ae242021b5cd71245d0d9e6b89214841335c43a240e19ae2038206ecd7101b902ce14b82090165) (ReplayFast.packedGroup 6 0x5c35a8011014603f402140b5800e0a5417087b1131626245f68b05188e1724455807481470a548ba87b113162f145f680ff05321c5c051408b8016005c1d78007052a010c3d886c7131628fc5198a3517da4262002c001002e001419880a8800b00040038011002e022c07a87c90eea0a54198816101fa271456a80050f61022e00b800b000e1f2414a87b113162fb40418001066203f2021c007052a2f5404140178016001c3e4801700861ecc4c48b5501160ebc54b8a7f155e2ba46618a248117005c021811b0f662624623899112c2241c41f80070f92002c05a8637002219c43ba829501161ecc5ff8991107e262c5f68aaf1a66414c2e885d3148a289409c8ac281172a545098a8d151228cc2208ba30115046e00387c9001602d400881610282001a021c001002e002c00880070236201c30f804b028615e42b7813516ae4a8461680432275050e003800b0f92050614a8a97155e003c6994135900e09c41cd41319ea20002025c61f100e012c0ec411b8016001c3e480b481ff287c2e48374816b001c14a82151ace2fca051c001052a0c6c163840b014641545518a7304a62b42051c36b1e022a2a04fc3310001011e51c8a73240a49da00bc0010016001c3e48331076e4afa005c00b000e1f2400b86c71631005e000832b27d2001a005c0070f922c64000832b000e1f2418c800b002e011a045c62d03fd005e000800b000e005c18c808500220cac3e4829501161ecc4c58991107e2ffc54b8a2514fe0b7c5e28a4515862b5c10085cd0a5215040479067067a44a40cb80a304c20bb2005c001000e005c18c808500220cac3e4816100161ecc4c48b55152e289402bca7f148a2ba416f8114802f021400387c900f6015c00b8b050f662624623800703360a5203aca6d05ae2a4202bc0850f66262c5f6800700f61f2414a8a97144a2c146c280010f66262c5f68007052a2ee42ee8bff180a004419586710f921dd402b826b0f461e9453f8a4509c22d641a6828480af00043d98993129226245aa899112c220fc4c58bed06560f3400387c90eea0a542e48bb904d629fc522927f02362b0c16f8201052e138c18a8075032d005e0008011065600fc003829502ae1ecc4c58bed002e1c5c158401780021bd49a3934d00a60cac3e482950d161a3421281e9044208d405a8257021241cc71782310ebe114428984fa8023001c3e480890022005c09a87c9011204c200bc011000e1f240448017152a2ab48b587ae809707ac2c080d8802f316c00b80070f9200445f68089052a2a5c687905306fd005e00b9111000e1f24008808924b1005e3d780070f9202246ab8011002e05043ba8295131626444a98bed12c22edc07f8057075e0114829804b14dd01165368a8d151214bc0224057900e187c2bc8be10ade027ca28818308ae4b240ee805681ff201c28e948f249603fc811404b954a012c50a41418002164407f903a802f02240038295002e04c409ac6b9152a01260248aac82632a4c555804986d2267200bc0890f5e343c4c585c917da2aa40f88a908023004488b800727a60124016813117a5004600387c916321ecc00080070f920224016813501260c646ab8295131626244a98bc502822edc0428017062e219454b82df142229cc5188ea50021005e00080070f92355c049898b12a60a5418c8141002e2a5c0a182df225a0c7a0a1ca73193229c200bc8090a3a0e545cd83df002d05065498a7b1ac22b4a09ac02d000e1f2404482950f66046608c898a82631f24044829502332fb4158402d800e1f240168b18813f187c2bc911f19b615ba016c00105d20f3400387c91aae022414a807b0126445c8888131131626242e185c90ba2174c4a98bed16aa2edc3ee809f06e20bb444c8119160a0cb4016910d170e102c2a7857923064354618411992a60d2c4798e170a6e2c3c52281d7170d027e1748a9306860e0a003ce130002027c0038e5f02322c844e68a9f156a02e45978b2906d21afc59d84131a660d744c58989132a2a142e985cd17da311c4218adf12ca092c18e82dd145a03541ab83af01922e8c57741198002397c04f800716422a7c08c8ab506d2050409a8ade828300044e687750ce20c6c52686c71e5a34cc4c589910b9217442e98bed107e2c2c829831d02c228b456581398072138415b8269046504d62e68bf082530c6c5234119950a48c416f8b59149a30bc59440d58746412a04fce13000e2c844e68a9f1cbe027c5978b3b0d7e262c1ae8bed11e2259406a8adf0b9a14a42458a0b072e0bb403d8a8505be385c5a0833d0cda04641d384dd1afd03565948b21165e1afc59d80b9139a024c526807b150a0b7c0648aef0a5e0352064c0010af22d5c8e68135006a029a04fc0011cbe2a7c4e68b21000e19c43ba832b149a1b1c0648adf0b9a01ec54281391036027c57787b30c1a0a943a38b2902d22b2a04fca4d150a080456f8529013e2b2c60a898b178a2ca429f872708161a440e68085225228b204fc09f1651032600080070656293472f8a9f139a2c8403d8a8505be0324577812902c22b2c1528ce282532bbc29786c7139a2c2c3d7860d1682262434b904881930004590832b149a2a1410082df0d8e1dd41e68085011600fc0ab87af16b226444c483a9075620fc483896116aa42745658b21149a2a1410086c7139a)))) (q (q (ReplayFast.packedGroup 6 0xb40058007052a026c3d7898b132226244a98bed12c22d545db92030b8617442e9801d00aa029401a807d0e321f741bd804512ca01cc09682df05d60bb455680cd0cca0fd45a04045800e0014005809b052a2a543328379008a102c7a24055803a001c14a8005005a026c3d7898b17da480c2e985d10b86254c5db899310fe26444b08975001600d402b805512ca0b7403b898b17da01cc4ca88431312311c4a9829500c201ac5558ae506d203545d1824b06ad01ae4c48c47132225844ba898b17da1c6409684d5050e154455240618af201ac0488df080ab000404d8bb7152a2a4c5438a13151242d433284d5180201543ee8343039a0d9416e831b05fe0d5c5198099031631ea02bc00501361ebc4c58bed00ae001a00ec007052a0014016809b0f5e262c5f692030ba617442e18953176e26245aa899112c225d4005863708ca007c0d88061014a01d403e801d12ca04b41768aad14de0fd4078407d95322ac40b88a81047e2f8203ac0012522480a030c00b000a00b404d87af13162fb490185c3003e06c42c68465000e0a542e985d112a62edc4c8896112ea18dc01a8057003a25941758061075e01cc03a8077961a04b455640758f5e2624623899112ea262c4a9807501222b9203ac9170c5a2e8c04385090f063c548db4073942a04b451040618b1a187c5f080ed1dee3d9c86e825a803b0ba404d8bb7152a2a4c54390b50cca1354600834300ee007202bca99156201ac8294035a46a0002016c02d00160014003829500f600d49e680850f5e262c4c48bed16aa311c02b835d00c225940398bff00ea288c53e8ae706460b7c31680d10c223ce44f083570ba60fca03ac085279a01ec03982950f921ebc4c48c4715d214bc44a407380020214405861f0af22f841b7936503e643b40f7838d05fd01869fb800680af02140498060806b002c016858d006a1ad487240358002001c005802d0f92049403d832d0f5e2a5c5128035163226245aa8056806b000401a80510481018658d8a991502289c52382df0402045484e909715d501263d78bef2379002e00580439b9e001a005c007052a002c8a5800680572a646998ab08017172400587b10056262a005c043000a001c14a8061279a1ebc4c58989178a2fb45ff807500162c0c5838a91143e2af456889650b9a14a42f08d2b060a19b4262400b800a01849e687af13162fb4003829500ea0ac402180ab13262ffc4a4898916aa26444838bc5001619c41e685c9177201ec135803d0bba01cc071835d05d6024c041804919ea141c7be860500fa15bc21b847300724fa203ac007229614e40218061000a4f343d7899317fe25244c48b551322241c4ba898b17da002c3388007052a01ec03a80930f92361438e85c9152e29fc5228ac31bfa28942ee82df00720acc18a826508e501d6002800b00c2001c14a93cd0f5e262c5f68d85177209ac0218bff0ce22a645628a270bba138404984b3096e063452340618002002c0218005000e0a5403087b1131626444c98bc517da23c44b0894905622ffc03a8b03160e2a4450f8ad112ca122c38e85290bc23ee41cb82ed039e0c6499b80f280eb00044788bed178a119433883cd052a17245dc826b065600f42ee807b00e60f74071871d11fa0e5c17582ed11f2027c35f821100ea49ec29786070395027e5e28a7d15aa0b7c294853f0276107a03ac0e3042208f493285290a7e508420f866b177d01ce5e28ad90a520a2c29f4061800e452c00587b1131601ec0008007052a1724021800517da23c46c28bb90e2e09ac0f180610f6226244c98b55188e252403a8bff0bba006438e80e305d601f429786071fde30e403985b5244a0fdc336841880fb29d420d900c80330f6c5758a811a36289a005c043000a001c14a809b0f5e262c4c8898912a62fb44b08b55176e097403e807b013e002c00c8b03160e2c0450f8a7906ba25943328c9f05be174c43282eb05da03341fa4019800a026c3d7898b12a62edc4c9894913122d545f68007052a17242ee8d85177209ac00c835d0612038c18182eb161a29ec20d849f059d0066002809b0f5e262c5f68007052a17246c28bb904d6254c5db8993129226245aa899112c22c4458d8a810cca051416f8537062a0ad414b801907dd01f65f6825d0136254c5db88f1178a0db415880110b9217745dc807d04d614a47dc8c51096e0b741768397039e0cf417284bd069e0fc46bf409f800e0a54002809b0f5e262c5f6825d12a601ec04f8b03160e2c0453c87190cca327c16f910d0b863b842058ef715c5027e5f683630529010e0038dcf000a021404f8007052a010c629898b13122fb45aa83b726b21724339409d8a5219fa041c5c90bba038c02480df0a0e0c0c323860b09bd01265608a71137228dc16f82eb065100f64da8a9915163e2404e4017a40609742e48b07155204b45804011807a2c1a005cabf158a0c2455e4005800e1f2425a80070022005c00280a9035a1ad400587c902621c5c9eb8048800b020c00b800b0022001c14a8161000a022c3638a95155a012c56a408b947228cc51a804b8b9a44bc3d84005800e002c0028083009600440b087c9075e0a543d8898b13122fb45aa8aaf152e2e3c98b4083802e002c0038295011606b40ba85c90f62262c5f6808311564fca045c0070f92002c002808b016a) (ReplayFast.packedGroup 6 0x4d340c481e7190e014c2518057062e4bec3ed87171a3e102c025405783a6084c0914047803a001400387b113162fb40238055811201466b3899c808f00341d7851d0dd21d4471690c1074a4bec3ed8717069207240ae400d875e16341db8047007e065412a858d0a3a1ba40ed8147003e084c006404780021474374858d090a3ccc0f38219003e018c8e490e71b3e4b4c1a4401d800e1474002881b003a1d641b040438c22106c5b6401d80020014003832d048a206c00e851d0f62262c5e28bed00860cac01f818900a21c5c3ed85c325f600043749347269a014c0d482451036007402381b7245638bc162819e80a300043749347269a014c89381a9103600747ef8d1f1c6a102c0f482fd023e056c2e181d3062e012e29f8ade808700040028007065a206c00e87b113162fb40218245021e170c049803f0096003c023404b8dd248ac7ef8d7904120b1416480531c5e132c287404790360694109811c8087206c00e8751074a0cfc38b8025a5f61f6a00ec001065606aa003c001000a001c14a87c9003a0094015871701820222016c089005704643d84025800e1f24002803101120a5401287b0803b0ba40028007052a00cc03d800b97aa02046c28aa8800f000400280070016007401687b113162f145f682990e2e010c9fa8d1f00560116205836680871ec44c58bed000a011494f402d805a0076003800500621ec44c58bed003a001c0058043000a00c4022c1130f622a7c4c58bed24622c2c58b8165156a0d14829836901b60cea021c59d0009002e00380dd000a002c3d8898b17da0a6438b929f0dd21d447668e2d21821e643cb82cd0a3209b4987402d800e00147bd87b113162fb494f400b800e037400280310f62262c5f6800b003b022492b400b80021ba43a88ecd1e6638b48608219089e454c031847f08ee1552003c001000a1ba4003807b0f62262c0058a9f003a0cac0158ae91616315456f402b8dd21d442d88e3b0e4e3b3c31c81c71c0611dc03c401d8f62262c5858b17150a2b7c0738d7d1f09002e0008007000a01ec19686e908aa3dec0058eb50656315c9a686b109e6318489387570f121e34032400b8f62262c5f6838b021d001e00080050dd200c4196859d17fe2a7c5168aef000e03445858b1716521ec44c58bed0bba26245aa909d03ee254c3a8811300b61abc5268345086e07e47c684830f460d0c16e400780f62a12002c043000a011400593cd0f5e001c14a898b17da015c00e92ff000d002e0228007052a1ec44c58bed00ae00740158005008a011c3d8898b178a04ac4ca88431312311c4c8897517da001c14a804b08ca002c31b8aa315aa2a2c0af8acd14320da40b9906320a622ac1ae8ba3027a174c21882a8805700040038295000a0074022804b005a002c2c0802b06361bf402885cd17aa00049df87da80a34fbc551404b95322ac40258ad88057002c003861f008a007414a808b00560e844c58991132a2fb44ba884300ae01140158007052a1b641ae801d00162a8c56a89bb1516414c1b482bd1a66259409e83d90b8631e473f402b808a00740028007052a2c6c56c86c70b9a00aa023c001066203d42328005008a00740038295076e01441d0898b17da015402380578b9a19ca023c04715a90156002804500a20e844c8883f13162fb400e8a95136a2a1c5458a6d14661afc8358f8919de080411482eb20e9014658d8a9905b6291c93b8a80808b001c3e48045000e0074042807b052a2a5c9e787af06ba262c5e28bed12ca2b5c2e685290076282c1768a25163229fc16f808f01e50116003800511e900d62e1810e805b001400e800701361ebc4c58bed052a00863e4800f021d00760058005000e0a54016801d006a4f343d7898b132226244ca8bed12c22d546238843008a008403e835d00a214045ff805512ca015c0308d3320a60da4208813d0496284453a8c3f1af649ec5d1866d019d01865378aa505be04da02bca1715420d045384055950e284c5448a6d090e2a32028c0010af22f845ab913b00a206ec3e491d50b860cdc097402180020114002802d006a4f343d78989188e2d5400e800b000e0a5419880a70042497495d805500ae0e0429780e51a424ae4063817f2399015e000801d066200140168035279a1ebc4c58bed0016461c06493b280ab00140168035279a1ebc4c48b55008a4aec92e801d00162a544da8a9714da28cc06482a50701011600082e9000a00b401a93cd0f5e2654421899310fe26246238991107e25d44c58bed003a19c40058637000e0a5418e805506ba01145ff93f712ca0ebc03085d300ae0bb45568a2315823114521889903c200e40d98cec80c300140168035279a1ebc4c58bed0ce6001a02bc96517fe14e414a85d305ba0bac176889110d6015c8298369027a092c03080d506ae2e8c9804061942e283450d8def1cfe097c0ea405785d228545508a35154a00e4316819d01590116000831d008a1f249d940558002002c18e8007000a00b401a93cd0f5e26544218989188e26444b08907107e18dc14a8b1b15322ac45138ac500560da42e180d5008a2bac2208ba303fe04a2022c0010af22f84076854f16ae0b440974035803a00b40058125085a00d41d0898b17da455400085c321ce38e48ea403580020074002800b005a2c6c54c8ab119060644699401d800a)) (q (ReplayFast.packedGroup 6 0xc08587af13162fb40068011153d0026004800d0f920e94001804b05221ebc4c5899113122fb446c8c47139a2a7c55a8b1715962bbc699836920a614bc391827d0026199c20784391dfa16b420040138ba6174416e805902c5002600687c9074a000c004804b0522004c55a80c315bd004e5448a8b01a62a4a004c005001a1f241d28003001248c400982910f5e262c4c4899517da23645aa884320e2273454f8b17149a2a1482983690e4600a416f8db911720d4c14989ce80271f243a886eb068e315c79980dd04724caa004c00d0f920e9400180051d9a0a443d7898b17da002454f8ab521322c2a004c0010ea215e40fd8b5701b2367c137845b011a093c1478008801b1f24000800d0006004c08583a500f60cb4011400d8f92004c00680050126004c00180a102161ebc4c88907010a02e45978579058210dc58b8acb149a28b464f916d03bd004e03d80010006024c14880130f920f341d287af1312264c5aa8c4710fe006c31b832d153e2b2c5268aef150a28b429782df19c2034431680390c22303479c806680371ebc4c989491312311c5aa898b17da30141d28b0b162e36142e482d31a7e0d144e68a9f15de2a143918d1b0c860b7c18a84de80270e943e4801300062b7c29485cd162e017c56540178b9a08da009c0010f920e9400180130e2e367c396832b017e0a4410f83b31a1d004e002800300260a4469883a5000a1f24001801300f6005c04282910eea0f343d787df0fb6262c4c8826b107e2c5c5ff8a9f159629345428a2d0e420b7c1b9803905da0bcc45e8e810cea07441ac4017800600143e483a50b861724585800100261d442bc81fb1ece153c11587150c723ccc359915b1e0a018c2618fc9049d004e37582cb068e315c1a482430a3d004655a8b2f025a2c5a003c2b91569000e0028011000600c400382950f92061a003cb29000a000c0188011074a001c18b87b113162fb497d87db0e2e5044205806c800f0014001800705e202e2001c003000e004400940038f92001c008800300271ec44c58bed1edd000e0018007001b082c1d24003800200440038013001a02f42ca833100061ebc4c58bed1d66480a006c011001a1ec44c48b5505b1004e0028011001a48c400384550af635045d682c1018e061435a90710e5602943d78e75131626240fb8bed16aa0c3c9c4812d14d90036009800d000e00441d780030f5e262c5f692fb2405004e00883a500a900360098255000200140038011075e000c3d7898b17da480c2e18013002e007c10c858d132225d4070800d00360c74597801d0d5a1acc22991c3090243a42ac401d8e8e1cac3bf90611c51006e00393608027001c00883af00060e946b38048802300040088005000e004c01886e3065601ec19687c9052a1ec44c58989178a2fb4623801d0036008600787da8037000414a83170e2e0ddc5748a7f0d1a102c0f4801b18c21f6421b853f1b050076000832b0dc600c414a84551d6a0b0c35887570e2e479c01540118026004414a87b113162fb4010401180020ba40028007002601ec1968295079a024c00187af131626244c9895317da2d54623887f003a004431b858d0f9209040448049021e096444785c30ba617441c1801f14fe154c17682f503620b7c04c83f5112623cc57480d7033a00bc7fe8a2080231ebc4c48c4716aa262c5f6825d00322ffc4b2835d0022343c6c285d314f20b5450f8ae305d60b7c021401180221c645108ae51f3a29ea00ec0010af602ec05b87c90069004e002801d0062397c00987170049007672f80130e2e0074012c7b113162fb4012401d800201ec1968e5f00261c5c00380050656000c00e8d0f0b860534011401396520214003800500f60e940098093007e0c5c59780472822102c5268adf0db23f8a023c0070006008a01fc001000e001410586e30d1a07a41614013874a01ec0428007000a00c4049803f0006007400980238f5e26246238b5513162fb44e68a9f15de2c5c5978a2d150a14bc64f835d01a20b7c68d85650ba63ce4185896507a1004e000858d08aa35045d681670302464c3108b5700264b2409f87670045007600380b8801b2eb403780ed0e560312003c001000a1ba4003851d003a00343e48759100e068c027811705f60cfc3cf831b0666492c057827907fa0f240bc85f50239003600e800d0e2e26746b3800d0e2e011c3d8898b17da1f6c97d83a4801b0014028801d000e018412a801d000a01943d8898916aa0034003832f05b101960028007003a014403086e900ca0154035d3470001019600080070b360014607801d00a20184023851d0dd201549a68d1f1c6a063c029840b03d2019418b806b0b8601b63d8898b178a2fb429f87df23be2a2a035c001034e02c432d806b059a1e6c915811f05f2056a035c06d00d20a72032c2a7042607d4915930b1c5d018628e86e90ea20d2471681c9053e0572028c01d00c21c5c025805080c3000400e800527ea012c02a405b86fe17349ec404b82260012023c005000e007400680470096095400081db246a03a2025c0010a3a1ba40258349048209dc13a80fa809700042c68b571b3d011e00280071652000428e86e90b1a12143a88d35003e018c87392d3220e0d22006c001003a001c28e80050dd2085c1d7800d076e00fc3d8898b178a2fb40238071268e) (q (ReplayFast.packedGroup 6 0x560008011001a0f340048003000a4fd40bb87af13162f145f68e5f15be17347de8d0f04d600f400082e90006002400293f502ee1ebc4c58bed141617346878fbd04d62f14294803b131223c4597871d07e60e5c1768a4d159621ac6958fb91cb2103418281cf039a004e1c481bf0621004600080130e2e000c0068009065605dc3d9898b17da343c3ee85c306ca004404c902480230004001800d000a0cac0bb83990022021400a87c9053601ec3d9898b17da004c38b87dd1a1e174c2e88a25132621fc5ff898916aa264441f8637079a005c8c1801906e20b7c17a889302a63ff40818ab9007228ea00cc2e9151228cc13382be802f2b145238a2715d6052c54040158002004c0088085001a0cac1cc807b04aa00040018177001200143d9898b17da1c5c3ee8d0f0ba2174c2e18bff1312311c5aa899112ea1a547b28b2f017e3d9c54f82ef149a28b45778a8506e218b429782df05ba0a8c020401380020054001800d00120014195817700221ecc4c58bed1a1e1f742e18365002e0a6c03d801920be004c08080f68033000414d880b017e33e400c8427085e05ac2a5868700a651f41ef83e702fa0a0415085bc80330aec00040178732095400082e9002a00440428003001a0cac0bb87b3132621fc5ff898916aa262c5f683990c6e14e41e687c91a1e1f742e985d106322a7c1b882ed05ea29345658a2d150a21ac449803905be054c056401580020ba40048011010a0014001800d065605dc3d98989188e2d544c583990ce21a5400a87c9053600cc54b8ae914fe14bc16f88f3144a346c0688b6d0c22159484e841b07f606fc3374015800200240088003001a0cac0bb87b3165200040428015085e005c87390352759005e000842f0816264441f8085002e473c59781cd149a2b2c516818d0efa3cea00bc001085e449c21380bf0a96018c02991bb07d20f9c76a401580021a4471c90e705fa155a009c0010aae154c343802680230004001800d00120cac0bb83cd0f5e262c4c98bed10fe004400987171a1e36143ee85c30ba6174451f8a9113822af41b882f51126005c3448556802700040088003001a002419581770f5e264c43f898b17da0f3400a80131a1e36143ee85c30ba6174451f8a9113822af41b2837105ea224c00b905f00ba155a00bc001013202f450f824918f5004e00082e9002e0044001800d0012001419581770f5e264c4a4898916aa262c5f680330f9229fc58285c917720d94135810d0026447482f854b17fe2a5c1b982df05d637fc30282cf0c0e3ce47448ae880270ba4000800d000a000c004832b002e00cc3e4810d02ee1ebc4c58bed00222c145dc826b14fe00544c9894913122d5446c805d0d22073400c8555010a2ffc54b80cb0026172416f837304d60bac6ff8609059e106c79c8db9018e0a3404b811106b500661748001000a002400a805d0d220734001800d065605dc3d7898b17da004400b80330f922c145dc826b0b9229fc4c989491312311c5aa80bd0476018c5ff8a970952004c57481051efa0062009c5c905be0c541b982eb07da0d7c22d84910026181416783250aed004e16f83730b9223c42dc80130b6a01341a887a30406070a00bc00d017100560008011000600340048005065605dc3d78993129226246238b551322241c4c58bed0d1a1a2c0808cf903de07a4205832d06322ffc05c87c918c2053c54b8437002a361451f8abd1d86287a00ac437001200143e4800314fe2c145dc826b09ce00042e487c9017e04cc01b845d021238bc2928283053e0ab40fb909d1b7205b4009860906ae0f74591401387de19041d68ac48023003414a80b8801b0004002800300121b7c009930d002a003400b825510361ec44c48c470021005e00080050006002436f8013261a00543d8898b178a007400b802b15be1c5c04e401d8002000c009800500121b7c98680150f62262c5f6801d07161f6a00ec0010006004c00280090dbe4c3400a87b113162f1400687170d16008c0224013800200140018009001a1b7c03588ff0026449c02980bf20be005412a401180021b7c986801500d6074c03d801115de35f400e8c2d0352021408e86052539007636f868b080a007a00ac00101261b7c404817b00f60072008c0930dbe079400a8011003e05640938c2c8047000403d86df0d161014986809318ae05bc00a81931c0e0544075822502b1007e36f868b00d6206c0dc8213034a015c6e48052803b0874034807f02aa31fa00dc00d04a9004e00088ff224e1b7c0358053017e417c19580b3045e155c2a98427065a049c06580970ad605ba006c6df00d616c412883128013004c0018009001a006c00e82950216008a00ec0010036003414a80090006001400f8291005a0c6401287b313122d546238029065a0072014c00103fa0c643ac861f223e021495681af1c5e03bc22e820c804b003414a80090112000c5448a8b15261ecc2e68ce6804702240078d0e803f202410280f8803b29fc16f8295144a2ba495b8d1b073a18148a3401b8002000c0068093052214e41e68295001202243d78d0f131626244c985d30b9217444a98bed16aa21fc4478a970fba0dc417682f500f621ac449832d14fe0b7c0a982e9158628940e28a448027002402a401190360054a0d851b0982197c0d28fde801b2ca4004c7c90012) (ReplayFast.packedGroup 4 0x41c00087cd252a00060008dcf1c2600065ea80010fba001c00687c91acd00061748001001600140038295001a0024001871700664fd43e48a7f02ee043454b8aaf073e0b7c3d783691a6641bc4c58989132a2fb446c8b5510863abc1a983551b7216cc5ff829310ca0b7445881c0801700140038295001a0024008800b17aa003a005c001000a002400380110eb24f8c36f806b001a000c47f8053017e002c40390e7043e154c2ab81b5084e188c090831b2541002e0038295001a002a008c2e900021c5c01993f50182201c04a4007801a001c3d8898b17da397c56f873d1f79003e02d87da800f2ca4001800d000e003c0028009002205dc3d7898b17da052454f401180021b940f682e32399001e007800d0006001c006873d0002000c0078009000a1c5c9fa81770f5e0c745ff8301132a210c4c8883f13162fb472f800d0d2a1f7c25c85d3165e2a7c516871f05da29345658ab5114600e415e824b041d003e72f800900360012006c011001a002400180050f62262c5f68015052a1f24010800105d20a544788bed178a1c5c019810d152e29fc9fa82df02ee003c3ef826b06e62c8c56189c7148a2b5c1f982ed0a523ee472c839710d623cc62881cf039a1034009401580221ec44c58bed002a1c5c3ed92fb1cbd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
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
  intro h44 h53 h58 h59 h63 h64 h92 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3295,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z907,Z4003,Z907,Z907⟩,Z1661,Z2379⟩,⟨⟨(R u1 Z370 1),Z3439,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4073,Z1105,Z1105⟩,Z1831,(R Z2567 u58 58)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3652,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1322,Z4140,Z1322,Z1322⟩,Z2019,Z2691⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2254,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3313,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z948,Z4025,Z948,Z948⟩,Z1718,Z2415⟩,⟨⟨Z433,Z3500,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4090,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,⟨(R u92 Z1406 92),(R Z4157 u63 63),(R u92 Z1406 92),(R u92 Z1406 92)⟩,Z2060,Z2770⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,Z1536,Z2271,Z2911⟩⟩,⟨⟨⟨Z189,Z3337,Z189,Z189⟩,⟨Z1000,Z4041,Z1000,Z1000⟩,Z1754,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z468,Z3564,Z468,Z468⟩,⟨Z1191,Z4107,Z1191,Z1191⟩,(R u70 Z1941 70),Z2653⟩,⟨⟨(R u6 Z651 6),Z3758,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u92 Z1423 92),(R (R Z2140 u44 44) u58 58),Z2797⟩,⟨⟨(R u1 Z811 1),Z3923,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1573,(R Z2324 u105 105),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1795,Z2486⟩,⟨⟨Z504,Z3610,Z504,Z504⟩,⟨(R u57 Z1231 57),Z4123,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1976 7),Z2675⟩,⟨⟨(R u7 Z691 7),Z3789,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u125 Z1470 125),(R (R Z2191 u44 44) u59 59),Z2841⟩,⟨⟨Z870,Z3967,Z870,Z870⟩,(R u92 Z1620 92),Z2348,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3299,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,(R Z4013 u63 63),Z916,Z916⟩,(R (R Z1687 u105 105) u113 113),Z2384⟩,⟨⟨(R u1 Z382 1),Z3451,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z4078,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1848,Z2586⟩,⟨⟨(R u92 Z559 92),Z3658,(R u92 Z559 92),(R u92 Z559 92)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4145,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z2033,Z2697⟩,⟨⟨Z739,Z3858,Z739,Z739⟩,Z1512,Z2258,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z963,Z4029,Z963,Z963⟩,Z1730,Z2421⟩,⟨⟨Z442,Z3510,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4094,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,Z2639⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨(R u92 Z1411 92),(R (R Z4161 u53 53) u63 63),(R u92 Z1411 92),(R u92 Z1411 92)⟩,(R u57 Z2070 57),Z2781⟩,⟨⟨Z781,Z3881,Z781,Z781⟩,Z1545,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3352,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1034,Z4045,Z1034,Z1034⟩,Z1768,Z2463⟩,⟨⟨Z477,Z3570,Z477,Z477⟩,⟨Z1204,Z4111,Z1204,Z1204⟩,(R u70 Z1949 70),Z2657⟩,⟨⟨(R u70 Z664 70),Z3762,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2154,Z2812⟩,⟨⟨(R u65 Z830 65),(R Z3930 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1581,Z2332,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1803,(R u57 Z2497 57)⟩,⟨⟨Z513,Z3616,Z513,Z513⟩,⟨Z1269,(R Z4127 u53 53),Z1269,Z1269⟩,(R u71 Z1988 71),Z2679⟩,⟨⟨(R u7 Z700 7),Z3818,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1485,Z2201,Z2847⟩,⟨⟨Z880,(R Z3977 u63 63),Z880,Z880⟩,(R u92 Z1631 92),Z2359,(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3303,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z4017,Z928,Z928⟩,Z1698,Z2393⟩,⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z4082,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,⟨(R u92 Z1353 92),Z4149,(R u92 Z1353 92),(R u92 Z1353 92)⟩,Z2042,Z2729⟩,⟨⟨Z751,Z3862,Z751,Z751⟩,Z1525,Z2262,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u28 28),Z4033,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1741,Z2432⟩,⟨⟨Z450,Z3517,Z450,Z450⟩,⟨Z1168,Z4098,Z1168,Z1168⟩,(R u6 Z1920 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z630 u69 69),Z3722,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u92 Z1415 92),Z4165,(R u92 Z1415 92),(R u92 Z1415 92)⟩,(R u57 Z2078 57),Z2785⟩,⟨⟨Z792,Z3907,Z792,Z792⟩,Z1563,Z2281,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,Z2469⟩,⟨⟨Z484,Z3577,Z484,Z484⟩,⟨Z1213,Z4115,Z1213,Z1213⟩,Z1958,Z2661⟩,⟨⟨(R u70 Z673 70),Z3775,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1436,(R Z2165 u105 105),Z2833⟩,⟨⟨Z849,Z3939,Z849,Z849⟩,Z1601,Z2337,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3424,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4065,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1823 u44 44),Z2541⟩,⟨⟨Z522,Z3620,Z522,Z522⟩,⟨(R (R Z1292 u28 28) u58 58),Z4132,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1997 71),Z2683⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,(R (R Z2219 u105 105) u123 123),Z2856⟩,⟨⟨Z892,Z3986,Z892,Z892⟩,(R u1 Z1647 1),Z2367,(R u125 Z3240 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3309,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z939,Z4021,Z939,Z939⟩,Z1705,Z2410⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4086,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1875 u5 5) u53 53),Z2613⟩,⟨⟨Z599,Z3691,Z599,Z599⟩,⟨(R u92 Z1402 92),(R Z4153 u53 53),(R u92 Z1402 92),(R u92 Z1402 92)⟩,Z2049,Z2764⟩,⟨⟨Z760,Z3868,Z760,Z760⟩,Z1531,Z2266,Z2907⟩⟩,⟨⟨⟨Z161,Z3328,Z161,Z161⟩,⟨(R u92 Z982 92),Z4037,(R u92 Z982 92),(R u92 Z982 92)⟩,Z1748,Z2437⟩,⟨⟨Z457,Z3524,Z457,Z457⟩,⟨Z1176,Z4103,Z1176,Z1176⟩,(R u6 Z1925 6),Z2649⟩,⟨⟨(R u6 Z644 6),Z3737,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u92 Z1419 92),Z2117,Z2792⟩,⟨⟨(R u1 Z802 1),Z3915,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1569,(R Z2300 u61 61),(R u92 Z3096 92)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4053,Z1057,Z1057⟩,Z1784,Z2482⟩,⟨⟨Z495,Z3591,Z495,Z495⟩,⟨(R u57 Z1223 57),Z4119,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1968 7),Z2665⟩,⟨⟨(R u70 Z679 70),Z3783,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),(R Z2169 u122 122),Z2837⟩,⟨⟨Z860,Z3959,Z860,Z860⟩,(R (R Z1613 u28 28) u64 64),Z2342,Z3178⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3433,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4069,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1827,Z2560⟩,⟨⟨Z529,Z3635,Z529,Z529⟩,⟨(R u92 Z1306 92),Z4136,(R u92 Z1306 92),(R u92 Z1306 92)⟩,(R u71 Z2004 71),Z2687⟩,⟨⟨(R u71 Z720 71),Z3831,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1494,Z2250,Z2863⟩,⟨⟨Z900,Z3995,Z900,Z900⟩,(R u1 Z1655 1),Z2374,(R u125 Z3252 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3296,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z4005 u53 53),Z909,Z909⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4075,Z1110,Z1110⟩,Z1839,Z2579⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3653,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1336,Z4141,Z1336,Z1336⟩,Z2022,Z2692⟩,⟨⟨(R u71 Z729 71),Z3840,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1502,Z2255,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3314,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z950,Z4026,Z950,Z950⟩,Z1721,Z2416⟩,⟨⟨Z434,Z3501,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4091,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2626⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,⟨(R u92 Z1407 92),(R Z4158 u53 53),(R u92 Z1407 92),(R u92 Z1407 92)⟩,Z2061,Z2771⟩,⟨⟨Z772,Z3877,Z772,Z772⟩,Z1537,Z2273,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z190,Z3339,Z190,Z190⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1758,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z469,Z3566,Z469,Z469⟩,⟨Z1196,(R Z4108 u53 53),Z1196,Z1196⟩,(R u70 Z1944 70),Z2654⟩,⟨⟨(R u6 Z653 6),Z3759,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u92 Z1425 92),(R (R Z2141 u44 44) u58 58),Z2803⟩,⟨⟨Z814,Z3925,Z814,Z814⟩,Z1576,Z2329,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3403,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),(R Z4058 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1796,Z2487⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,⟨(R u57 Z1232 57),Z4124,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1977 7),Z2676⟩,⟨⟨(R u7 Z694 7),Z3792,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1475 u89 89),(R (R Z2193 u44 44) u59 59),Z2843⟩,⟨⟨Z875,(R Z3969 u53 53),Z875,Z875⟩,Z1621,Z2351,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,(R Z4014 u63 63),Z919,Z919⟩,Z1693,Z2386⟩,⟨⟨(R u1 Z383 1),Z3462,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),Z4079,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1849,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u92 Z565 92),Z3660,(R u92 Z565 92),(R u92 Z565 92)⟩,⟨(R (R Z1345 u28 28) u59 59),(R Z4146 u63 63),(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z2034,Z2698⟩,⟨⟨Z745,Z3859,Z745,Z745⟩,Z1513,Z2259,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,Z4030,Z964,Z964⟩,Z1731,Z2425⟩,⟨⟨Z443,Z3512,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4095,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,⟨(R u92 Z1412 92),Z4162,(R u92 Z1412 92),(R u92 Z1412 92)⟩,(R u57 Z2072 57),Z2782⟩,⟨⟨Z784,Z3899,Z784,Z784⟩,Z1546,Z2277,Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3353,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,Z1769,Z2464⟩,⟨⟨Z478,Z3572,Z478,Z478⟩,⟨Z1207,(R Z4112 u63 63),Z1207,Z1207⟩,(R u70 Z1950 70),Z2658⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1429,Z2158,Z2813⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3933,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1586,Z2333,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),(R Z4062 u63 63),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1806,(R u57 Z2502 57)⟩,⟨⟨Z516,Z3617,Z516,Z516⟩,⟨Z1274,Z4128,Z1274,Z1274⟩,(R u71 Z1991 71),Z2680⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2205,Z2849⟩,⟨⟨Z884,(R Z3978 u63 63),Z884,Z884⟩,Z1637,Z2360,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4018,Z931,Z931⟩,Z1699,Z2395⟩,⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4083,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1854,(R Z2593 u122 122)⟩,⟨⟨Z583,Z3680,Z583,Z583⟩,⟨(R u92 Z1356 92),Z4150,(R u92 Z1356 92),(R u92 Z1356 92)⟩,Z2043,(R u125 Z2735 125)⟩,⟨⟨Z752,Z3863,Z752,Z752⟩,Z1526,Z2263,Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3324,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u28 28),Z4034,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1742,Z2433⟩,⟨⟨Z451,Z3519,Z451,Z451⟩,⟨Z1170,Z4100,Z1170,Z1170⟩,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z633,Z3724,Z633,Z633⟩,⟨(R u92 Z1416 92),(R Z4166 u63 63),(R u92 Z1416 92),(R u92 Z1416 92)⟩,(R u57 Z2080 57),Z2786⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1565,Z2283,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4050,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1778,Z2470⟩,⟨⟨Z486,Z3578,Z486,Z486⟩,⟨Z1214,Z4116,Z1214,Z1214⟩,(R u7 Z1962 7),Z2662⟩,⟨⟨(R u70 Z674 70),Z3776,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1450 u61 61),(R (R Z2166 u105 105) u122 122),Z2834⟩,⟨⟨Z854,Z3950,Z854,Z854⟩,(R (R Z1609 u28 28) u64 64),Z2339,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4066,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1824 u44 44),Z2547⟩,⟨⟨Z525,Z3627,Z525,Z525⟩,⟨(R (R Z1293 u28 28) u58 58),Z4133,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z2000 71),Z2684⟩,⟨⟨Z709,Z3828,Z709,Z709⟩,Z1491,(R (R Z2220 u105 105) u123 123),Z2858⟩,⟨⟨Z894,Z3987,Z894,Z894⟩,(R u1 Z1649 1),Z2368,(R u125 Z3241 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3310,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z942,Z4022,Z942,Z942⟩,Z1707,Z2412⟩,⟨⟨Z424,Z3495,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,(R Z2615 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u92 Z1403 92),Z4154,(R u92 Z1403 92),(R u92 Z1403 92)⟩,Z2051,Z2766⟩,⟨⟨Z761,Z3873,Z761,Z761⟩,Z1533,Z2267,Z2908⟩⟩,⟨⟨⟨Z163,Z3331,Z163,Z163⟩,⟨(R u92 Z985 92),Z4038,(R u92 Z985 92),(R u92 Z985 92)⟩,Z1749,Z2439⟩,⟨⟨Z460,Z3545,Z460,Z460⟩,⟨Z1178,Z4104,Z1178,Z1178⟩,(R u70 Z1935 70),Z2650⟩,⟨⟨(R u6 Z647 6),Z3746,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u92 Z1420 92),Z2122,Z2793⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1570,(R Z2301 u61 61),(R u92 Z3097 92)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3384,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1060 6),Z4054,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2483⟩,⟨⟨Z496,Z3593,Z496,Z496⟩,⟨(R u57 Z1225 57),Z4120,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1971 7),Z2666⟩,⟨⟨Z682,Z3784,Z682,Z682⟩,(R Z1454 u61 61),Z2170,Z2838⟩,⟨⟨Z863,Z3961,Z863,Z863⟩,(R u92 Z1614 92),Z2343,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3434,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4070,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,(R Z2562 u58 58)⟩,⟨⟨Z538,Z3641,Z538,Z538⟩,⟨(R u92 Z1307 92),Z4137,(R u92 Z1307 92),(R u92 Z1307 92)⟩,Z2005,Z2688⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1496,Z2251,Z2871⟩,⟨⟨Z902,Z3997,Z902,Z902⟩,(R u1 Z1656 1),Z2376,(R u125 Z3253 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3297,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,(R Z4006 u53 53),Z911,Z911⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R u1 Z376 1),Z3445,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),(R Z4076 u63 63),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1846,Z2580⟩,⟨⟨Z554,Z3654,Z554,Z554⟩,⟨Z1339,(R Z4142 u53 53),Z1339,Z1339⟩,Z2025,Z2693⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,Z2256,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3316,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,(R Z4027 u53 53),Z951,Z951⟩,Z1722,Z2418⟩,⟨⟨Z437,Z3508,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4092,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1902 u69 69),Z2627⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,⟨(R u92 Z1408 92),(R Z4159 u53 53),(R u92 Z1408 92),(R u92 Z1408 92)⟩,Z2063,(R Z2776 u53 53)⟩,⟨⟨Z775,Z3878,Z775,Z775⟩,Z1539,Z2274,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3341,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4043 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1760,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z472,Z3568,Z472,Z472⟩,⟨Z1198,Z4109,Z1198,Z1198⟩,(R u70 Z1946 70),Z2655⟩,⟨⟨Z656,Z3760,Z656,Z656⟩,(R u92 Z1426 92),(R Z2142 u58 58),Z2804⟩,⟨⟨(R u65 Z821 65),Z3927,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2330,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3408,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4059,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,(R u57 Z2490 57)⟩,⟨⟨Z510,Z3614,Z510,Z510⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),Z2677⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,(R (R Z2194 u44 44) u59 59),Z2844⟩,⟨⟨Z876,(R Z3970 u53 53),Z876,Z876⟩,(R u92 Z1625 92),Z2356,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3301,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4015,Z921,Z921⟩,Z1695,Z2387⟩,⟨⟨(R u1 Z386 1),Z3467,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z4080,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1850,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u92 Z567 92),Z3661,(R u92 Z567 92),(R u92 Z567 92)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4147,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z2035,Z2699⟩,⟨⟨Z746,Z3860,Z746,Z746⟩,Z1518,Z2260,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u28 28),(R Z4031 u63 63),(R Z973 u28 28),(R Z973 u28 28)⟩,Z1733,Z2427⟩,⟨⟨Z446,Z3514,Z446,Z446⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,(R u6 Z1915 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3719,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u92 Z1413 92),Z4163,(R u92 Z1413 92),(R u92 Z1413 92)⟩,(R u57 Z2074 57),Z2783⟩,⟨⟨Z786,Z3903,Z786,Z786⟩,(R Z1558 u63 63),Z2278,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,(R Z4047 u63 63),Z1037,Z1037⟩,Z1774,Z2465⟩,⟨⟨Z480,Z3574,Z480,Z480⟩,⟨Z1210,Z4113,Z1210,Z1210⟩,(R u70 Z1951 70),Z2659⟩,⟨⟨(R u70 Z668 70),Z3764,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,Z2161,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z845,(R Z3937 u63 63),Z845,Z845⟩,Z1587,Z2335,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4063,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u44 44),(R u57 Z2503 57)⟩,⟨⟨Z519,Z3618,Z519,Z519⟩,⟨Z1275,Z4130,Z1275,Z1275⟩,(R u71 Z1993 71),Z2681⟩,⟨⟨(R u7 Z703 7),Z3824,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2214,Z2850⟩,⟨⟨Z886,Z3981,Z886,Z886⟩,Z1640,Z2362,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z4019,Z933,Z933⟩,Z1701,(R Z2406 u63 63)⟩,⟨⟨(R u65 Z405 65),Z3479,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4084,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1857,Z2594⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,⟨Z1365,Z4151,Z1365,Z1365⟩,Z2045,(R Z2749 u113 113)⟩,⟨⟨Z755,Z3864,Z755,Z755⟩,Z1529,Z2264,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3325,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 Z979 92),Z4035,(R u92 Z979 92),(R u92 Z979 92)⟩,Z1745,Z2434⟩,⟨⟨Z453,Z3521,Z453,Z453⟩,⟨Z1172,(R Z4101 u63 63),Z1172,Z1172⟩,(R u6 Z1923 6),Z2647⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u92 Z1417 92),(R Z4167 u63 63),(R u92 Z1417 92),(R u92 Z1417 92)⟩,(R u57 Z2081 57),Z2790⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1566,(R Z2297 u61 61),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z4051,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1780,Z2471⟩,⟨⟨Z490,Z3579,Z490,Z490⟩,⟨Z1215,Z4117,Z1215,Z1215⟩,(R u7 Z1965 7),Z2663⟩,⟨⟨(R u70 Z676 70),Z3778,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u61 61),(R (R Z2167 u105 105) u122 122),Z2835⟩,⟨⟨Z856,Z3955,Z856,Z856⟩,(R (R Z1610 u28 28) u64 64),Z2340,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3427,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4067,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1825 u44 44),Z2548⟩,⟨⟨Z527,Z3629,Z527,Z527⟩,⟨(R Z1294 u58 58),Z4134,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2002 71),Z2685⟩,⟨⟨(R u71 Z714 71),Z3829,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1492,(R Z2221 u123 123),Z2859⟩,⟨⟨Z896,Z3991,Z896,Z896⟩,(R u1 Z1650 1),Z2371,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3311,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z945,Z4023,Z945,Z945⟩,Z1710,Z2413⟩,⟨⟨Z425,Z3496,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1883,(R Z2616 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u92 Z1404 92),Z4155,(R u92 Z1404 92),(R u92 Z1404 92)⟩,Z2054,Z2767⟩,⟨⟨Z763,Z3874,Z763,Z763⟩,Z1534,Z2268,Z2909⟩⟩,⟨⟨⟨Z164,Z3333,Z164,Z164⟩,⟨(R u92 Z988 92),Z4039,(R u92 Z988 92),(R u92 Z988 92)⟩,Z1751,Z2444⟩,⟨⟨Z463,Z3550,Z463,Z463⟩,⟨Z1181,Z4105,Z1181,Z1181⟩,(R u70 Z1938 70),Z2651⟩,⟨⟨(R u6 Z648 6),Z3756,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u92 Z1421 92),Z2124,Z2794⟩,⟨⟨(R u1 Z806 1),Z3919,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1571,(R Z2302 u61 61),(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4055,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,Z2484⟩,⟨⟨Z500,Z3596,Z500,Z500⟩,⟨(R u57 Z1226 57),Z4121,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1973 7),Z2667⟩,⟨⟨Z686,Z3786,Z686,Z686⟩,(R u125 Z1458 125),Z2185,Z2839⟩,⟨⟨Z866,Z3963,Z866,Z866⟩,(R u92 Z1618 92),Z2345,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3436,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4071,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1829,(R Z2563 u58 58)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3642,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u92 Z1309 92),Z4138,(R u92 Z1309 92),(R u92 Z1309 92)⟩,Z2011,Z2689⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1497,Z2252,Z2875⟩,⟨⟨Z903,Z3999,Z903,Z903⟩,(R u1 Z1658 1),Z2377,(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3298,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z4009,Z913,Z913⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4077,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,Z2583⟩,⟨⟨(R u92 Z556 92),Z3656,(R u92 Z556 92),(R u92 Z556 92)⟩,⟨(R Z1343 u28 28),Z4143,(R Z1343 u28 28),(R Z1343 u28 28)⟩,Z2028,Z2696⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,Z2257,Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z4028,Z952,Z952⟩,Z1727,Z2419⟩,⟨⟨Z440,Z3509,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4093,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1903 u69 69),Z2630⟩,⟨⟨Z613,Z3715,Z613,Z613⟩,⟨(R u92 Z1410 92),(R Z4160 u53 53),(R u92 Z1410 92),(R u92 Z1410 92)⟩,(R u57 Z2067 57),Z2780⟩,⟨⟨Z778,Z3879,Z778,Z778⟩,Z1540,Z2275,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3351,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1031,Z4044,Z1031,Z1031⟩,Z1763,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,⟨Z1202,Z4110,Z1202,Z1202⟩,(R u70 Z1947 70),Z2656⟩,⟨⟨(R u70 Z661 70),Z3761,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u92 Z1427 92),(R (R Z2143 u44 44) u58 58),Z2806⟩,⟨⟨(R u65 Z824 65),(R Z3929 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2331,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3412,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨Z512,Z3615,Z512,Z512⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1979,Z2678⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,(R (R Z2195 u44 44) u59 59),Z2845⟩,⟨⟨Z878,Z3971,Z878,Z878⟩,(R u92 Z1630 92),Z2357,(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3302,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4016,Z924,Z924⟩,Z1696,Z2389⟩,⟨⟨Z391,Z3469,Z391,Z391⟩,⟨(R u7 Z1124 7),Z4081,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1851,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z575,Z3666,Z575,Z575⟩,⟨(R (R Z1347 u28 28) u59 59),(R Z4148 u53 53),(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,Z2038,(R u125 Z2728 125)⟩,⟨⟨Z749,Z3861,Z749,Z749⟩,Z1519,Z2261,Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u28 28),Z4032,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1736,Z2430⟩,⟨⟨Z448,Z3515,Z448,Z448⟩,⟨Z1163,(R Z4097 u53 53),Z1163,Z1163⟩,(R u6 Z1918 6),(R Z2643 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3721,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u92 Z1414 92),(R Z4164 u63 63),(R u92 Z1414 92),(R u92 Z1414 92)⟩,(R u57 Z2076 57),Z2784⟩,⟨⟨Z789,Z3905,Z789,Z789⟩,Z1562,Z2280,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4048,Z1043,Z1043⟩,Z1775,Z2466⟩,⟨⟨Z481,Z3575,Z481,Z481⟩,⟨Z1212,Z4114,Z1212,Z1212⟩,Z1952,Z2660⟩,⟨⟨(R u70 Z670 70),Z3767,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1434,(R (R Z2164 u105 105) u122 122),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z847,(R Z3938 u63 63),Z847,Z847⟩,Z1595,Z2336,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4064,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),(R Z2511 u53 53)⟩,⟨⟨Z521,Z3619,Z521,Z521⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4131 u63 63),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z1994 71),Z2682⟩,⟨⟨(R u7 Z704 7),Z3825,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,(R (R Z2217 u105 105) u123 123),Z2855⟩,⟨⟨Z889,Z3983,Z889,Z889⟩,(R u1 Z1644 1),Z2366,(R u125 Z3239 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3308,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z4020,Z937,Z937⟩,Z1704,Z2409⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3488,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1130 7),(R Z4085 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1863,Z2606⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4152 u63 63),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2048,Z2753⟩,⟨⟨Z758,Z3866,Z758,Z758⟩,Z1530,Z2265,Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3327,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z4036,Z980,Z980⟩,Z1746,Z2435⟩,⟨⟨Z454,Z3522,Z454,Z454⟩,⟨Z1174,Z4102,Z1174,Z1174⟩,(R u6 Z1924 6),Z2648⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u92 Z1418 92),(R u57 Z2083 57),Z2791⟩,⟨⟨(R u1 Z800 1),Z3913,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1567,(R Z2299 u61 61),Z3095⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z4052,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1783,Z2475⟩,⟨⟨Z493,Z3589,Z493,Z493⟩,⟨(R u57 Z1220 57),(R Z4118 u53 53),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1967 7),Z2664⟩,⟨⟨(R u70 Z677 70),Z3780,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1452 u61 61),(R (R Z2168 u105 105) u122 122),Z2836⟩,⟨⟨Z858,Z3957,Z858,Z858⟩,(R (R Z1612 u28 28) u64 64),Z2341,Z3158⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3432,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4068,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,Z2553⟩,⟨⟨Z528,Z3632,Z528,Z528⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4135 u53 53),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z2003 71),Z2686⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1493,(R (R Z2222 u105 105) u123 123),Z2862⟩,⟨⟨Z898,Z3993,Z898,Z898⟩,(R u1 Z1653 1),Z2372,(R u125 Z3251 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3312,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z4024,Z947,Z947⟩,Z1716,Z2414⟩,⟨⟨Z431,Z3498,Z431,Z431⟩,⟨(R u71 Z1146 71),(R Z4089 u63 63),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,(R Z2618 u59 59)⟩,⟨⟨Z607,Z3708,Z607,Z607⟩,⟨(R u92 Z1405 92),Z4156,(R u92 Z1405 92),(R u92 Z1405 92)⟩,Z2059,Z2768⟩,⟨⟨Z768,Z3875,Z768,Z768⟩,Z1535,Z2269,Z2910⟩⟩,⟨⟨⟨Z188,Z3335,Z188,Z188⟩,⟨(R u92 Z992 92),Z4040,(R u92 Z992 92),(R u92 Z992 92)⟩,Z1752,Z2450⟩,⟨⟨Z466,Z3563,Z466,Z466⟩,⟨Z1187,Z4106,Z1187,Z1187⟩,(R u70 Z1940 70),Z2652⟩,⟨⟨(R u6 Z650 6),Z3757,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u92 Z1422 92),(R (R Z2138 u44 44) u58 58),Z2796⟩,⟨⟨(R u1 Z808 1),Z3921,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1572,(R u125 Z2312 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z4056,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,Z2485⟩,⟨⟨Z501,Z3602,Z501,Z501⟩,⟨(R u57 Z1229 57),(R Z4122 u63 63),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1974 7),Z2674⟩,⟨⟨(R u7 Z688 7),Z3787,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u125 Z1469 125),Z2188,Z2840⟩,⟨⟨Z868,Z3965,Z868,Z868⟩,(R u92 Z1619 92),Z2346,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3437,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4072 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1830,(R Z2565 u58 58)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3651,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4139 u63 63),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2016,Z2690⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2253,(R Z2880 u64 64)⟩,⟨⟨Z905,Z4001,Z905,Z905⟩,(R u1 Z1659 1),Z2378,Z3291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
