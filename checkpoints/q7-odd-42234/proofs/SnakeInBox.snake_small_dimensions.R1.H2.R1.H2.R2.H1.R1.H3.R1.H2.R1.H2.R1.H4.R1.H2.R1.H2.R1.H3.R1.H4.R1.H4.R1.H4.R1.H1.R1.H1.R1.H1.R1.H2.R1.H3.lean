import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2477955 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 139652339056726) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 4280131069392286416932)) (node (node (lf 927837191354318982) (lf 16912449541) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 120410282221763) (lf 132506789159081)) (node (node (lf 3246879172297385738248) (lf 15435874321) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 101717107974313) (lf 121510599237829) (lf 132507192058031)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 423388948615282714) (lf 7986798647))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 96218878664867) (lf 126459138850916) (lf 96218878664867) (lf 96218878664867)) (lf 56630687948871) (lf 131407277777095)) (node (node (lf 29138736029715) (lf 12886007872) (lf 29138736029715) (lf 29138736029715)) (lf 4279914871868140847124) (lf 14832771277) (lf 68727060930667)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 4353854987594686316566) (lf 7584210993)) (node (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117047) (lf 53332555767837) (lf 2072811))) (node (node (node (lf 79791760605864921497911300) (lf 10200743941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 138554572243056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489704943750) (lf 62129454243881)) (node (node (lf 117108525703317) (lf 15704580202) (lf 117108525703317) (lf 117108525703317)) (lf 4353710854812276670486) (lf 16040714439) (lf 130307900350669)) (node (node (lf 14832345243) (lf 105564391079976) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 66526963769431) (lf 1085498367919390896)) (node (node (lf 56628540137507) (lf 136352327729216) (lf 56628540137507) (lf 56628540137507)) (lf 2398355985748246003744) (lf 53332690001951) (lf 16980484285))) (node (node (node (lf 1679517) (lf 14362001413) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 128107132035269) (lf 128108608659657)) (node (node (lf 100615582834835) (lf 12215001142) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558553) (lf 6107603027) (lf 1957999)) (node (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 136903762043093) (lf 8121131093)) (node (node (lf 8486322024707295297670) (lf 14227865684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624713411) (lf 6510338141) (lf 8523817057)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 128657491050586) (lf 101716705222821) (lf 101716705222821)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 663569) (lf 1187975) (lf 663569) (lf 663569)) (lf 3959873587) (lf 1053962173398221003) (lf 8855486620552901755048)) (node (node (lf 84122774184073) (lf 16107044881) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719513) (lf 120960776315076) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 126456051843126) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956087) (lf 14967070875) (lf 8121147481))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 1053944579064422562) (lf 138553766936676) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 130857454854342)) (node (node (lf 29139004497941) (lf 14228185172) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524836) (lf 15906611405) (lf 68726792478797)) (node (node (lf 50031738740763) (lf 119856968712216) (lf 50031738740763) (lf 50031738740763)) (lf 9150418326558640242840) (lf 122609976533143) (lf 132507192107241)) (node (node (lf 125906229502117) (lf 136351925076026) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 121510733455517) (lf 2089179))) (node (node (node (lf 7379454313395251101828) (lf 12080021509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468967) (lf 139654889193596) (lf 7449468967) (lf 7449468967)) (lf 57729259970569) (lf 66528037642341)) (node (node (lf 7822122132367603810436) (lf 16644104312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 53331750412361) (lf 139104396091621)) (node (node (lf 12684861589) (lf 119858042454056) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 66526426882073) (lf 958563)) (node (node (lf 100616656707747) (lf 117661166649416) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389105) (lf 69825364451407) (lf 8523735135))) (node (node (node (lf 385041) (lf 786437) (lf 385041) (lf 385041)) (lf 91882494649641645491191824) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 118209782161559) (lf 13422362641) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 5839151171) (lf 69826438324327)) (node (node (lf 1318945) (lf 12080382004) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 136903762043033) (lf 8389566517)) (node (node (lf 22542605918217) (lf 131955623329876) (lf 22542605918217) (lf 22542605918217)) (lf 46734143692867) (lf 6913040483) (lf 8523620417)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172895966150788) (lf 129757741613220)) (node (node (lf 1712273) (lf 11275395112) (lf 1712273) (lf 1712273)) (lf 3959840787) (lf 7315529805) (lf 1925227)) (node (node (lf 88520954912905) (lf 16912449553) (lf 88520954912905) (lf 88520954912905)) (lf 136901614297241) (lf 990910679573102740) (lf 9372026984762366017742)) (node (node (lf 55528357437477) (lf 138550679928886) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 53332555817037) (lf 136904835801273))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 11879686315) (lf 136354877866086) (lf 11879686315) (lf 11879686315)) (lf 118211393151171) (lf 130857387475110)) (node (node (lf 83418980840616371454885892) (lf 14630838362) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 846777897163456660) (lf 14027448523) (lf 62129722662957)) (node (node (lf 120407060603027) (lf 128653061865496) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399019) (lf 999917878962077846) (lf 132507192074417)) (node (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084410014100092207262) (lf 995415378645057692) (lf 1794235))) (node (node (node (lf 9887797121271134814212) (lf 12482723845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 3837319128084159954952) (lf 66527500738601)) (node (node (lf 30238247673875) (lf 17046757502) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 4228112407) (lf 128654135607336) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 66526426865737) (lf 974931)) (node (node (lf 127005875314855) (lf 126457259802696) (lf 127005875314855) (lf 127005875314855)) (lf 7121298999747529801888) (lf 122610245099679) (lf 17114718399))) (node (node (node (lf 1433745) (lf 15435874309) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 8560262142083443753096) (lf 136905372803301)) (node (node (lf 118209782210711) (lf 14362001425) (lf 118209782210711) (lf 118209782210711)) (lf 31339638497305) (lf 1744981) (lf 69826438324271)) (node (node (lf 106113677910173) (lf 131953475846196) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 136903761928345) (lf 8523817079)) (node (node (lf 2066251531580122365960) (lf 119861129461846) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 55530505183301) (lf 7181492323) (lf 8389533793)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034107016) (lf 16107044960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 4353927054535982596166)) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 4279914871868140961828) (lf 13758980293) (lf 131407546245291)) (node (node (lf 119307280490633) (lf 92369177608216) (lf 119307280490633) (lf 119307280490633)) (lf 101716973658265) (lf 3468384250458863616022) (lf 9372022478413690945710)) (node (node (lf 99517145063587) (lf 116560715481146) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 51133398294557) (lf 136904768684216))) (node (node (node (lf 1630343) (lf 1105925) (lf 1630343) (lf 1630343)) (node (lf 15906250925) (lf 136355146301546) (lf 15906250925) (lf 15906250925)) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 99516339626131) (lf 15301927012) (lf 99516339626131) (lf 99516339626131)) (lf 4353710855362368127014) (lf 13893198023) (lf 139104396091627)) (node (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (lf 279256166205636634) (lf 48934106603593) (lf 132506789224625)) (node (node (lf 56627600613411) (lf 125357211287616) (lf 56627600613411) (lf 56627600613411)) (lf 9371806279240076607646) (lf 53332690034775) (lf 8389501021))) (node (node (node (lf 1286277) (lf 13422362629) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 119311039013063) (lf 62129453998121)) (node (node (lf 47832446984211) (lf 11275477032) (lf 47832446984211) (lf 47832446984211)) (lf 31339772813353) (lf 941365585509941392) (lf 9298240007368016167084)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 53332287234073) (lf 679987)) (node (node (lf 127005875364007) (lf 138551887888456) (lf 127005875364007) (lf 127005875364007)) (lf 869299194036617376) (lf 1004422578034032798) (lf 8523849841))) (node (node (node (lf 1695879) (lf 16107044869) (lf 1695879) (lf 1695879)) (lf 132504104607913) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 7896026205551422750854) (lf 786449) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023593) (lf 4280059004650550607892) (lf 140203907735787)) (node (node (lf 864779649745649808) (lf 102266795671606) (lf 864779649745649808) (lf 864779649745649808)) (lf 9298023808194401632412) (lf 1117012018962432152) (lf 8523800679)) (node (node (lf 3837174995301750325256) (lf 128657222615126) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 117111478853827) (lf 4280131071041755430980) (lf 8121098305))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222823) (lf 14630518874) (lf 101716705222823) (lf 101716705222823)) (lf 117111747322053) (lf 4280131071041755185188)) (node (node (lf 139273) (lf 16912523388) (lf 139273) (lf 139273)) (lf 3959857203) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 3246879176145877778440) (lf 15436226662) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101717107974297) (lf 121510599237781) (lf 140203907735759)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 423388948615217178) (lf 7986667575))) (node (node (node (lf 1122437) (lf 3227927) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 128658162139236) (lf 102815948431523) (lf 102815948431523)) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 46730922074131) (lf 13422362631) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447573) (lf 15906513101) (lf 68726792478821)) (node (node (lf 7969822190145161560200) (lf 109961363914776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 122610110881991) (lf 62129856716849)) (node (node (lf 99517413531813) (lf 126456320278586) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117039) (lf 68725718556749) (lf 2072795))) (node (node (node (lf 110512261243017) (lf 10201636888) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 139654083887216) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 66527500755017)) (node (node (lf 117110136316053) (lf 16107044871) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091751) (lf 16040845519) (lf 130307900350637)) (node (node (lf 10805813397) (lf 109962437656616) (lf 10805813397) (lf 10805813397)) (lf 35738222026805) (lf 53332287348761) (lf 1085498367650955440)) (node (node (lf 56628540203047) (lf 138551351017536) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421881) (lf 52232909938767) (lf 16980353213))) (node (node (node (lf 1679533) (lf 14362386518) (lf 1679533) (lf 1679533)) (lf 62125695688745) (lf 128107668906181) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 12483436602) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023607) (lf 5704933443) (lf 62129856929895)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 119311441764505) (lf 8121131061)) (node (node (lf 1384489) (lf 125358553464916) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 6510321697) (lf 8523817025)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 131956025983066) (lf 128104984289445) (lf 128104984289445)) (lf 7822338331541218279556) (lf 129757943210180)) (node (node (lf 1187977) (lf 10200743943) (lf 1187977) (lf 1187977)) (lf 3691405347) (lf 1053962173398212802) (lf 9150634525732254580904)) (node (node (lf 101715094462613) (lf 16107315312) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184567) (lf 120960776315028) (lf 131407411994799)) (node (node (lf 55528088969251) (lf 128655075131446) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148527) (lf 999920078253801626) (lf 8121147449))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 130857454854310)) (node (node (lf 46731190542357) (lf 14362001415) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524820) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 50031738707987) (lf 10201333784) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405433495704) (lf 122060287959238) (lf 132507192107217)) (node (node (lf 6641602578041397330052) (lf 138550948364346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866551) (lf 139103053717709) (lf 2089147))) (node (node (node (lf 237585) (lf 12080685108) (lf 237585) (lf 237585)) (lf 11879702699) (lf 3837319128084159971396) (lf 62129454227529)) (node (node (lf 7822230220957683957892) (lf 16912449543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954168998) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 14832345237) (lf 11275075624) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 53332287332425) (lf 958547)) (node (node (lf 127004935774371) (lf 119860189937736) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389089) (lf 69825364451359) (lf 8523604031))) (node (node (node (lf 647185) (lf 1089632) (lf 647185) (lf 647185)) (lf 106114751783085) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 100615985488019) (lf 13422960712) (lf 100615985488019) (lf 100615985488019)) (lf 35737953542185) (lf 5839151123) (lf 61030076833871)) (node (node (lf 53328528793625) (lf 125356405981236) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138589) (lf 136903762026697) (lf 7852564565)) (node (node (lf 57727112241189) (lf 136353669906516) (lf 57727112241189) (lf 57727112241189)) (lf 55530236715075) (lf 7181475939) (lf 8389599345)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 15301640288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172896167501956) (lf 1062977070777794724)) (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 6241755205) (lf 61030211084363)) (node (node (lf 101715631349909) (lf 16912621692) (lf 101715631349909) (lf 101715631349909)) (lf 106115288703145) (lf 1761367) (lf 9372026984762366017710)) (node (node (lf 55528894308389) (lf 139650191573046) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 68725987057755) (lf 16712007896))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 11611234469) (lf 138553901154406) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 1908841)) (node (node (lf 86321931657363) (lf 786439) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 14027448519) (lf 68726792429645)) (node (node (lf 837756402579759250) (lf 131951596797976) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638710399003) (lf 122060220711062) (lf 132507057856721)) (node (node (lf 8412526040113757855876) (lf 117660629778496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371810785588751548590) (lf 1135028616763703452) (lf 1144052859522465978))) (node (node (node (lf 1286289) (lf 12483338298) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 114912455614661) (lf 57731139051561)) (node (node (lf 30238650343447) (lf 10200743953) (lf 30238650343447) (lf 30238650343447)) (lf 104465886920854) (lf 132505178595533) (lf 139104127590605)) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 48933972287513) (lf 974899)) (node (node (lf 100617059360931) (lf 128656283091016) (lf 100617059360931) (lf 100617059360931)) (lf 869299194305118384) (lf 140202699579599) (lf 17114587327))) (node (node (node (lf 1695889) (lf 15436128358) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 1663051) (lf 132506789388489)) (node (node (lf 6715326495144419672198) (lf 14362484822) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279119913) (lf 48933972254741) (lf 69826438291535)) (node (node (lf 106113677910169) (lf 136351522422836) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 1117012018962530504) (lf 8121147495)) (node (node (lf 3837174995301750325284) (lf 14362083414) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 55531042054213) (lf 6913024035) (lf 8389533761)))) (node (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 16643981408) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 4353927054535982596134)) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (lf 4279914871868140961812) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 119309428007061) (lf 98966247473176) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280873) (lf 4353854988144777773078) (lf 1974385)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 68725718605853) (lf 136904768684216))) (node (node (node (lf 1122313) (lf 1089543) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 8486430125394151096454) (lf 57731273498665)) (node (node (lf 117108525670547) (lf 15435874311) (lf 117108525670547) (lf 117108525670547)) (lf 4353710855362368126998) (lf 14966972619) (lf 132507057873101)) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (lf 270248416591036442) (lf 66526426882133) (lf 1085498367919587536)) (node (node (lf 30239724216359) (lf 126456722931776) (lf 30239724216359) (lf 30239724216359)) (lf 1581121) (lf 53332690034767) (lf 8389500989))) (node (node (node (lf 1417349) (lf 13422862408) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 128107668906183) (lf 66527500509225)) (node (node (lf 47832447049751) (lf 12080021521) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813337) (lf 1080978823360118928) (lf 8855504637150434525356)) (node (node (lf 10671579287) (lf 100067638165556) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 66526963769369) (lf 531488534281470002)) (node (node (lf 6715398561535624495238) (lf 139651399532616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 869298094524989600) (lf 1144036915530088606) (lf 8523849825))) (node (node (node (lf 1433759) (lf 16107217008) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 113813212455107) (lf 128108474212521)) (node (node (lf 1253401) (lf 1187936) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 4280040988602572242964) (lf 132507192090831)) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (lf 9298010295745849426076) (lf 1117012018828214424) (lf 8523800663)) (node (node (lf 3837174995301750308872) (lf 131955757547606) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 125907571876035) (lf 4280131071041755430948) (lf 8120967233))))) (node (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 125358956118106) (lf 128104984289447) (lf 128104984289447)) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 270353) (lf 17046683653) (lf 270353) (lf 270353)) (lf 3557187619) (lf 981897982156300482) (lf 9150666052579048063176)) (node (node (lf 3246879176145877762056) (lf 15704342545) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 136901614297269) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 93469629776035) (lf 12214599734) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244511) (lf 414381199000682522) (lf 2039929))) (node (node (node (lf 1220741) (lf 3211559) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438178) (lf 131956697071716) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 128108608413863)) (node (node (lf 46731190509587) (lf 13422878792) (lf 46731190509587) (lf 46731190509587)) (lf 101716973625493) (lf 14832738501) (lf 59930565189709)) (node (node (lf 32437539397651) (lf 116558433779736) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 122610110881943) (lf 62129722499121)) (node (node (lf 125905692598437) (lf 128655343566906) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117023) (lf 121510733455565) (lf 2072763))) (node (node (node (lf 6198790635083801870468) (lf 11274616837) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449485359) (lf 138555109113976) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 66527500754985)) (node (node (lf 117110136348821) (lf 16107233392) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091735) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 12684894365) (lf 116559507521576) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 66526426882121) (lf 1085497268139327664)) (node (node (lf 88859811120685952352403462) (lf 139650862661696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421873) (lf 69825364451415) (lf 139104060407996))) (node (node (node (lf 918828892453732484) (lf 14630469637) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695672361) (lf 119310502109321) (lf 136905372803303)) (node (node (lf 100615985504407) (lf 12885426193) (lf 100615985504407) (lf 100615985504407)) (lf 31339772715033) (lf 5704933395) (lf 69826572574827)) (node (node (lf 14966841503) (lf 117659824472116) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 136903762043081) (lf 8389566565)) (node (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (lf 111063963566275) (lf 6510223393) (lf 8523751521)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 136354072559706) (lf 128105521160357) (lf 128105521160357)) (lf 8412634141899923931268) (lf 129757943210148)) (node (node (lf 1319057) (lf 10201653272) (lf 1319057) (lf 1319057)) (lf 3691405331) (lf 1679437) (lf 9150666052579047833768)) (node (node (lf 119307280507029) (lf 16643981329) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 118761551593620) (lf 140203773452495)) (node (node (lf 55528894275619) (lf 131953610063926) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148511) (lf 1810525) (lf 8121131065))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 128658296356966) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 127558852591782)) (node (node (lf 46732801155093) (lf 14362402902) (lf 46732801155093) (lf 46732801155093)) (lf 101167217803412) (lf 5436465223) (lf 68727060930661)) (node (node (lf 87421711769747) (lf 125354526933016) (lf 87421711769747) (lf 87421711769747)) (lf 9150449853405299277976) (lf 122060287959190) (lf 132507192107185)) (node (node (lf 8412490009117514285188) (lf 139650460008506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833775) (lf 139103053717661) (lf 1925339))) (node (node (node (lf 368657) (lf 12214255621) (lf 368657) (lf 368657)) (lf 11879702695) (lf 3837319124235667931144) (lf 62129454227497)) (node (node (lf 7822230220957885309060) (lf 16912539772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465954168982) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 14832607389) (lf 125355600674856) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 66526963769429) (lf 958515)) (node (node (lf 100617059377319) (lf 13422559304) (lf 100617059377319) (lf 100617059377319)) (lf 106115691323553) (lf 69825364418639) (lf 572022031244836926))) (node (node (node (lf 9961593105864873607174) (lf 15301640197) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 118208171532435) (lf 14227767313) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542169) (lf 6107586627) (lf 61030076833839)) (node (node (lf 53328528777241) (lf 126455917625396) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 119311307448473) (lf 7852564533)) (node (node (lf 57728185999399) (lf 138552693194836) (lf 57728185999399) (lf 57728185999399)) (lf 55531042021443) (lf 6778806339) (lf 8389599329)))) (node (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 8560118005452542083208) (lf 15435874400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 1892455)) (node (node (lf 3025491222364862709779) (lf 12080701492) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 64324987297813) (lf 7315497029) (lf 61030211084331)) (node (node (lf 119307817394325) (lf 17046683665) (lf 119307817394325) (lf 119307817394325)) (lf 106115288703129) (lf 47834326425623) (lf 8855513644349823500462)) (node (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 53332555816989) (lf 16712007864))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 139653412798566) (lf 11879686309) (lf 11879686309)) (lf 127008023044291) (lf 62129454243941)) (node (node (lf 99516071190675) (lf 1106016) (lf 99516071190675) (lf 99516071190675)) (lf 31339772698647) (lf 14966989007) (lf 68726792429613)) (node (node (lf 981871590655615122) (lf 136349643374616) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487963) (lf 1777753) (lf 132507057856689)) (node (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (lf 9371810785588751548574) (lf 1135028616763637916) (lf 2072701))) (node (node (node (lf 1417361) (lf 12885426181) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 119310502125765) (lf 66528037642313)) (node (node (lf 47830836387863) (lf 10201735192) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 132505178595529) (lf 139104127590573)) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 66526426865689) (lf 811091)) (node (node (lf 127005338427555) (lf 131954818023496) (lf 127005338427555) (lf 127005338427555)) (lf 869299194305118368) (lf 140202699579551) (lf 140203706269886))) (node (node (node (lf 1302663) (lf 15704342533) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 58829979623499) (lf 132506789388457)) (node (node (lf 7895918115861830975622) (lf 14630469649) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279119897) (lf 4280059004650550607940) (lf 69826438291503)) (node (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 977398781112287384) (lf 8121147479)) (node (node (lf 3837138962656239321096) (lf 125358687682646) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 55531042086981) (lf 1876069) (lf 8389402689)))) (node (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 16912449632) (lf 58827831877675) (lf 58827831877675)) (lf 56630151028807) (lf 4353900032388126785574)) (node (node (lf 84672462880915) (lf 12483354682) (lf 84672462880915) (lf 84672462880915)) (lf 4279896855820162596884) (lf 15906480331) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 100065759117336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 4353827965996922093590) (lf 62129856946257)) (node (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372719) (lf 53332555767885) (lf 136904768684216))) (node (node (node (lf 40134926082057) (lf 1089553) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 139653681234026) (lf 15906218149) (lf 15906218149)) (lf 8486466154191170060422) (lf 66528037642343)) (node (node (lf 117110136283283) (lf 15436144742) (lf 117110136283283) (lf 117110136283283)) (lf 4353683833214512447510) (lf 16040714443) (lf 132507057873069)) (node (node (lf 10537361557) (lf 100066832859176) (lf 10537361557) (lf 10537361557)) (lf 279255615845777434) (lf 48934106603545) (lf 1085498367919587504)) (node (node (lf 56628003282983) (lf 128655746220096) (lf 56628003282983) (lf 56628003282983)) (lf 35738221944865) (lf 69825498701915) (lf 563013732344234044))) (node (node (node (lf 1679493) (lf 14227767301) (lf 1679493) (lf 1679493)) (lf 16040583343) (lf 128106595147913) (lf 132506789404901)) (node (node (lf 84023517546408279781031942) (lf 12080783412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136309) (lf 1080978823360086160) (lf 9298240007368015970476)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 66526426767385) (lf 8389599349)) (node (node (lf 8486285992611741450374) (lf 117661971955796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1597507) (lf 1144036915530023070) (lf 8523849793))) (node (node (node (lf 1695903) (lf 16643981317) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 120410416455883) (lf 136905372803273)) (node (node (lf 48932092846103) (lf 15301640209) (lf 48932092846103) (lf 48932092846103)) (lf 66524279021593) (lf 4280059003001081724948) (lf 140203907735783)) (node (node (lf 2617548835) (lf 109963377180726) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 1794139) (lf 8523800631)) (node (node (lf 97318121824421) (lf 136353804124246) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289283) (lf 3984965149814424109092) (lf 7584096321))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 126458467762266) (lf 128105521160359) (lf 128105521160359)) (lf 125908377215173) (lf 128108474179749)) (node (node (lf 401425) (lf 17046741118) (lf 401425) (lf 401425)) (lf 3557187603) (lf 1053955576194228418) (lf 9150666052579048063144)) (node (node (lf 88520954929301) (lf 15704662122) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719529) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 14967087323) (lf 8121147497))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 1053944579064430763) (lf 136354743648356) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118210990497987) (lf 131407143297191)) (node (node (lf 46732801122323) (lf 14227767303) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 15906480325) (lf 59930565189677)) (node (node (lf 50031738724379) (lf 117657945423896) (lf 50031738724379) (lf 50031738724379)) (lf 7084382990303170461848) (lf 119311441649815) (lf 4169459615997977296944)) (node (node (lf 125906229469349) (lf 131953878499386) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309487) (lf 139103053766869) (lf 2089195))) (node (node (node (lf 7379382255801213173892) (lf 11275378728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 57729259987013) (lf 57731273269289)) (node (node (lf 6641530511650192507012) (lf 16643981319) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107859607) (lf 1712209) (lf 139104127639725)) (node (node (lf 14832378013) (lf 117659019165736) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 48934106505241) (lf 974965)) (node (node (lf 96218610196643) (lf 116561655005256) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 52232909938719) (lf 2089087))) (node (node (node (lf 253969) (lf 14630821978) (lf 253969) (lf 253969)) (lf 62126769446953) (lf 128107668971721) (lf 132506789404873)) (node (node (lf 118208171548823) (lf 12886089792) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 6107619411) (lf 69826572574823)) (node (node (lf 8191210140627843104918) (lf 119858847760436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 119311441666201) (lf 8389566549)) (node (node (lf 31338833174565) (lf 128657088397396) (lf 31338833174565) (lf 31338833174565)) (lf 1613893) (lf 3579091739248066953248) (lf 8523751489)))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 138553095848026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670170696942895236) (lf 127558718357668)) (node (node (lf 1450129) (lf 11274616839) (lf 1450129) (lf 1450129)) (lf 3959840803) (lf 5436448837) (lf 9150666052578913616040)) (node (node (lf 119307817394327) (lf 16644186232) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297257) (lf 120960574849172) (lf 140203773452463)) (node (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 53332555817045) (lf 4464643554372395663416))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 7315234853) (lf 131956831289446) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 46732801187861) (lf 14630469639) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 7449731143) (lf 62129722662989)) (node (node (lf 102814874558611) (lf 126454038577176) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 118761685827734) (lf 132507192074449)) (node (node (lf 8412526037914533249156) (lf 109964048269376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551833759) (lf 1135028616763703500) (lf 1925307))) (node (node (node (lf 630801) (lf 12214902838) (lf 630801) (lf 630801)) (lf 12819243183) (lf 3837319128084159971336) (lf 66527500738633)) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (lf 101167352037526) (lf 101553901350691461298487312) (lf 139104396091597)) (node (node (lf 1302559) (lf 126455112319016) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 53332287332377) (lf 974947)) (node (node (lf 127005338443943) (lf 125357748158536) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 122610245099727) (lf 17114718431))) (node (node (node (lf 1302673) (lf 15301910628) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 118209782145171) (lf 14228267092) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023605) (lf 6107586579) (lf 69826438324303)) (node (node (lf 53330676293657) (lf 128654940913716) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 136903762026649) (lf 7852433461)) (node (node (lf 26940786647049) (lf 139652204838996) (lf 26940786647049) (lf 26940786647049)) (lf 46734412161093) (lf 6778806307) (lf 8389599297)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123400) (lf 15704342624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47833655337027) (lf 57731273252903)) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (lf 2213861519564692815892) (lf 14027432139) (lf 16040960235)) (node (node (lf 101715094446217) (lf 17046839422) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184565) (lf 4353854988144777773126) (lf 9372026984762365821102)) (node (node (lf 95119098552483) (lf 109963645616186) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405495) (lf 68725718605909) (lf 16711876792))) (node (node (node (lf 1368199) (lf 3211649) (lf 1368199) (lf 1368199)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 127008023109831) (lf 66527500755045)) (node (node (lf 117108257235091) (lf 15301640199) (lf 117108257235091) (lf 117108257235091)) (lf 2287648496959042666518) (lf 16040730831) (lf 132507057873125)) (node (node (lf 981886983952629915) (lf 138548666662936) (lf 981886983952629915) (lf 981886983952629915)) (lf 279256166205636650) (lf 53332287348821) (lf 132507057660081)) (node (node (lf 30239321546787) (lf 12885688384) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751483038) (lf 1826911) (lf 8389566573))) (node (node (node (lf 1679505) (lf 12885991488) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 128106595147973) (lf 66528037642281)) (node (node (lf 47832447000599) (lf 11274616849) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558581) (lf 132505178579145) (lf 9298240007368016167116)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 66526963769417) (lf 811059)) (node (node (lf 127005875298467) (lf 136352864600136) (lf 127005875298467) (lf 127005875298467)) (lf 869299194305052832) (lf 1144036915530088654) (lf 8523849849))) (node (node (node (lf 1433735) (lf 15704563818) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 7896026205551489900678) (lf 14630920282) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953443865) (lf 3394597273064513765396) (lf 132507192090855)) (node (node (lf 725166411895472272) (lf 139650057355316) (lf 725166411895472272) (lf 725166411895472272)) (lf 7084401006900703232156) (lf 1117012018962530456) (lf 8121147447)) (node (node (lf 3837174991453258285064) (lf 126458199326806) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 112713432342723) (lf 57731139018789) (lf 8121098337)))) (node (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 17046683744) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 4353927054535982366758)) (node (node (lf 1220629) (lf 12885426183) (lf 1220629) (lf 1220629)) (lf 4279914870218672078868) (lf 14027432133) (lf 62129722712165)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 4353854988144777674774) (lf 62129856946225)) (node (node (lf 125905692565667) (lf 12483035194) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372703) (lf 68725987057749) (lf 2089213))) (node (node (node (lf 79791760533807327459983364) (lf 1187973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906349229) (lf 136355548954736) (lf 15906349229) (lf 15906349229)) (lf 8486466157489772093574) (lf 62129454243913)) (node (node (lf 99516339658901) (lf 15704342535) (lf 99516339658901) (lf 99516339658901)) (lf 4353710855362368028694) (lf 14966972615) (lf 139104127639781)) (node (node (lf 12684861595) (lf 102265856147496) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 53332287348809) (lf 8892402629997261095088)) (node (node (lf 56628540153895) (lf 131954281152576) (lf 56628540153895) (lf 56628540153895)) (lf 4362477601) (lf 69825498701911) (lf 16980484317))) (node (node (node (lf 1417373) (lf 14228168788) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 119311039013061) (lf 136904835916005)) (node (node (lf 87421443301523) (lf 12214255633) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558569) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 14966579355) (lf 105565196386356) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 119311441764553) (lf 8121131109)) (node (node (lf 8486322024707362447494) (lf 119860995244116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13356277955) (lf 1144036915261587614) (lf 8523817073))) (node (node (node (lf 1695919) (lf 16644087928) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 129206509478091) (lf 136905372803241)) (node (node (lf 3246879176145877778452) (lf 15302008932) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 106115288719541) (lf 4280059004650550493204) (lf 132507192058063)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 423388948615282762) (lf 7986798679)) (node (node (lf 101716168335525) (lf 138552827412566) (lf 101716168335525) (lf 101716168335525)) (lf 125907840311491) (lf 4280113054993776934948) (lf 14167657960940944228416))))))
set_option maxRecDepth 524288 in
private def p2477955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc1a083d69713107c28b4b8796fe23825c2c74512152e0e319808f11fe2d6c324890a9703238448b8b7f87420f625bec0ad05352dee1f985f896f31d4c3a380ad03260bc414e4b778d4617e25bac3e1093210425b9c17f058e0ab25b8c30716df074410b4acd86e22b325b6c4a3093e182a5b5c70103aa18aa5b4c30705952d9e513871b0c9618f421789d6961710dc5854b65894a102a5b1c015086a18a4316870103b52d864e68b5f8aca27ca5a6cb4d16be250c32689ce96bf1964325894c96bb1c043a14b5b80aa015c04886df0e892d664ed865314552d365a68a2496af242c3f2891696ab0bc45a9c03d02092d46500856113dd2d3e140828312f21eac4c94b4d93aa194c4a94b4b96962744329894e969718e431d894296931e7c3d18a470b7a28325a3c15502c20f5a5a2c7f10fca29145a1c79f148d2d061d187050fa92cfe38184d50e852cf61b682aa967710b43144b398dfa18a259bc5630a5d2cd6333862a966706d40fb4b3184f20f4a596c1c704292c2e37f862895f306d43184af1882a18c256dc6fd0c552b560da82b8959321d4351886c95730c743ca4861836a0b3a42ac5690f3121461c482b8909b107c30e4849863a1e5a422c6330cca19c455c481f834e19d43064725883e186207ec0fd10fa1c94585888490170c4c579472581fa2cb443e460386262b5227fc35705510ef6036880b103d03f643080d7109a03f4067872501fa033c43080d7109a0ef456d885509fe2124434830b0f2a18cc010801b0c061dbc3b6885d10da15ac3388ac88c070c2c591885105062b1227fc86101ae213406780fd15b6215418580fb0c050ef642684ff077a2acc42a43bd961a212400f801b0f2e1e4c1878633108a07ec00f801d077a0a5a54ac7691529218643080fd15f22bc255cc871157221b257ccaf915f70b543cb4af190c203f45788af990d2158442e8021003a13dc2cf858f11021e8c4324af195f621545848849156621341408af915e12c7e1ef843a963b0c143cc4afd82de041257dc0fd15b7007400d8adb020903f658f80fd15f52a66365806481fb03f454c884d10d214d42ac8b1d10b12a6643080fd15322bf255cc021003e2ae2597c4070c152cb63f0886896571b3c3a24b078d9e2c1a592c3a115b11c96592872510a92ca63738b278bd21862551c41f107317a430e472585aa03ec301884905e2211459387948c07008400f801b15362bac58681b5073a1e543198b27108a07d441c88710cd6197c332885910da21e422887250bfb17f43a48602907320e4010801b003218540ee801102fe0aa4156836b019215ac5514b278c66008400d8ae90d062a8c4384b2585aa008400d82ed05ee21244228a9b03a21e5443886330d062a8a591c39705992c860e8862a963f150c4344b1d803e006c3cb8793061e0c2c319867d108a215443c8b1b84ce07ea58cc4c10e852c5e2178628962b09640404b138cca1e4a588c4150c312c3e2e486ef0f992c361828796961721a43f6879f11012c2618b879695f3007c00e87970f260c5c1908849108a06fc438865f15f12c1e368806495e3007c00d87970f260c843198af095fb2bf443e8535003e006c3c988690c66156442c868315e12c1633e87929607100c2844b0185120ae254cc5350f2621a454c855910b12a660da8a9910e21a0c0df884495ff1a0c5614afd8ab621a257dc8690ab621f227fc01d0036041227bc4f70e9613fa57cc86d0eda0a7257bc47b07c92bd61b682ff07a92bce13c83d895e307dc4224aef88120192576c4df09f52bae18282cc8dab1b540324ae98cda2b9e190879495cb06041124ae38ac21e62570c5610f2d2b7e0e882ce95bb15943c94adb82de21a256cc2ff05992b5e2e8853295ab09e41ed4ad38dc218aa568c76305392b3e1908279042d2b361b78064959710542974ac990b221e4563c4cd08a12b1600f801d05392b0e18d87989583069c1544abf8ebe1e3a55ec75f0bfd2aee20e8618957317a42ff4ab786161e52150c76f05390a5e14b874d05412ad63a3875305392ace1858796956310bc5504aaf880e11c2556c65f0f252aae2b5879295530c5c3ca4aa7885e18b2416c83110592a963b0878e9547216420f844c8b871dfc27385c30842145a550c55f0a5d2a7e37e8742953b0db41ed4a9b860a0b3a54cc42f0cd618b254bc7630f1d2a56141834b05312a4e3b583f30bfd2a462f485fa951f102428282af06d62a361b48064951713843ad4a898ac214b2543c60f0c1a129c3668064950b183c30684a708152a062608a809507072c336862c950309740404a7f8dc6285253ec1bf0c3529ee27c8a79925602b44b44a5d94ba000a53bc1870c2129d606b82ba94e706fc15c4a7181ae146a537c5350a56292a536c6110c1619e40d5481b9036204e0288807900e204a535c6e30c352006400800294d3000c028880110662042533c6c70d8a0192532c7630531298e217852a94c30fcc4e64a5f8efe186252ec06d100a20d440d4a5b903601b252cc2890eb5295e074852e94ab07443164a5381861432528c2ef12f5293e52789f30aae2722527c5410a8a2732526c2e312f60bbc4ad42e385ba0b8c4af463d8c7a289c5188635147d18f65268a210c7a2892526c6370c9228ba525ca4b149a27742a089e0949b153429d89f2949727ac4fe85371435) (q (ReplayFast.packedGroup 6 0x30c2b6890f11e623ec46e88eb0eea193c54b87e105de245a224c1e90bea20d45d384491706243c5df88fa97ab0c6c3ca4bd389be13e25dfc913011e02343fa87f111ce242c1ed879116b52e0e48987650bea241c2f58b830bf511263cf8448975b137c3ad444981f6027c29a807300de222402b891711f61e8c47b84890b7a2eb4477850508921d1c3a5875f0eda243c46e856b0ac202f447588f301ea222441f85170a36105420f80d707ca240c470801703ae2a6a224c09f174e2efc3d1844911ed2f460eb8630974b075c3164449811e0244483853503d223ec5d688ef0bd601cc03885fb0c0218cc3a187190c6623ec29a8bcf121e15ac3ca88eb05aa194c22488d9020a2ba45d24bcf976a23ea5bfc05700a62dfa5e6c58d09f12efe41a809f0bea14d402b80550db61f143d1858d0a0623dc477876b09c213e25d6c76b09c2163c27c4ba7906a1a7448386a31226015c02987c50f462dfe28185b0906b241c41a890f16fe1a8c4898ba7106a243c1a0809f03d22eb25bfc835121e0d0404f81e916fe2eb646e82f5052d2dfe3af89070bd60a9c1518b7f0bf52e9e1b68bbe96ff023c04586330ca2086446c48038ebe200a41ac341120e20d45bf869d0d3e2e9c4854b7f91f60d0441a8b7f0eda23741b688e70f3e2eb25bfc0fb03d2241c2f58b7f170318cc2fd4b7f80a620fc5bf81e9120e17ac5c085fa97971ba430c4b8197022f0e3298639121623644818ae91736239c5d6c7e9122d2e063198053107e192c5bfc8eb0ad603341518794906b241c48988fb0d461d943de87db0b26245c0f5c7a911ed07a64838b7f121e2e045e181e903d507be5e588ea83d717ac0c38bad11b2064c46e88e70a6a07ac04f883511e607bc46a856f0ae223bc475876b1797137c1e0c3f309f507be47388d903d6027c41a88f3030e14d417b8bd1019e035c15488e106820b341bf8bcf05ee04140f783c0906b14d42b2856911f623ac46a816f007a0d8e17b810483d7061c15641e99786239c5c08b7f121e14d416a87911796237418d8305063a236447088d506c6238c1c0828905760ae406b81b503d607a40df88f31206159441a88eb089a1054316436396fe243c5c08bc311ce2f2c46e831d11aa0c14470879105aa061c2fa808f179a23cc06b8bd1013e0abc1b1891316b62f225e8c53501fe2f3e0b788fa979b2dfc4878b811786239c5e588dd063a235418d88d90f220b540c385f50a6a023c2b2883511f623ac0b78653007a114408284cd013e242c157836316b52f2e3c882d5030e023c045819311b20c3c10988e1036a0a0415c83810712238c3d5891697872dfc4878bc306420c5c46c819311b92f0e5bf890f178618cc3ca4bc396fe243c3ca8907030e17ac5bf890f17022eb446c819311ba17d4047808d00ae01541ed83d906da244c36f8bc30cca2f265d8890a978723645c089070bd60244047807300e2240c5d8890b0e821b8438c861b074206fc4704bb18fe223ea5d6c08f0116083c10c81b50c6619fc336890b14d6240a5c0cb7f121e061c483808f011a022c5d68bb111ce2e0446e819311b20c8410c866d07b2240c3bc8781122e0e844704b818e8e17ac18b8b8111e620d4154836d16ee244a5c0c08f011a1e0c3bd8b8097632ec45e1890a978f0c141544bc38ffa23ea5d8cb7f121e061c29a8bab11e615942b488fb11d623540b78bc30cfe1e4446c8193007a0bdc46e8bb102092f0e5bf890f175623cc2b488d511f605bc2b288eb030e14d45e188e1178e23640c9803d05ee2374082830517612f1e047808b061e08625e1c7810efa240c5cd8916975b2dfc4878187011e022c3198bad12162eac479856511d6194c31c88d9120608645cd830f122e1df44704bad8c66023c045864d0c96236447582190aca0c3c5d688f296ff14d45bf8bbf91ce2e563fd88fa96ff061c483808f011a2e545df88d917861dc43bb891711c20c1c5bf4bc38ebe17ac047808d01162f0c16a8313060e1e3c46e88e10c6618dc32482810426240c48581b517360ae448b8bc586fe0e3c1eb835d11c52f0e047808d0116083c10c81b50c661e3c1ed836d11ba0b7417788e1122e07444818bc18dd2186a5dfc75f011e02340c9865111ba0db45df878f05aa0f6a5dfc36d011e02343bb88e1177b0bfc1ed4b95830e241c2f585f5011e023402b805512261b7c5ca88d903262ef446e87710eee245c47083a105fe0f625cac08f01162e543b98777120623840e88307041d2e563af8b950122023c045878f05aa1fac1078219121606d4334874112061b8430d4bbd8ebe023c04686510f1e0b5417387d717012eee1f885f897730fac20b844c976f06fc30e4bb58fc22ece3cf89169763027c1564baf8cca1e525c2c091011e1a7434f8b84975b1e0c4704bab8ef61dfc48b8903175319945cd4ba78122023c03980710e8a1d043cf86650e312e960b788e6906b15942b088eb07e623ba412c003104a201641a88049037206c0364ba3882a14725d0c0d705792e1e18d821885df023c04682ef05ba2e1c4734b9f81520a6a576c0ad15d92e763b9878e973702440478a9e973313845cbc58f09e920464088050972b024404786330c922e125c9c19315252e462f58091011e1a7434f890b0e8a1bf4319861912052e3e26f8b8d815a13e2401c64f16f5200640188009717) (ReplayFast.packedGroup 6 0x33c4684c9e91a0f19fc3ca4d058cf21e52678c307059606d40e889e50f5633c44f74d03860e2c8c0aa830719f227ac16583d9040a1e52680c3d907a605140bb4cf199e2278a601c683180533fe341879a99f333e467ec7ab13dd33ee27389de99f30c1c67bc7df0fae27a44f6827906ba0f4a67ac75f0ec6278c4b18cf3834e13fa54cc4050c151b663668a988daf1b5c03186d899e317a43bc86e70c3533be0e882ca99db33b43be8783140133b64c0877b132533ae4bc8783133533a651a877b13ed339e0eb82d299cb018402f86da99c71d2c3a38ce0876b05840b28a8887670ed403d83b299c3035c2a3851c99bf16b42d5806486ef0184031837699bb0c443cb4cdb8a6e2f0a66cc2ad055205240644cd7873e03941664cd58f521ec44d64cd394221eac4ce4cd18f02333e2f8875a950b2a14014860e999b128c26c4ccb8bd22dea664c5f10c35331e14483810571331633f8bd49987061c0fb4cc18336183265fc58f197b1dac27a4cbb851232e63c08a72996f13846234b15806e2c5265ac7810eb532ce13787050e8532c601280290a1932be2a584e1170532b62b28b04995719c43094ca985b22fe2653c283050225e2652c76f0eda278a651c5f1151532862b0850a993f12843a04c9d920618cc33f8c0d11b1326e0b085329933139c3ad4c978bd217ac5164c958f062962419c1930bf52066419881899270a0c3ad4c9187c2121a647ca0d0ad6272a646c41f191716e463f4c89807a027c0804c87804a00a42874c858dfa242a641c28305313206067851c98ff1dfc28b4c7d837e187a225c635089531ee54e88dc98f319c45544c77850229d263ac67d0c0131ce31a85f898e31fc44854aaf8ad62aba637c7f1122531b629f84df188d31ae3b58b7a98d32ec44894c678fb6244a632cbe70c150bbe17787a318c9112e1f9844a98cb0bbc48988fb0fb61ea448b4c638bd218ec6054c618abe298a62fc7ed12253176141834317f1301e2f48bff8d5a2dea5e2c31f07a11806048808b111201cc237847107f21102177c2ef121e23ec3f089170f3e3172177cc5d05de2eca223c78117fd0bbe47d82ef0c02317447d87e512162c4c4818779180e23dc2de87cd011e02341bf8bc5088e0f62603c091011e1b843a08c070d72240c3748906978b023c0468bc4965318d43bc8b2898bb014c02b85b498b730f446e4c598cbe18aa557c677155d315e27385b90a82145a557c09101162aba62ac53f083e314e266844a989f313c4874c518ce21d12624c1a70cc6183a623c76b17052a76047808d062e2a72621c28305352f7e2f585fa903b20740364bcf87ae2e261bf87cc96ff197430546018a6a23dc046808b00a6015c47d85b10b6a2dfc6248601023a158c2b6856f05aa23cc475890f0eea2e2448b8c43152e1fec46e831511cd2e262b78c468c0323ec46a8bcf121e15ac2b088eb11e6139c2dc879f16ae180448b877b0a6a2e2448146018b72139c29a8091011e301c33286f70f2a1d1436488ff17be19945df830511b22374329876d0c01313e3f088fa989b139c28d4c498f3e245c2de80cf0a6a312447984e70ef6146a625c6e10e8131262b08917188f1f844874c458fee242a621c6330c8619544818b9b121531063c18c3f89ce16e428d4c3d811a022c18e856f184530ee2738a709873023c04683a1186f0c2c1ec4c3586961ef2619c9070df21d02618c90f185f1fb447d4c2d86821ef2615c19303ed30a63ed88fa984f00f40fb4c2580de2224085809701e5308e061812298430e5c4714c1f8622048260ec66d11b1306e3fb890e98331b8c60bc5f10c312b2e0678aca982b0a0414c4c138ffa239a608c90b0fee23ea607c0e9166d30363b681931521302e0c985fe981315a44244c078122023c3328742980b0244045842f0cd615942374c038aca1e62600c0ad05392ffe31986770d0623fc46c85e914f92ff62a983f309ed2fee140875a97f31dac5fbc19305312fd60c985fc97e717a43ad4bf181d20c240904bef8efe2e225f6cbe70c1d2fae26f8b8297d306fc46c4be787ce13d25f2c7fd12152f8e3bf8be189be2e225efca7111c12f760c9829c94e31e0c538426784ce07e25c7c76f0a6e2e3a5edc53d17b31dbc5c74b8387e613d2224c907170607a42244bd78d4617ea5c1c1e9120e17ac2fd869f121619f45c188ea9787137c27a44498bd611225dfc08f01160c3c5b74b858f3e244a0f5c1eb0a6a15ac47788fb17a6167c2c789130f4623da0f5c8eb11f607ac319864b17850bbe3f488e683d7241c0f485eb03d62eac5c2890a83d723ac17784e703d52eae2f58ba685df241c0f485eb05de2e0c4858ba78d3e17ea5c8c0d711c12e0e0f489070bd62e0c5c2c5fb120e0244047807300e21a745c286650e321d025c1c601175607a44838091011e1e543328903083e2a4434e87410dc22e42300c1e9120e17ac3c88449970a17ea223c30b11c10bbe483853503d223ec2f586330c9618e4485890317562e6c48b85bf170a1804223851683df14d404f844911aa0bbc477876b170615a42b881ef11e52e0e47d890f120e07a422488d505de23bc2f58b8311e6159c475864f15252e0e48789070892235417788ef0ed6046c2f5808f011a1dd426f87e10ff6245c47383d907360e844718a5911c120d61f384fa85df046c29a856f0ac6))) (q (ReplayFast.packedGroup 6 0x36ae3cf89fe9b53259c2dc89649b4f27844ef85b913b936966d282e705e6256a6d2c93b05ba24f2468c34311a1368e6d18da5140617144f94da58b7a16fc4f84da3943e28042dc8a1096932d2450d4da19436164c5064d9f8ba617540074d9d896a12fc2374d9b818a0dac1554d9981ae147a6cbc98b0d46261a6cac94b0aae250a6c9ca2b0ca225626c8c15902ed363e36c8065081218426c6c25704b606120eac1d50c61362e339860a9b13199c3144c87897e12ec1f2405d80ba01642da8c869b0f00e401a852e9b0b1fc44994d83896a13726c0c54714e12f062f88779178135fe1c3838f12f535ee6bd8d7d947a1a8c5154d7b947a35e451541ef83de23fa5bbcc9716ed35e62f585f89acf359c51b86a3144935de2668d75807a113a6b9ca2b12b228d44c985e90f022eda2edc027004a0ab22ebc5db00fa175a6b8c16301e935be6b78d710aae15744954d71939a156c4914d6f943624d42ac89d69adb100c2344d5f87f211a26adcd5f1ab529fe53f8a169ad7193432b8a268093022c0244d699ad224f417089189ad30bdc16f891c9acf1a843568a229acb24a406b89829abf357c4f985491255358e286814b0a11358607782cc9abf15042ad89269abb22542a088a49a9700446a54d5b943627f42a189349ab325a44b2854112e5355e03081329aab00e401b86308a2b145415e48c1830223026a9c91b0622256a6a8c1931529353e31a894e9a9b261c188892c9a9702f46a4c2ad055608ec0d64ccb881a1422603c56b17ef19ac3cc48d185060bac5fb48cd8ad6232633b8798918b1e0445e48c1846606aa45ec28907020b7c53948b98a8629c245ac76b1a9122c63b58cca915b1d9c60348a98a722f8a00bc87b002d229643188ac9143217c454489d90ae228244cc84f1131220e44188bc912b21ac45a489190fe22e2446c887116121de43b88a49113216c44e487390962252433c843111920fe4398890906321bc444482b908e20c2411c853105520864338822810320fc4104033804600ca024c023009101160118044808f008c023403f810600fa020c083008100fe015803e808300ac020400f801e0202006c00d0101002e0058080802f231400b48ad915a005a454c8a9002d228645080169133226400b48bd919a005a45ac8b5002d22e646480169163234400b48a59182005a44ec8a5002d225644a8016911b223400b4891917a005a444c8b9002d20c644880169057227400b48239162005a410c889002d01de03b801680eb01d400b40398072005a01bc037002d00ce019801680f301e400b4035806a005a028c82b00a1000e4188002902f20c4411481590622082407c831101d014640b80509013205402840039012000a6a4c5eb15152a3e0148a8e999718e46654b63801e2d8a603c63f180d351e3c18ce098eb15ac63a4b5b811e2d6a689c3251a2535161848cd6981b18ec6064269810e09a2058c01d0161037601680dc838b00bc0e244238062108a01fc01b007d133e04484ce8083006c0204d43862e13fa679c31319e533360488ccc963f00e458f4b6580522d925dfc66d177d2d163fb8b4489bb024426e44418072110221cc039087110f601c843c887f00e421f443b807210ea207c029081d0126019804889b3024426c44db8122136a063c025018d032601280c881970094065427d811e09f213dc08f04f501160198044808f00cc0234177811a05da540c039150103ce01a80f281eb00d407a40f7806a03da0efc03703bd076e01b81da81f300d407c440b8052102a066c025019909fe047827e8367009c0d94179811a05e20f0c03703c1077601b81dc882300a4208440d80521032209c029082506c601381b0835b009c0d641af804e06ba0d5c027035533c60468cf0992312646484cd399aa334a5bac02916e935062a48a709a6f010c0904d2d89a211a2683c4370c611e6e3cd839b13de341c1908d2c9a0f34dc3cd839b13de341c4f04d3f883e17142738c7e9a0f1f8468389ea9a7b05d41ed4d3b898612d43a14d398e7a12dc3a24d378f360e6c69ac9ef1a6727a4698c7e513c12b5656a862a9a5f29c44924d2d99f227aa695ccf913dd34a63f689e09a4f346c4f7479b8f3618cc57389eb0f5627bc3eb87a513d934961ef862c9a4708042354d098086048a67ec1b51a1d33de1908d0490530694306481982760f523cdc79b12fe20a44e38d0913d61ddc67e8cf705aa0c7c189892512c6157454b46bd89ce277235dc6bb0d7a0192036c81900d9305e20f8c169a43171468fc4e70a2d34762c989de9a371f6c4f04d0f85021e0c06b8d0e9a130c8468487ab13de1e9468cc7d913d9340e33c879899f31f844f04cf58bd2278a414c79b12fe33d416a832113d60c7c49283131052258a402c805000520a63b1877713c2156c3c7480780a2201c4144cf58f3625fc67c87831a06249468b89eb19ea1524174878e9a2f1a0c3ca4d158c562792681cd0304f227a468989eb0fee2782681c3d306ba27b44f08d031a271a0c6854d1180860472687c2db057934360c382989a1715c43cc41c18f0207042f9861a9a071fb44f54cf999f227ac3d58cf713dd34061f385fe99f3300c4ee4cf182a604ec0bb479b860e23bc16581d113ca33e44f58d0319e218cc682879b13c618e431a89c713d215c413c8d0099e30c1c67c89eb1a0a) (q (ReplayFast.packedGroup 6 0x244418f590f5621cc42987a90502211c0028009000e3d644398883069621ac02e885f1ebe210c19187951e4a3c8a423c84710d53c9e3cf8882908f0b5416e82d910fe211c79387949ecb036c28d4f638eee1e3a7b0c64d1df13d7e0568eee9eb300940138f589ebb0094013836d055d3d6e2ab886a9097176c4254f59862e0ab27abc7f710d53d563b08bd29ea7159c2964f51839a0e741684bdf8ca21d8c0c98bde9e9f008c0138f489e9b215c7a5c7fb10d53d2613c82189e8f139c64a4f4585ca32ea7a1c883107b1fc4435483b8c521abe316870103b517b62708cbc8033064c41e883b00321abc2f68a929e83085410c824d04fd0a860c982a09e7f0d0414d4f3d837e1e0430d4f3b8012001c00286650cfe20fc631882a9e7315a479bc3250f2d399e03e843a8bdf00940118e668bdb17b42f78a689e4b19c4792886e9e6b02b43b7829a9e1f107c2f88f0e9e67137c798c53d14e13cbe2e28a709e5b048c08f815502f13a662368e9908e13cae2738bee9e5318e42f48a5f883e297a6bbc41f1aed3c9e0048007000a19fc7914f258012001c002867f17f220aa1f6c3f507da29a2791c7f1002d3c8629b84df14e13c7e4358f1d8fd2215a78dc7e5002d3c660048007000a21bc32f8bef107d3c5e3fe80169e2b0b84789c78314e93c4608e815902f13c3e3718a5e8d8706545ef46c18d861b040324f0d81860aaa785c77f0a393c163bf8f049e13107c6a34f0786e60dd40324f05883e3c0e323861c9e030f7c2204eff8a1a27ba77ec1a70c193bee3b2835505d6064c77b4ef98eda2eaa77bc5fb0eae0a6277ac3050606356a779c8fb001a002c44a4ef1860a0b2a777c76f06960a6a776c15b01e5091e15d824705793bae0e8830f04292bbe285850d029a2bba546cd9b15193ba6021846c94d717c45354ee788063aaa772c00d001e00d2771c6f70c553b8629784bf163d3b7e2608b1e9dbb064c1f98e729db710245bf4ed98112020c22888e89daf194c2fd4ed587ce3ab2769c097018d3b4613b87409d9f1b245024ecd8c922532765c0ad02013b2611b827c96fb0bb45be4ec788ae0f7c2064ebd8a8e3af25d5c19317553b1632f8ab69d8700ac0178c2b116d1b5636986d49d8300c4016851c80a3014441746af87ea1abc5fa4ebf815a13ea75ec41f0c321d5428b4ebb8cca1e6275cc1f903ee08b413445f38be606e430d4eb787c212642064eb58cc22cba759c6771d63101c3074eaf89c213d2750c4171d413ab604f850e9d57157c2844ea98ac6142a464c57111913a9e30686110cee102a752c2f116f93a8e203850c9d4313a428b44879512328404b84869d3f158474ec65f0f313a6e08f8121028605e25fbc57117ed307e0748569183d298e2b28a629d3312cc26d4e97899a386a74ac559007a133432c844e890f158465085091d0a031c1ef858b00c21eb425c84869d271adc3054e918cba1b243064e8f947217ac5134e8d819e0aea2c0c595024e1602745c1b515e13a260af809c9d0f074c1654e85827a02640634e83806200ac6e088a29d03198458b4e7f882a113a5cfc28306922e7a73ec4c90836113a6ebc2891bad39ee24b84d89cf32374005800f001a21ca73bc541140134762cf8d1c9ceb051c0914e738bd218ec2ff4e71801a20aa737c00d112139b63568a909cd719c455b40fd8dd228c200ec5610ade249a00dc01d003603f40804e69880e184a733c0e9023d399620385088313320c1a3818914d1398e20085089cc335445094e5f8bd625ba72ec96f0dca25c272dc3f3089939663338b169caf1ba450b459d94321b9450b44e58b3a3844271c4e309ca201272acdd1086a2a12729c80f037200fc0fb4e51881618426eec5711bb9393e26f8a009c9b27141c0899297bb2f745154e4b8ad23372724c0e91c8938a62df8e289c8f390c0eb85330b9e3882722c567085e14ba721c1d7086e3882720c083010e07ea71fc30907a509263aa8a92848b091412481f29c7b27e470989309c7715946de4e39944a1b945114e37937a1b944df4e358bd627e2719c32306162472718c1b5178138be4318e1310850d1e1a3818f190538b62b88dbc9c5719c43ca4e2989be146a713c28306923896057829a9c4705641eb4e21801e002c01b4e1f807a07e270ec6b71c31386e01e84509c3319743064e178dee18a22d0c9b7118a26122cec5a10b3a204a70ac58f09c23842709c5691b5d38462a78b8c9c1f13bc0014e0d8ac21e4a705c9011176206a704c65b139d381e2ac8e05807a380e0b781029c03158c6ffc0e90a5937f60de81b914b937ee2b185089bf3183c305823d035537de5b684d89beb0c246f9c0e9059937c60df8bc09bdf264c46289c49bdb26bc185897c9bd70a6c1a087c49bd300540bf8a849bcf137c28b4de59bca278429c89cc9bcb14dc29f89c69bc717c464a4de18ce218326efc38f14e5377633b87929bb70c8c3ce4dd985b229ca6ebc38f0575375626084389ba71e844e94dd18cbe18a26e7c6c90c15373620083e49b9712cc26c439187260e4440d4dc98ade33726e3c0cf059937162b78dae9b871e8451e4dc1899a113a6dfc56b1b7b19ac3c94dbb8bd61d6a6dcc5710f2d36de50989f50b72281247bc8f7001e002c00688209b6b28ac3bd89f49b670c443ca4db1836a07e26d7c3230f2d36b62ce83f509e9) (ReplayFast.packedGroup 6 0xd461b683cb06a100a6122801706da0f4c18b80289087050c1eb48218f3e1e941dc45db828e05da122c245031b0c5c448879f031a2232122c00501020db403a8037006a01dc2ed827904ee20843cf87c50f4a223466f8245112a0aac1ea814b0192045458487e1112120863648757835a0aa22edc36d0f4a09141e9435182860aaa122c79f059e0ee20c6c7e1112901763ef888c805300a4448405985560abc18d81ac80531f7c3f58f27111900960de82450c35008e0c8818b14d100660c682850539002618382d0800f035c07f4005800a001c004884700320094443802311223d5c3f1887b113a00a41838f4e8053001c002800900b20094443802311221f8c44e8f5d10e600a4437805d107e18dc3af835110560bcc5ce4023804a221c00c88470012001c0028023113a2adc33e8f1b10d5017601288870032211c02e887f0cd62adc78f40258f3e0162011cf8b00b1006602c8f8d000a0024003805910b600641a8802910de211c7ae887300460b5418588431121008e0028009000e009445080231dd6176a011c007000a002402c8f5d10e6009445088670046224417a884e804700642898351108e001c01187950eae21ac4108f4d059a21ec3328f9a909f00240028007005221bc02c8f5d10e6006442d835110871dd43278a96804b216c0048007000a00942edc89100bb21ac7178058804b00a443783f30ed6211c0048007000a0094439805d108636cc4358f4d109d0176003800500120094439802910de0fcc00c84df0ed60d4475f40598012001c002888300b2389202dc0ad052d016600280070012220c7ac886b108e0e8400280070012220c00c851306a21fb43f8887f10f60c2c7b782cb059a1ea455b805d0cfa19944108cab10bd0066423805b00b200240038005114a21ac00c88830fda1fd43ed887f113a221c18583a10bb638a4658817707aa1eac1bd401990d600647c4885680330014004800710d600644488e2f8fc23d9a00cc007000a00247ae8873114a3de443d88471ed20c2c42f8cad156e38bc7b7885b00320bc44154f7990d63d360048007000a1fc43f28f67110532c6423839f01e20b322f7c67f0f390d464238009000e001429a8351108632c44488f79114a17bc1848f4c9ef300240038005196222442898d5c99630d44421853519ba211a1a8c3511ef2217a1a8c53519610a863348b20852f194c150419586a2065414b4f91819e0b4a7bfc76d11a13d6e07882d29e9f1a047a74f43849a0f6279dc4e71e852086423805b000e001407a82c900f605540ee83d90cca09f23abc847000a0b2c16786b1873e03d2011c009000e00144104019800e001400485db10e618cc011882b005221bc1f9876d0c66002400380051e760a845fa8017015e029c3588018804700a443783f3000e001400485db10e61db40118f6f107e005c2f488ad0bf2220c34f87a110ed0a860c982a10eae2a4a7a5c15507b1218606788609e87171428d486382de03fa427cf3b10f520f62cf8cda9043008c7b7883f002e3da44318007000a00244358f430ad6216c20f883d1106213c4108c8b89ce322a7a1cab3108d3bae6e48846995720fc655885a9c53211c2b485ee9957211c16680cf01d2218c26f841f1e1531b60aa8176804f1dec7144023908e008c013866d1dd5214e26f851c90970c240748b22805300a40048007000a009c655889110a6220c3f5887b1f22002400380051956224442988830fd621ec3f7889d1f2620ac4258c6d1f2e1d745ce883e90a7002400380051956224401480271eae21ec42986c91056184c70c8c6d109619cc41f885b0ee63d6c7a5889d1f2a2a5c4394cab99563d0c0048007000a005c43587e51ecd3d0e0048007000a32ac7a180169957211c0148009000e00140138e6b1956215c3648f7e9f3709640ee4f998aa63b2a012c847004a009c18282ac9f2f002400380051aba14d44238cb110be155442183090bdd3e564238025004e0bfc156484b85aa0bcc4254f93908e0c1c33a8f4e90a71b244294f918cba183a256c4ad099d3e3e1f48a689f1b215c7c5c86b1f131fa47b34f8789c2165c27c4f8586a2063c14c4f838ac614327bec6690c5538967be885686a71dbc1a98e248b9b173420d85169f03055407c4f1d8cda1e62423c84710ae001400380091e3a3dfe4418f7d8fea21aa78ecf1d1ecf1e7c4434f1d90d63c74423c847000a001c0048f670f4a220a7bdc0ad05413de62a7886a971705a41308b8a9eef06fc6874f758cee2b727b9c5bf1e413dc633e879c9edf19fc7a74f6d83b618c278cc6ef00d931b601480270c66183a1cac77d072a034c15d48538052009c33a86128bef1d8c27d829d0bee2a5a427c029004a169c2874847908e213c4294417882e2972429c009000e0014448886b0fc2221a427c005000e00247b38883108e221c4278f5d10e621ac78c8c6d05b6214c4528e1511423da62b08cb09c2b1dbc70a4c6d908e221c4358f19108638bc1918f690a6a15c42b7885b10be163c6364f19800a001c0048f6711061e8c4104c6d8f2a137c2df8c6d1e31214e4298f6b871e0a247894f69804a008c00283231c26048c08f817301f13d9e4238f59910e1f6c4354f23855a0f0c1574847909e002400380050f3e211c79188909e4b139c6a04f23800a001c00488830fda21aa423c005000e)))) (q (q (ReplayFast.packedGroup 6 0x1bf43a0869d1752243c3af8a6917ca17ec2fc880307ce2e544774be580aa245c5d4890f0ebe1d3c3c74b9585de015448b85090f4e07a2534c055122e193c325890f1752242a17dc055122e06d453488eb05f618cc3258c850c550bee17d88e1166a23ec53488eb0ab206d45ca862b17ca1994487875f1ec52f965f2890a983b01543d3891697cb23ec53488eb099a06d45ca8631082a18ac2ac844f0fee00f460e890e972b015448b86fd12162bc647d87f117090bee47d8055122e0bec4878c3911ce2bc437e8be495e329a447582fb121e2efc46c803d0ca623ec2ac81b50c6218ac20a866517d10bee02a8917172a239c1d08a6911d6313c01e82fb0c9e23ec2ac81b505a6033c08187f70bca242c22786fd15e1319e02a89171aa22e12627c8d9036a015448b8b9511ce30861d08b6885f70b5417e82fb11b2239c1d08cee94d306d453488e1183723ec02a8917088e242c60d8055122e111c48588fb1872304a534ca6900aa245c0da8447121623ec06b88f3180a306a608c415085e14744794ba391f6301433588f30c5a150c5d14b3585c20b9417488e711b22ba44874a6996ae06d447d8b3511de153c5c98a69121d2e4e4778c050cd623cc31684df17452d5e3c1877711e630144874b3594d236fc4874a6980aa245c60884478dfa2cd202acc4f1f5a239c02a87650eda31ec4894055888e2e4c47782ef1f5a239c2fa805300ae0154665444987ce386a02acb9311de158447988fb00aa111c4758fad11ce1f1c57488d90ca611245348b5697d337044854a698122023c33286f70e85015622388eb172623bc1778fad11ce17d4047808d00e201bc02a805300e6015c48185e90c7231d44798f8b0ade112446a8be90022004c206850f017a39e40d887af0f4229a41bd830b07b52fa65f488fb153a319a5f4c56f18ea01bc07a89030ef223cc46a87c700e6177c177808f011a01c402a805300ae39e4063850f081a00541f081b114d20c2c59183d9026630842c5875b09ce23da534c90300e223840f08d0f14d22fa27c5c4470bea3eb44738b9311de0bbc02980571997332c2858f679b8a2c240634ccb8026332a63ac2ef00a6015c65085611c42384c584840d184b004c06346019566384c0794447972623bc1778fad11ce15ac7b3890318ea242c3738ab311c2111c7068ca11c421e5c61284571541111e481856b088e180263accad18e93d9e5c988ef0ad63eb447388fb0122022c6028c070cd623cc185832308de16fc3bd88e111aa10542a18d98972723ec6338b9312063eb4473807100de01cc54e8ae91cf223647b386650f2a064c3b582d506160c8c47088d5050230025c9cb931ecf1f1c7c44b9380e601c40378fad11ce30a44898a9d1cf23e2c2f487790f8e023c0468f6707b20f6c1ae83b90f2a3d34319867d11b22e4c4754f6786160c8447088d91ece18ec7d84f8b8122023c37086e712161d043a1869d0cfa3e2a7dac46f07be10427d9c56f1d753ec62f4861a804f14dc0134faf82fe06b27d6c7e911f53eae3be85e90c7629f262dc76b0eda316c4774fa98432085c0bf81b094eb1df453a45a38b8a2fba1f7c7670b460fbc27a4fa78ece2f0a7d2c65f0f293e8e17082811f393e861838cee9f3f06841574b1b807a0bdc58d4f9d871229d252ac66314a93e5e1568097109d081e169820705993e5675584409f270fcc4754f8d8372000a7c5c8b111d52dde3b28b7696f71dac3258b7a98670244047869d0d4630ca7c4cb5711f53de63b98f6f8c861e3a7b4c7f511f53d9e047808b036a06fc46c83210cfe085a610c281050630844704f5d882a385a7acc1230242025c07c4f018186142a572c46f1e0211c2125c39705fe017c7ab813d02860cfc1e887af04962b941544f5785fe0aaa7a7c2790e793d3633f8f27861e1e5228ac7830eb2145278fc979135a37c44d24f1b859e3e6c1664f0780260322723c2ad055205247234eeb85520d7e1af836100c93b9615682a90c1a183c0a484a71c8f08fc0324e438cda2b0a717c31b063a0112714c25d077201f438b4e258a8e2fba5bdc69f16f538862b085089c1f12a40a680649b1f13b470741538b161ec40a9813b0265361e2a88a969aab1f1466fc50f0c120aba5ddc669039e18aa359c7650d662eea66cccb107aa05c40324cb184ee0f4a44cc8e1001a002c0078898995709e43a24c8d8fae1fbc4e2486791aa0034007800b10cd2ca614087830eda2fca583c28105ae0ae2577c16101e92b360a480c6951b1b8c4b74a87927625b44ad895f118a2572536c9f71976266a534c08f0116084c3c8820e800b00145464a67800a3c1a44ac0051dc91b5600286d48d8300143604887800a2bba43fc0051c8521ee0028e2090df0014723486b800a363a03bc00500ed01d60028074806b001401a4079800a01e201bc005006d217e0028d868073001401c485b800a355242bc00519bd1b6600286d88d77001435d484f800a3362423c005160d20360028acc89cb00145434195800a29b2032c00500c901060028a66803302b40b78019032a0414272880d00810f2e20f8b2884ff129c206424589ce32320c6c63f1e1d017611b827e8053091400b8029062e22443cf805c805300a4122836d000a005c03b82a9046a09f410588950f2a2d12014c005006e00d40c682cf000a00a403a80771041) (q (ReplayFast.packedGroup 6 0x1dec7ce4bb585063d7a5d9c76d1ded2ec63bf8ebc97573a0472a4ba990e2382a428c77d10a12e8e3c18c768b9b1dec2e64b9b8eca39b25c9c2eb1f092e1e3658eda8d871db43614b858ede38425bdc53f1cf92d6e3b78ea496771e0c6cc4b158be22f2a583c5eb16f52bc63808bba95a714ec7aa4aaf8ece3e1a541c77b1e75245e3b78e2692270c1c7a8490f81363bb2485c46d096611c241fc053001a002c007883e913b014c006800b001e2272483cb3b1207014c005800f001a216a47fc053162921ee006887a91f727b4524802713fd23ce0d5861091df0c4446448eb8cee1e52473c4070a1d238e17f83a10595200e1c78b0083df00440d0884e8123040c43081f6811f1da41aa82d7182901be692840a80ab0e240df8b0680a7014c037880300aa23fc048808f18a207ba037c06f1f11014e02a88ff10060244047879f0f4e244c48380530d3a1a84628890a91c306fc2f88f04900723ec4878c31176a244a177cab90ae907be48581ef0fca23ea0f5c5bf0a3d02360748303059d020600880c680df015447f869d0d9201ba039c76f180101c64278f9700223c6a037c91300a730bc487808100a6238c47d87ab122d014e039807100de39e402988ef0ece23ec2cf8c348103015447f88fb0fe21fd44858c7911cd014e02a88ff185e243c046807300e201bc0408e790ed219e4029890303d638343d487ab0f4e23cc47b88e3120e1dfc2738283199d022e33c88d88103015447f8679011e022c04041e986320ab2029c08d00aa23fc47d81e911c2004c200880305de388402948e183d607a4046805511fe198c47d807311d610e4470862891d7023402a88ff0cc6383461848e18dfa31c2040c1a7170d014e02a88ff00e60bbc029850f0802020421c8a8280a7015447f805311c215bc2828c49018d238602a88ff0cc6014c74e8ac3064a031a46cc56f0df30c943cc41e980aa23fc47d8aaf1005023647d8803011a23640f4890300aa23fc55788eb0cb21be20f4c05511fe1914323890f155e23aa046c8fb1006236404681e911c2240a28ac51514e1238647d88e1122f1f6c48b48e197522f2237cc6f9121523560da8ad28df32ea40f5cc29122d07a62b088f311f6015447f8aaf11d607a446a8559007a107c5f4805511fe2abc475856111e6107c3bf8091011e19c47b488e71cd61d0c47086e118f9023602a808d11fd07a602a88ff0ade02365d8890b00af19c43c9405583d22d6c02a891700e201bc039808d00ae39e40f58ba9193a1be20f5c1eb121507be578891680af02344898b5b03de015c46a88fb187a212447785350ad215c42cf88f317d623aa0f4c055122e07a45c24b918a8230fa5c0c09f05612d6e48788fb011a317a5abc1c905952a7e00880ca91bb0c642b680c31a1107be02b88d50ebe316c48741e980aa245c3568c331215015e02b89030bd207ac485808d03d2244c3b28055122e30cc5c086f883d3015448b87a703d20bbc0468913120e1a8c3b288dd03d6242c02b89030bd217d4048808b00e607bc4758be50df218cc54f85f883df023448989070d4617d43b288dd00ae240c2f486390bf20f9c0f74b358b72389254fc3e71f2a11a246ec08d11de1dac0f5890b00ae240c2f48055122e244c6188c330df218cc33e8f930bf11be602a89170bea024404787430df22d6a401c7ed121d07ae634808d80aa2eca02bc8fb011a23ac02b890f175607aa17dc01102fe213a0f5c057121e200c04688eb00aa245c07d85f511f62e6c37e8c4480af015c5c982fb177e2cd44704057811a23ac4018055122e304438381eb013e23bc60288f309be2a7c46e85f50ea62d5c02b862718362e445d140578cd60244045807100ae18b42358411002a30e40ed4b57953e237404688eb0cd62f5217dc08d11d6301447982fb17262efc4708b5717412e4e04688eb1006015448b8c110e0e07ac04f8a9f11ba17d45c98c1b03ae30e61828d489727304404688eb180a23cc33588fb100623bc2a785f50122022c038805711c22d5c06b8b930c4e076c2358c1d802a1042608c80311de02344758c0511e6137c3358a9f11ba23ec2a78629182219ac609c3050f2930464708b5701ae30425ffc0d717292a7e60e8a9e9757199c6224b9b8122022c02b8629162e10a42bb841108e12a7e40188ef015a02344758055122e23ec48381eb121e2a7c46c866f173631120f5c8ef0ed617d4048808b00ae301433588f303d63ed42384a9f900623bc3b5808d11d619445d54803811a23ac177807100de01cc401890f0ebe30744838a9f1836075c0e888d90ca22ffc73c8bab832617ac02a89170122023c5d585fb12161a7437e86670e7d2ffe02a89170bea01bc0298be50102352c05e82c70f561ea409b809c97cb0fe40f74a9f9006243c4708055122e2cd404688eb16ae23ec2ad875f0122023c3fb878f121618cc54f4b9585020af2401c08d1b7e23aa046c8fb1006242c0468c1283df14240f7850e953b1d945ff4a69807a099a046cb95121e200c4858a69153a2ba446c8055122e023c046807100de01cc3d383d9120e0c5c77c8e78953b015448b8803121623ec1cd88e318de015448b8b95121e30e44708b3500e201bc0398a9d15d239e463388d8972b23ec622880380aa245c5d4890f0dfa23ec2ac8091011e1d0c33488d905fa023c0488055122e) (ReplayFast.packedGroup 6 0x1fec4dd4ff982960322256c44d095a114244acfeb1fda225431884370a5231141d687d4912b3fb47f580ef0592076444a85d30fa93fde42780c900be06b27fac62b03b2241a7f5c7751f873f0c4f94fe7846a09f2788c3a10fa90806259843880771dd41818fe704023fac01d80e501d23fc444a8f1100f2075c16583a113661fbc6d54ff383420ab2788c03b01ca08041818fe71fd63fc444a80e908663c4404f80c30eea27743c287510e8e1e7c3d489ff1872292c27c4ff183b20eb41654f119fd63f9c01d80e51fda18c40e88f109fdb1c343878c449e233fac00a803b01d2039410083030c5218c40ec88951e220ab41558d491fb2181c57b4fc38fda36aa788c7751f8626ca01dcfeb04023f9c7888303164a0b3c1668adf03b2075c1d7803711fe10cc38686291fde00ec7f68f0d055a352411d879f0c0e0de40a6850e9fdb1e147f64fc38eea3f0a01dc77501863f9c7f58303059e076410081d7006e0b341d788ff08663fbc59289b30e1a00ec7f88d890ff227ea7f8c7850ae500ee7f38feb06062b7c16781b503b20b341d7820103ae00dc47f84331fde1dd459289b3007602fc0bc81209c8f06a4723861080771dd44a382f90e1a10cc3148633007601246c4826713f53fbe6cf85329fd71dcc3ba89f71fce0c0c6f983a11fd326ec3fd8a1484033f9c181801101c202d459282cf059a0ebc7f58f1b013a3fa410082ac9fd73fac7f34fed9a920d9c0248573023d3fae18180e1059e0b341d788ff03a22c9405a809d1fd23fac21680489fd702d4070809d164a0c0c16782cd075e23fc38681d100223fa402486290cc235227f4c11d027605e27f3cf1106061dcc3b88775140228d46f9808d01d207640e881d71fca00dc05a8e49013a01240ae811d10de0edc0ba81369fcb1dc43b98a3503b21dd450080e90ea21d1c21a8b370a5e14cc4f7853502ca287c47f886f190e3f945084f1186061dcc3b887750ea21d1c3d58a01146a37cc04680e903b2075c1d488ff10de21fc5088b3713de3c44446852f0a6614d46438a1f1fcb0f9c5cb4f11811a0c0c6f983a903b221fc1cb81d101d202d47248533013a01240978f109fc7137c3bd875a9fc3093413e4aa58cb62a9278cc6f11e313f7e3348caa9fbb02fc1554fdb8b2e16127ecc36b06d201927ebcab9109215c43444fd58ac214aa7e9c6830ad60c3c3cc4fd18ad62c127e7c7f513e53f3633587949f97066c3074dd58c5637543164fc993fe3f1e3ed89f286b70d6c4ff4fc593663f0e3fd89f29f830bfc6cd4fbf83ae0724346435b8fda27ca1acc35b06b201921b3c661120d0d961b3836500c93ef623a881a9f770e5c1654fb98eca1da44b54fb79f6e25343228a209f6f18dc328894e9f6b28a4328895699b3286c2c78a0c80a7014c66c4e0f80a6383a717c0531c5d391e0298e469dd7014c7754ee580a63b92533c05314cd225602988948dab014c36a46c180a61b02443c053110d21fe029887e90df014c437486b80a621aa006c0530019002e029800a801f014c0074d9f80a6367a42bc05310ad1b6602986d88d77014c35d484780a6211a406c05310192a3e0298a8e89cb014c272404580a60112023c053008d2a060298a8080cb014c032404180a601027d6c6670dfe10b43174f9d80a621ec005800f001a00e43174f958dfa111c314842d11fd3e4e2f486370bf116a602985a90b4a01927c5c1451e19001606180049f131e7c3d18a10838b1dcc3bb81c497af17ac5eb4f87847606c2737c053001e39ba7c2c4bf09862f42448c053112217542e9800a9123014c2ea85d3001a367c4484f7b80a6215c36e4f6980a6069c77e860f094e391a7b1c985037e28521afc05306bd00160298f0d055a001411d814d06f13d7e11f823d05613d5629585330ace03ca738c053001e39c2600c053059e18b4600862a9ea33d443f587ed14313d4650d87f1147d3c0e2968ef7812e03ca264c41d0992113a605c63b0bd21db46054eef84b6076a776c01115360c1404b8d489db714fc5f74ebd8ffa2652752c053080e3994305860f1ac612a411e80648bdf0c843cb4485837e3c0a1f1c3210bdd049625c83e309090296336862a812b204c40280a5024a0252553c66f154d39f607782d29cf7066c6c64e6d802603d272ac65d0c55389e215852a9c231ba44b74e0b8d022f926fec2e912b536663eb89749a4b09dc1ed4d1d8b8a1f32665c0ed00e932762588e7a990b137c29b851698fb072c10a4c7b8ca617e263bc1d90c5531d61c787cc98e712fc47f4c718dd22c9a637c8a912c131a63748faa98cf14e45f74c5f94e2256a62dc95d0512256a629c9a1032624fa628c2d705d624f2627c7f512bd3116029800b112930f62f48c72951b25c4546896c987334744f08597140530ce258849709b530c629b8635083e0fcc6294c2f81ce14b2431c0ad05da218a614ca71126d306e0da8fb0982b014c006800f0016220a608c441180b11b4237849f082130060b08a8097d7163c5c24be9808608625f2c043042d2f2e12d887b80a621ea5ddcb7912652eae3568c0c97470bc47bd4b9b85c22eea5bbc65f17552c563488b76953b0b6c5d147138c6a2e6a361c6a70d851c463bc8b14827b014c09e80648b671c4403f87128b5f16bc03085b28047192c54e401f803e008a5e4c2831ddd2efe0178dfc9777))) (q (q (ReplayFast.packedGroup 6 0x1c2609b8959013e25dc38481c51be6358456680c702860f520e2c1d90ea61d1c1cf887b038a2c2a384c2cf059603c41ce9011086e311209bc1d1060e04da0e2c65d17b903fe3b88773146a03fc0e28958877f29243f68a1e838b402418381d1143e1fdc52181378cd230047d04009801204dc44680ef15be0c1c80441378ee227bc3b98a3503a21dd45008aa7026e28ac331813b83362a1209bc7710ee628d43ba8a0103a22a9c4ed8789007625dc3a8874707e604ec074813682771dc43b98a350f1200ec4bb87510e8e2b7c18681379d7e24e2004c7710ee628d40e887751402005421a8aa70c6218b44ed86630cd228ac52187f9138a04dc2998eff001104de0788709160e28f207fc78b0f121e1c01d877112ee1dcc51a87751402078c09b80cf01d203c40778939008a07140da82c9058e07640eb887b10fe223407f8a2b077e27bc056870b027520963f58a428e171d443a388348277078c3b8803b12ee1dcc51a8df90cc204ec4ed43bf880237e432e82618e16290a07fc19303ee07cc01e826113b620944f780ad01fe05a41df83d913892096630855f096a357a0e2c7710eea280409b80e9127203bc3b98a3501e21e2c3c48787119e00ec4bb888510de290c80c86310c56396420a8437086a19744ed8c45111a28ac01e824302f6064c55a80a103ee11340e283eb104921be3b8870b8fee287a09dc0ad0f161e2401e8100826f1dc480487710ee628d43ba8a01026e075c673839f073a003421b8ba70a6504de3b88137027624e401d89770ee628d43ba8a010ea2223421a85330a5e1c2c16981b503b2287c3fb8a4310de2ac433389ef1616003c2e88beb142121be3b88a1f0fda29243ba8a010ee628d421a89390f161e1c3c289db0af600f43d087a30d1e321c1f2850f09361222347c4010d1d1c2e3ba877114021dcc51a843512721e2c3c3803b12ee1e141cf839d1dfe003c3148631190e12ec0da84630af6276c6e6803d0d1f30ac515413b8ee21dcc51a900906120b341678fe5202904de0f187710ee628d43ba8a01013a04dc804830902760b3a09bc0110ee21dcc51a87751402402409b8e7d02ba0e746cf90231dfe18c209bc7710eea28043b98a3503c6402409d82c3026e14cc2969003085e189c312812d0f0a287c2bd87f70fda290c52488470e7a09dc1e788570f8904de0ec815f10de002c43f8a1f19e2130c3fb87ed1486292434787a5026d1a3e0a0813f0f8a1a3c1eb413b83b20b34591815d11fe21bc801887f098604dc02f8141027e04ec50f83db0fda3f8452487c50d1f1cd4314403b8ee61dc43ba8895140228d4385803b086e407c294900c80771dc444a877514021a3c812803b111a03bc806403b912a1dc43b98a350d1e40947e1870b007640a40b18c89188a12ec2618c870c6218a4163902b1a92287c3fd87ed138a292457a814302ed40ae6e686071f2d322651a81d9191140a63b88895201a40963b8803b112a1dd4500870b02ca409447f82c90ee628d40e882c30d1e3bfc29786290ee2287c3b98a350f0a40a43fb8a42a0531974333857b1a9635244468505190d40963b888950e161a3c77f87730c6228d277fc165098609746c6c00b001e2232347c70b0ee21dcc44a8a350eea28040eb868f1e2e3f0c2948ba7a04e18c2347c7710ee6225451a81d70e161dd4500878512b240945d389db0d1e10dc291852905a60b3c0b2800d04aa06140c381a1054a28ac3a787470bfe2a4c1f38efe8d1f075c5d286310986409c6738163188a40646c681a10d1d2e9e3b888950eea28043b98a35204a075c385874f0e8e10bc5d286310cc2199c2618a2b1486409c6738163188a1c246c68a3d030e2e9a813c4c302ca097400650258c66196c5d2842f13b5408e0778532a04309cc113470b8ee222543ba8a010ee628d43858785204214cc0b090112025408644a87710eea28043b98a350e1610dc80fca1f0ff6271480ec39f11fe0bfc1ce901b988a0b3a80bc00d1b3d40560eb888ca0230b2480c863099130b2c31882ff20324052385c771112a1dcc51a87751402404464447098e161c246225011a0221e1480b85332026406637f87011889405e21b862705a60b2c62282ff0e0240564e287f9148532263b8889500761dd45008773146a322416582ff2011322649c90112006076443f81d7058e3f0c4ac82fd0f0a3224809ca43168a287a644c52b0a6a18a406789591272396432e89db19123522808c0f1201b2b64804c9c50ff6287a7f4c7430e7608e413d48958ee622541d78fe901e2175459282d3201226ec80787d4a0134024806500f8baa03c43138532a01b1fe43f7900b8f3e2902804c8951fd217541d787730f3e1fbc3ea86fd1465401e36c873e9fd31dd46d58895075e1dd43b989f70fde26cc56c81631f8a1fac4fd4fc58dfa1f527e1c30119dd367e21a8437001600e2683c1d7001a1c346834895912a1dcc6cf8b251fd1367e44a8b250eea367c7e248a5801e002c00688a49e2f0c0456f4d9f912a2c947e183ad1b3e4014540870d0dfa3fbc779800b113a003478b4d9f912a3f0c59283ad0ba6367c77987fb11394016299843712053f0e44a87730eea0b4c80081d910f61c343ea85d31f85400e0ec887f0a65037604980dc912b1dcc44a9001942a1fb43cf8a329fff11ec262849f07c93ff61b581769ff7) (ReplayFast.packedGroup 6 0x177a84ac76d0bfd1a16127825d0e821a12849c25d2126115c0ea509388fa324412e807b1f0a0054008840d00c2018c24f8c710266162c0ea84390a46142c848866d03660a943cb50899ace422451450918f4640ac847c24f04ba1d02846c0090efa263a7c2c7b11f09422e3ec9042a11328ec34f8a40a10f17ac2ff507f9af629227c2c47d1f0a181c638906f8f5a3242826c75d0ece27aa7c2c47d209a118422b8463002a0f9c2088b751f0a31c403187ad0f52003412e87a320de0ecc83f8683161206ca842c7790efa262283fc00d03aa325c81a81870c6617fc5148a2b0fae289a80ad01513dd41be12e81d50f46093c1ce906f03661a0c646506f83322c343a08686a06b40d4514876b13d9413600a840f0816181c24c8c7198e23e160b2815d0b1531c600688ff04aa061223ec7b10f5211f4231807d00fe41ba243d07d018a0674032447d80fa1ec403f87a907720edc23e8c710c0e102483e87a31f0a121c2e787ad2099121e3d6807d00fe0ee47c28487209b415c8265021897a1d02346ca4f13ae27f429f8a1a890f01f403f83b91f0a0edc700804720ae1a342438fd48d1b1a347df8307030a408410750578ce241627c2c07f00fa00443d681d7030a3e14113805f0266162c25c84bd17a131c603e87b100fe1ea41dc83b708fa00540088633081a018424c849f0266162c3d687a30b9e130c7c2905918e20f9c31990610cfe1d043cb83c50a0a0aac8329056909b33a45008a35109a276a832cfb91af6419483ac7db142541c64b487db12ed3a9e3518bf488fb0054838860720ea11f4753840b0ce641fa841c11f0242050c0655073801241cc4fe507793d2137c4fd4f639ec6252a83ad0710f6201fc03e87a9077241d4836867120ee173c3d687a30cee19c4826d04920994206712891ea0ff1e8c815507d9fb241ee17f82a8a0f3266c26f8998a0ef01f400a80110f5a162c2d9813300c2102c22b8461098941d6303807f002a1eb433081d7081606140318226a0e700243bf8a30a0e31ec403f807d002a103c23187a920df0ee41db8ab320db1ea43d19058a0d7325c83387650bfd41a651e8a49162a28aa832cc971f724192833ca2313ea28844e7841f0e2141962ff8b1512de064c4a8504194923ee46bd4ce9a08233a450050638eba1d7c514506187921d0282fc3151e192f5e3b28bd681fb03f451c505b94461ba45105059a0b24146828905a991b323482eca45143a1fec4e1505b948a1f8450e5059943e291c3f68a48a0a31f5c3ed8a1a98e331c4826c9d920a22902638d047148628bc51b8a2513f641346748c70a0af28a45198957181625d282aca4913fe16fc50e503da07a27d2829ca4313f616fc50c505193fe28ec0c68a32a09f27ec5178c7f209b28bc20f89d499d31de46744c97992e288c2f88a20a09741245208a3b145227b434f8feca093411c52187db1431411e3ec90458fe2287a821ca430fba26fa41eca01143e20f44f750418efe33a281fc9fd0b7e286a73bca1f1cee291a81ec5bf142540ee15482af0632032281cc7f3206f1fc44db50358eca1d9c4f15033a06640d4492854313c140d629b853d125540ce4f989dd0a9e249a818d0310f061e044fb503193021dfc4c4502f931a40b63f88984a0573d445208a450fee2872814c009131e1e0c4fe5025893e102a59cc6651671408e030806306f5407e61f8a10a02f19cc59750158a9a287a808c38b071a296a158c1a706260ac27b7c00905ea3dba807c1bd0dda186a6c6c00d1b1940361ce83d8a00309e433482169fdf0f4c1eb830902ed3fb63b585f8973b1d7c5ce4c8d991a27043ee8a4697872f0c27a84e113e1125e1fb846b092e0f927eec0651fb23f7263ec19918f93fae2528fd89fcb03cc7f680111efb18a4318866303b53cfe07685329dff068c1584ebf81863e0a3bbc6630c551dc64c887ed130900263bb8009130a00243bb877113261e7c3f689909c4f09640ed4deb8baa174c43d4d078e9e1d1c41947738cc23a92004c7731fd600223b9c77300121c263ba8787075a0ebc3e890051a0e0b2438447878faa1e1c169900f20051dd62ea85d30fa61f3c48181d905a61dd429481d49913002c0ec8e7c97bb157c7524bcd8abe389a3b9c773200200225d3c89514652ad62868d63018d1c263848775075a1f446cf8630954f09b410748958fda2852446c00f08623fba43fc1d1154d21be07282d08ff31bf47be478b815a26545e489c28f1310d401c478781e23fb23bac70905a639f47f680ff00691c2e2aa855112451c261d78f5a8d1f2f2c31643bf8c621bfc380800c84c303c41cf82d2838b10dc1cf839d202d03fe21a863080131dc4130877100120efa01dc30715bd00263b881c513de03fc04f87890ea21d1c5e6877101fe027c3c5803b12ee1d4c3a3800912b21c2c6f540098ee207144f78773146a1dd40048a00838b1dc480480ff013e1e2c3c3803b0ee225dc3b98a350eea280450f87f70fda290c524813712b21c2418481c50d1e1c2c3e28acd078639f2385c7530e8e1b245ee468f8296140c063801101de39f4297839f073a367a0e2c709061204dc4ac87a30f42027c4bb81b503ae0714163868f0176211c38587c50a06215c29682771b220f5a385c7530e8e3cfa347c9391562276c01e8977018e223403084350d1e14cc1f28c870911)) (q (ReplayFast.packedGroup 6 0x27328a8c9f714e224ba8a7ca7112612bb64f089f312d22bb4495481986aa265209fc13f1031453620f8484a297266c4c089b3070229b28a4c97d17de26228a3c5f114b145164f289dd13c23b6c4e3513d942e29ac50a48438292210a826d04d219e2912481d13d12fd216e144898e83ab240c0ea885aa2871db414d5141812e00d289fc75f13c544f61c089b0a2770b7417a891ca27327fc4f6897515da24da89bc197030944d60d182a8a267089c0c2513194561d7c523512f944e1db44b9512d932a0e244bc512b8a5e025c42f51299f562262893c9ff14662fbc4ec4c5b994e316a0e9c2cd059600d40e98c44a24b0e3c4bf5123943624d42a789eaa24326ac1c789909f03048c6a58f81023d447e4ec8a330e4a27fa88ec19312e9446e38282710e81446600881aca22f0e044dc4c4f989e25a2099c7b10265445688a86e70dca28b288aca2f0dd228da889c317055544367ea910d0a5d4446338867d0819443e38184c4a21b173c6224e359c6a27d282ed05d221744244e087f5143544263f687ef136d441e4528a9d10cd44163f68c14a20743fc8808a190fce26da880c7e50fd226fa87fca1f148643f63fe89c4a1f725644bb8b5b127143e64bb90f7970a24e287ac9f321e71fc44fd50f193da137c4ff41338f521e8c099909aa1df0abc1548303019104ce3d187a9026543b605684f6a1d7052c0a682aea1c301f4870505786020ab2099d0570265438e4cd80d7123d0ac67ec82b0a09727a44f087fd136116ce1448cd08b130c0c15641338f5a04ca1dbc34b068a257a1d9cfd9055504ce3d481332096169c871858921c616cc09984a5209614043d485a70b52103400a909b045219fc3328f9b076609dc3cb8b09078641021d9c3b70766058454d88d191a243a68728a1d21cf1fa44e150e58fba1f6c4db48d19456234452450e38266412c3d490bf8b4e41622d9c133094a3b1c82585010f52169c2d4807f04ba096412784610b660fe43189059217e3b4484d50bf87661d0485f86888b6704cc82584a50f52169c2d9840ca1c301fc1dc50df935643764c889c3146623144ab50db8c62325a857ca1d0a8227fa831d063144e1d94522504b8f460f9c09984a508261ea431990af0cfa19ac64b904a82671eb409950d986be0aba86bc671209143563b1875f12d529463c08a5082671e8c09950459492411452150d3a1a627b43b78974a1a71da43b389629e3f268c78f893ea11b00248468a4682671ea409990cb215d1f5e3eb8a49148a1f7c5204e5d9cba25da868c49907c2102a536c98114da251a845ca19142a285c4c28a511295410e7ec82ae9f4f14dc2cf8fa6904b2094821908b0fe62712867c7610eba27b2866c0b9013921067cb82ce8037006c4205037a06e26fa865c6712135431652487791465430e03f83b082671ec409950c192ae42ee0df8f0482671e8c3d48133213542de7dc90c498a7314c4ae5061812e3c6a708ce1112d933564c8897513fe2a7449b446393260b744bb420d85fe3522099c7a9041a04cc85b83b8826733543d48463041a04cc1bf83e70c6642ec2db90c10a0a430c2ef84c3096a418482c867f0cca33a43a083c50556419451d8a491466432637487cca18f0bc46a850c594521db44ba50c38ac24162860cab320b142ee10690590cfa19fc3328eb71f362acc2c58505217542fe187879699ab08343d490b7076d23467dc8cd5138a25dc4688958841b01f410650b78f5242dc84d50bd87be10e285dcca10ade1e44167809b01e942de127825d00fe42da85cca3b0dd228ca85bc4610e8142d681c9091937e1fd450c446188c2127c26c5041835e09027b6c66d1ed93e1600580169aaf152c4f94c918fb642d44f04a51837e29aa231c7b108c50b8e171898f05ae2702171c2e314a12dd63f08a188b6741642c4c67d2135118e3d190911f0a32445ba87a908c605742c4906f1aae1314836867d0cd616ca6abc00f0016355c20844638f5242445ba858b02ca0ee41db90af2082118c5595041a1221ea45ba858b02ca0edc1dc8133215e16dc7c283e7081e104c00780630b9e130c820909a804728ac4f78a3d13b6292452185eb0045410618590350c6619fc3328741035a325c1e282a92082346e85b8d1b13d942de85a89ab13fe25d41418fe2a16b1f6c4e690b3942a42c645489f2a15f1ea482c50ad8ed61d8451350a58012429452350ab801228c43bc8a46a1532904853c9571ec225d2852c77b13f9428e52090a1938642663fe8a1ca123096412e8c910f521e8c3188c972122426284fc9ef213b276c51a88a91401426e8248a4914821f9450e509987ce18cc82550978f461ea483f50938ea61de44f2894f144225b45d1892e8faf1f5c52387d9147d424612e824f1f0a1d02837c40f0826004c6ab4f8588c2127c209437980c2018c1bc4c9188ae0f7c20741338f6204ca412ca4914821f9c4e1447da10a264c3c08a34826711f4106800d04aa23fc099860703091f5e3eb8824854b0a94638c75d0ed225ca342c52308710a96522876312e908360b2815d20de162a099c7ad0f52095412c8f85002204cc2318185041a1a0c2858797054a06cc02f8f67018e0c441d942c5858a1e5a106c13308c24242099d09308fa32443d4824f04ba01ec7c2801500221034030849f0266162c63886850e821a2410687970ac2) (ReplayFast.packedGroup 6 0x266c4cb907917dd0ec603e807f0e060ec43ea51e7863e0f62247c05f091d097e1d1825ea3cb038c01a51e394e2263a8f0c55b0aaa27828efc25907a53d7e7af85a8a3bb28742ad89369fd71f6450c4aa79d7e474c7f5905e838f071c55351db828605141554d199a3227a28ecc9fb0fb227fa8ebcc0d12ed47563e283db02ea211a8e9c56d1e01474660689589c47059471151cf975a27f2392c72513e54736368836f0f89472e0c38a929de7003c77951c9802203228e3c3130346083a8e1c37f070e0e3c4e091c3131d47164cf828312d1470e4068307166147062ab8a149ce3022404188f1083e113a58ac3f316292e060c38b808deb002c738418b831607ea0e9c2ff0856109c80e8d6103a506f60de86f51f6146fe018802f0c3929f64a68a7d130d46f606782cea377109c01c470b8e1624942ae89c6a37340741664e4780c6391a8d6c0bd0a1d20be0708034891f03148d643bd877a20bc2474a7794ee2a52890c0a1177d133e4c8912114e5123e226844f091e133a302c93f05ce25e209fc605027d468e8d18a4684bf1c14138825ea36f276420f89fea36b1c0c3ea51b389a61d028d6c5a90a1d467e18a8fdc9cdf002c7374aa58aa22a928ccc5090a1e030c2bc516380da209c134515fa35a15348cf50979296285c6f88984826704cc252813f20da199484b85a7230d455618b8d48827f1e8c09f5067992e17fa09fc7a920da04cc252813f20ce426a6bfcd7f1c9944fe6a2915ea0d3251c4fb89f9130206fc6645065801228c43c0898e87c325140df897e827f1ea483783e10266169c280813f094a0f9c31986710cfe3b1c7ea87ad0f6246c45598dc51612419483443e18f520f82886c9d30aae285a85fc039006a14c284bc65f0cd6104a83fca170ffa26f2837c7a32135419e338867d08253a1652087651449305e34f8c0c96eb32f45114ad78efe305a3abc8bd1325180665289630ed625aa2c3c997128627444be88bd135d103e3ef8b7487c342fc0994237a15a44fc4f5413f8b0e04ce099840f20da1eb43d18601230e0f843d480150f62162c1ef86710cfa19fc332813f20de01ec8aa81dd15ae0b4c31986710cfe199481a8ce9228e325c8cc8153935627fc4c889ed05123f8a09fc67107c21ea400a858b0026054c1f3863307fa04fc8749096827f19fc3388dc50eae3a142858791027e0f541ec823700c918063d486012135324664b8c909ecf173c2e8800e9d4f284c3f88a249a3727b44ab8a29174624da648c5f920cd18063d187b120da199433f867d0ce2103c3d683df002a004c09983e70c661ea47539035082641fc03181ad2362325c2db86330c020c5c4278b090ad2324467491628c0301848d88c970c66408c68d8ab30c01346e81a85b70f220f546c885691a3518068d88797064641942e886009d4f1ea48d883df002a004c1fe867f0ce21d5c3d4910d0cfe19c41f386331ece28f45248a2b12b23a9c4bb510d95660c2c6e485611ae20b323abcfd9062e32c43ab4f678cca19fc33883e70c663d9c2b7856120c93d9e332867f0ce20f9c319850b0f2e0c8c7b3827120ca174488651b1a1d2292450f87f513891806300852e9ecf210c7b351af93c63f8c4fa51ad938e155c4f051ab94e224aa8d4c97f1742249288bd11713411f8e3f18a47234f2704804c7e914351f8e80487e30fc226da8d2c963032625128d1c98f071227028d0c19317ad467e2a889cca33b12d42618740881f1ec4207519b943227ec4f4898d1e4224ca8ccc7db142e3d8c5e08a14a32f419c5154f8d9f1a20228cac2d91741464e25f84c30c6146461118184a3130a044c68f61127933461408cd0a23b44744ab518394821b945244819903227a28a4d149130145fe6f88990a2fb0d5c82f506b93721a8c4de411b855e046c1544c6993ca25144f38c6912fd23464bf87671321103e3d1840e8b4316844cf440f8f5241b420786652135103e836840f22fa1ea409983e70c66461c33e867f22223adc03084a520d6408c8bf856f0f2223448c883d4a2ff142c04f87ad11a22acc6e2917f230641968329188a0d719f488880630cfe0f9c3199193062e1e5c282856f0ac20ab40c38faf1de21eb4834906b1356255c4c8912113fe24dc8c0c2892301464e1f387ad0c6643a483451919b2233c42c5518f8a0a1e5a7d5ca33145229044ab89910dce3eaa8c6c1d90595425e3d68a2b14921d9484b518b871e3c4a8c4d12119a9103e836917d081e19f48c3c7a9213545f63d1917ca30b156470d517f9d0a45fc2c55183940225644ed8977132624e401e82d901ae151c080518185ca29d28bfc5d10b9e3bdc21d852e9bdf26b451a8def12b145f683687a9219545ee1a58b5aa2f335444b851779442253c4dd8f7f12d945d64d08c5313461c4c4d35173937e3dfc4b8517192a626fc45e898ca2df25344dc88c5130d45b63388de4a2d7137c29b8cbca2d33dfc4ba51678fe626da6f2d0b52145355e6f289c91aae27722d0c5a112952066520859f14310ede1db881912b945960728c44a2c728cc51d86e9223d45866f8898ea28f26b451e8a351326393c8a3515f90f63114168515d8a5a456e25f843aa2b30ab41e782ae8137026c01a4e4d9c9a26b28abc9ab133e167c4cc515582c6455281fd03f148d45560ad858a9c9f393c4f7515386020aa2392ca150e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x3af44cf48898016003c0068888a5e70c9468252f1801a2282793c6831e4d4bbe3cf89aaa5db1ea4975c7a3236149ce9398a00a5d324ac3f48938a5cf0d0c5be52e586860a0c5be8f7f12314a7e33f929ea5c719f494e44a38946136a970c7f5133d4b7e3da91b0a5bb24ac3fa8920a5b70a0c3b48baca5b31fd44d952d784e606945f452d58be21eb451c52d39a3641b2595c4d7165500663b78018a4c3004493041bd8ef206f2528c64114a12a960048aa49edf1d8c7b74fdb89c23f6a919c71b2465092e1b0824a8923194c248401985da00628a3c7831759138e6769146812b138c04a45f7801217da6c3c0091b0d2bb68198aeca273434c89c5163810e458a7d1c7831f452df63b78b7c837b18ec0de4dad8ed636b2807c5f1201d3dbe2ae8f6ea5a31e0424248638a9e218a7cac6671f29471e13991c6a467185491952cf8da23b4262bc00918ad2e7631b8b9c9ef712a47bd52cd8a7e09127c9c75f1f25375e3be8dd6a597002454b478f80121e3a6bfc32f1afd4a961dd92a485c70a4c17152c985fe2cf2342c4bf0d09383e11f8e0e97d30c7c5f452c78f3e1f8a0e1c6ed038633228a8d15113114af695e8a18a58b127436d52c3821a3c6a960cab722054afe512897112662e8c4a9525fa4be28aa95ec9e913f624cc4c690531e414a762b88792a4ef1d1469c84d8a4e726cc3f489f2a1f725a44af87e912ed346e3d19277253a0c2c3d4832306420c5c267c2d508fa346c62d90fb099e292287dcc5b20e2349c87d834b24e543ee83890fb0fb624ac5ad894aa5771fd450f52b9a572191c31f8952a57327543208942a56f4ad40d38219042a09b40f052b583423b92959c4a50c154ac60df8b94a0d327dc4fd89470c8241a2957c7db14694ab64cf915720f24aae5c2895ca4e749cc4cf52a986461e52953c1a706363b9279ac2db1e694a9694782e112354a8e9098a14a5134a244cf52a183422a1294fc3250f294a763d491b0a5370c7446452999e2a24aa94bc32511914a5694589e0a52725b449789d1129e016e178805aa5233c244c94ce1883e338278ac3811e294a3e16b82db12413c561448f14a51b278c4b18d5112894a2e3fa89b0a5131fd44ca4feb943a3fac50f528792724a162cf8b84a50708ec03252819aa2252a93fc63b17ad49f600a81b0899f133c4ab527b9322255c7a28936a4f33d14490521f932625f490f8980a4eb12a493a5277a4421e5293ac4a10e8949ce3ed89aca4e32784932d26512d149be1a59070a4db0c8c935c5750f2549a6323894c909b284c4e685e91099499e4dc87fd142549964f98bdb1255480690089a6a4c728543fe89baa4431e8c910526181de3c6a92fc97712b22e8c49c525d94561f94509525b8ae2337292cc9591ec228f2698cd3113dd495e5599102a4ab267c3f48994a4a728ac928c9b9249f1fa4509524d93b6393c623524b939a1fa44d7524993de491e4f087e9136149163f28a14a48728bc3f88a14a0d340c4834524185b20bc448e4dc79b8e3c2a91fc7f113e548f654e892aa47728ac35691d0a47325dc91bc9ef14022f6c49c523596123792919d1150dc628f2918c56b161948be03d839f245b0774778522b918a26427c2c00d1f0932066408f1aa45345046a4522787e6276a911cdf1131948863589186a3df27843f889e8a3af002c8f751cb934e1fc44cf51818f8e426a7c6c7db14291ac63d686b08923107c01e82f1181a07dc1a38b9f089e12447c64f8181860c742b78f80a2ff0e3c8c0517b850645ea5c0c3f315262e0427d514da3960aa288fc17f006d2c564cd8999132e487c4cf484d929627cc8a689848eaf17a4549472585ca2c02358c7a91a362c543d4906d0ce2325c33e86330d62292451d90c52172447c5248fd5082a1c42358cb150f5241b43388c970cfe19f43198d7b0e4a25644ed8d7d0eae28048d8884d23ae0c2c6a586b0909b107c6b946b19b9221340da8a9b0d623bc23abc9ad12b215848bf8b0d08fa1d5a8bfcd7d23ae25623abcb09161a1d5c4e24725a44a1ba4319906d0cfa19c458a8c9722fe1de43ed8724a2ff3f5420a871124492c563d48b151a37285451a87db14652c563d491b10f5241b43388c970cfe19f43198b15135628ec4f689d9143a152c68d905520eb2f8c4ff4d1b92ae29248bf8a2913b227b41858e13244625d41418d1a962b41b433887a9162a35ee83a8a2a962b41b43d4867d244218cc3d48d2707e635ec58a92258fb6285a911d1cb00e13d161c78f449af741b433890350f5218cc6bd4c919a4e3244910c9db207b1f6c4e64c919aae324451589f5207a2f8a648d03507e620f464889f9142e487e2df88a8992340d43518c90a43b004c0795125a24a266290dca010dd227e290cc9d30dd2276a82dd05b1455485e4f386e913dd485650a8a3324271fd44dd52118fea26ba907c23504760f5a906c7ed142d482e4d587ed133d482616c8972a40f30d44b9520587460e9473751cfa0e6473a901c9b112be01cc4905201a2e228ba8ffc9f91e2624c282bc1a720ad47f64fb86e313f5430e03e90c2a3f7130425e83e500f11c5603e807b0e290ece18983b2a3f30e8c1d28c14a3ef09cc1e851f593da27fc5ed8974a3e726641f08b0112fd47c652c898e9203240473888e8a3df00340078830a3db273c8f5ca2113c62f8c4fa51e99346) (q (ReplayFast.packedGroup 6 0x1d546a34d778a8619046bb53d7945a3d844b653d587420c2c1664f9d8cca3e729e9c43909794f465428df90356018c20553cf83a20c3c6008cee9fef3fdc6a453cd87e635e29e5c99b133241e44bc8f31123d3e7637e8f9ca75f4ebc4b553c9863a2fda9e3d1db02f14f1625084daa7871c342198628a5ff4bfc4f953c19e6624aa99ed33d0f294efe5b5800ca77b270c1c48990a77712fc2618628a773290c515864b13b54ede128824d0c554ed65158b0713b54ece12982570c554ec6512893312a6016c4ea539ba73627a28d4d1a913b94ebe4f1939526254eb64ea86e513a538e671c8a2aa757189c39f53a993da287429b89fea74f0c8c5fb53a5897a23fc540862aa74700dc01c862ca15342a451453a1939a4e7e3f289d4a72b25ac14089868d1f27bc4ed939512ed075634781d4a73b28649ccc9692732285a9cdc6e513cd16762ce8a1ea733252c7b08a12897b18b45e58628897312f425c8628a72f18ac260862c97cb1a0c1928be4a72b28ac4ac805b1271486690c89d0a70714e465e51d1a3a228aa7b3cf67126d49a69c18a4896972d2c4e7926914414c5698a8962a49b27bc9268a2aa72708f40d852f1802a37e25f1d2f1114a22245f1883ea7230aac032934b82860f6a949c6890f2549ee9498a20a037346c305849d00c93cd61408f349ecf1f644994d1b8c1e08f4305487383520aba3abc3251a0517463d481528b9f0c2c9a68c9f099f21ec80d415382a6133c656906e899f1eb40a987b125d641bc3d193451c26133c2e7927b1a4e174451a8a2b1afa4d3a2e8c7db133e28544c2892b1e8a252a2e7d2eb20de133c0a98e13268a1ec468d85d10b9e0c2c5598ab724c2327c29286331ece222400692f10dea20fc8eb93610eae21ca267c15325d641bc70993450f461ec4735867118f2133c3ca527b9466292493d89aa993f09c41ce934a920b39ac84d48758952327a40dc875117e241440d486d90da22dc47e881aa71f00e401a8532a71b25d44c8828112ea264449b938b85b601ca9a6c0e906224d346f9426f84de4e260e68216a45748ac4d55373946628a42f49372a70f19fc9b35385913a3bcc3f48d8c98d331a44f15383946625d44e1895700aa26429c0c7450e76094413d537f93ca279c4a2897f138e1ba42f8937d8c8e3cf29bdc28117454de64f6893712ea28a44ab805b13b11d5e0c98756a6ef1a8c4b7537581e231129b9c63915254dc69b889c70a9e248a9b8c54b0ab224929b7c6d90c154db6237846d093e136a42ac31d10a94dae4cf89e1136e24ac9738968a6d31a0c9b3c32510a94d9633c831b1f914d8e5098a19139a2c1c50b5361953623fc575525f935a27bc4bb828324bd4ae695c8a2f129e19644e8535f9be225fa066c14b01994d761878d04a4b34964515535b9ec225da9acc30f180500662a78018a4b325dc92c8a42a6af261c4c5869f13194d564dd89411be226f29a9c56526a31a0c3c9534f9162276a209c4a708254d3647f82cea6970f641e99349828a05da9a3c67d15514d1633f8ae6a68718ec79e53418fca263299fcb23019e23ea99ec3230ae94cee3ed8992a66327944f4933113cd4ce619188c8a66f4a544f6532da65a28d299ac4d70e894cce3658a98a66329444a246dd80c2017c36e532f80be06a4272532d948628f44c98a5112b13bae33c92a686bf0d7c77582ab035202fc032532b863a342a56bc9cd15ae285a992c6711d254c564a282eb12fe0f8414088508df31a0c37c41538f0a1ec40a95303913a1fa477952af9362487e3f489eea3d322743fa8ef2a0eb0b7c428415382a641b27e4c1a7256a35ee10c8215049a0782648d1f11351054e3d1931525da47a40a987a30be232443d68a3a9923324468cc7a3230d32468f492ed02a632443d485e918f235ea648c15312da17c43d6896e82a7054c50a87a3255d054e99287a30f52054c84d4b158cee2aa2426cd1913dd054e3d48d1b02a626b458a884d0cfa2adc4bc484d935a266c4cc899f0a6e41e42db8b15260a29c448f41538f521e8c68d85b72606054c7358ab7156618cc33e85350f5a324483a89d882a71ea43d18fc90f461ea463c903502a631e4981876709be1ea46748aa90cfe19f44268a59243d054e0a98a48a65346ac4c253278fca25da992c7a312ea1ea4838514fa29e262a991c7fd134d4c863fa89aaa63f29c44904d178636345a98ec92d14e2261a96ac8fb143948ae4e1922b12ad47a68f48a3125aa47a44d489eb05061dbc8e7531b864233fa98cc67f0df14c5e4e28b7d12714c4e4dc8b7d125947a68f487a326264c5650a92af94661ea495753138be21ea43d187ad147648969128a3ca62328ec51b93078fe2285a944d28913554b4e3a18ccd999a1cf2931d263145d47a696992ed23d21ea49838a01261f27cc986c7e513f54c1e3d491e9260e4c2e4d3899f26131f944d65307a60e137c3b787a919d2324a983c7a923d234d2980c7e513dd4be64cf87f1135543ce4f990f313fd4b6e4f089e90fe227b28f4d2f90f4616dc96d899b20f226644cf91570a6e2e1448f930523d14b6e14987a321a64c0c3d48fc905064b6c980530586463dc62b88f70a6071e8c4f687a91a4d4c067f18a489f933f2450052ff92564bf67998984a5f724e45388992a5e3002c00792f0a5f31ea467452f78ffa27ea97ac9a71d7b) (ReplayFast.packedGroup 6 0x37c69b817300860c7c08f80b501ca071c8dd80df1a6e05cc2ec41c78332071c00645d98a5e03962ec87a90bbd0386021831f01be047c05a80c311ba1104014836d1a6e05cc0708425001e09b40728e0b04b22cc2072c0df00860c7c08f80b50186237422080291a6e05cc212800f04da03941d188ff17ca2d162078a3f096b2d1450d40e581be34dc021831f023e02d406188dd088200a40b98425001e09b41b6811281c3010c18f80df023e02d406188dd088200a41b680e100ca068c8e3827320fa2fa433781e104b2044a070c3f708da11a43408c3307c9037ea3f80e1154e038c07480e711ba40ec2208035084e3d54a3f80df01ca1a0c83680e1154e237481d80e3088200d4213879f01ce03a402185dd00fe12d40f08469238e0fdc0324b2d8ba614aa46ec31f017e05d468440e181ca51fc18f804311ba03845968c11017e041c81d836d088243bc8a081a3041601941e883f7203a1094696503b81ca3d6634194829823237407286830d024b248154b2da8fe030c28683b3094a474a46ec0e50d061a04a3f831f008623747ac8107167a40aa46ec0e50d061a0418f817302c240ac260c36d07a912de27084df13e111060cc836d2075039606f947f063e010c220807d01ce03940b992b711ba12dc00a8c10896f1104a3f831f02e6342402180df01ca35ec0b082a707a9110606f947f063e010c25b8d0928ee2bfc2208c450856367421284c128ea00440708b3d03c2085c1e687d520b11106a3f947701be0c7c021826d17d2085c0cc81cd0882038c2138529271d12de06f947f063e010c06180b5017e041c5969141096e11b42128427188a03e41369388965b00540cc92b5165a0034a3a842b180912de8a083f71fb20194139947a81bf51fc18f80430cde073c06f8c45085a51dc23780b5096e2c8458b80f881bf19bc18f804318fa51fc06f816102e601d46848429017e11bc236849f1fb247dc03241cf839e09b410b548b885a5226268846aa90f09e481554859416286461f89faa8ff0c7c08682ab28fe0c7c087857106da520c8158279167e382c40583a511fd520e340902aa9030c7c59e547f821a15c418f947d967a4162a3dd479042e0f4416481e0a8f301fc03d826d042e23fc1e85477863e010c684846f08da05d424f8eff9fb23bfc032444183c201fc03d8440a3b347645005475806a03e40cc81c904291106220801301f151ce20a8838892f10a424b4cef99de07446005471a76e1cfaa37d46d018a017c03091b114ce215c6aa546d862e366a7c5c0c5063a15bc7c58122a8d31d5485d4251a8d6182c03f825128d21ceaa35c60b1a721d14a34c45f1bed519e9668a00a8cb13845085463a5ce3c742e852e7861e0c84a3187b1138a0c6c4bb8993050227bc192893925ce26b2a31c31b064a2844a30ca1f12ee24e470a89eea62f4c5c4f7545f9b4629c2809c59717b5103e2079012a8bb198c25e522793de489c5155437a86e27aaa2dc97b12420a24a244f85801e3e12a2cc6631df921de007800b001a21daa2bc64325954e369c689eca8ab19143c751e782e6479aa29c35b13f950aea1589faa8a32e14490544f8a6a36f46ab544d89be36ea946d28d1331512e3368bd4a8933c4c4d9529993e6261494c89b6a88f10ac4eb54458d9a1cfaa21c65d0c5147868f089250a9a24aaa20c1cb0ff13d4e0738f528b43168450a543f97d250f60bf81e0a877263416e8970a87302d482b42338466089288bc1a706320aa23bbc1d10eed214e018802d10a622aa766d117130d35ae6b58ecd12a9500e3248a3f144a193c4ea46498c92500c4eb543793ae0fcc5134a6193c229845095433802650caa1ac9990a9a267a32ac99f130a0e044db46498c921952a19c4271ea93d9627281a500c917062e08f64a863197c25e423f87a60f641ac8fd9047e05141bd542f915228baa16ca150c862732a03d40713a2193c510542b8f062632a14c5eb19293a2e3c182b91d16379aa13c3051fe147c681491f0a84b10546f35401a802267a9fdc66f27f5508e85e8df89e1f27744f489c71e1e2792858ca1513c242c44e65363a6c62782a10d3ff0f79507e50987ed1451044e1eb811307a550762ed83d6a83708d439f4ee98ada3ba2a0cc1d9088d4f9636c901684df0c34021826ea27728a47398956949b4f944dd42e385c629344b94fcb8cf63f2a6fed13b1bfa246a68dc6611a3534de18f8d369a831d2c3ae89ff126e35044c85417948225c41a589a696232c441f25415947617ac514541388520f92a08c9d913fe2a8c514540f93e63ca4509540d8e962fba8e0d1c113a1502e13a81a3043150260cf860ca80f18dc32189cea80b09c496953dda7ba28b232ac655139d500e3258a26a803261466389b6a20b44147794bc582e62f129ffca39144e1a8c52253fd8c9e19444a153fb839e18ba9fcd09114814fde3368794a08308a482053f585d624629f9c5f125a105e60bc8143028e142a9f8c5e925a14f764fc93dd13a53d7e2f490ba94a702dc28641338ade3c04061831d1ebe15bc18e8a5302661e629f7c9852532267a9f6c76513e94fae2b58afea7d315bc79b53e78fea284c4a5899f1efe25a29f2c92f13ee268c78a8988a7c726ec4d989af128242ec4bd53e18fea25ea9a8c56b26a14f7e33b8aaaa7bb42ec4a853db8fe23bca9ecd0bb083e))) (q (ReplayFast.packedGroup 6 0x28744c88a0f291b34b44ff52b78b1a49aca4492b6a55f260c49489b505c24abaa45c3df10755226076866515522ebc589856b00b20dcc15187c114ce4e0424f850e80b31f1436888470d9e031428780592903005420652af8a6a381664789f1125226d44a48d651c0949ae3328aa924d6520495b87a3255e163c50894878fd226d2935d26b29031ea43cf8b20a4d703b450989e1130a4adc50f87a30f4a1e843be8a03133e285c90fc289116917b693592b71626159429a80ed0f46199442a8aa9243e17b44f08a1314061dac2709476a43f26e44d889b5196e26ba2f6d21f0fd228ac50892270bd951fe4e187e9149151de4f08a6115ee13d2935c665155249ac3d291b0a87f0fcc7d3526b8cca2aa4a1f926b279240cc95b87a3175e368c16a945d28ea27cc5388984a8eb51746d190331afe51d4a3b547b93ea1dac4ee5477933629c44bc5475a066516c6d1927314e21fa44c9545d927224aca24c7e912414ade33292b6a5334a644cf543fa5d612da26fc9f309be2782935c665157249aa41ec83d149149ae332926a907b40d4913883ca25b17146f34e4f9c9e1ea425b50cd87e62f0a726d449124133ee21c820100fe433225bccfb096e27726bfce4d1afe44b2a18cd9713210afe58090e3057d35f66be8a48a817281450786a314114eae4ec83f314514e3e064814b0f894e264ee892519f629c28fbc3f30ca63fb2076d1f728861bf433280ed0342386436492b7955246c28fbc66501da06843078eeb16d60054554879308aa2a1470682010872433637f8fe899f712dc67d500787f610a462486ae81db03b43328aa918262f5435783df085210cc30586c91bee2d747f486fd2361373e6bf8b0081db199477580ed18261e4c35790cd0ad611546e79006a19b080421c8b5d03b64e5a803c6651dd6304c3578793157203b4554857508b22d740ed844723612d769db8b5c8d5f1abca214f3f80fe09ea744d4430dfe50c2076c66527462c2c74480ed097a002c5e5842f276e4b4a313c77d07120afa1b0c361067d03b63328b0b1dd64cbc554807b01da09ec3138f3f1d0237dc8034e898cca4e8c315862d0e02367c0768f3f0db23a2279fc12d21993a26332842f16163bac9978aa91bee4e02313c0ed0c4e076c79f816515d530860768e890a5907360e68c20a3bf26142de8982a00314bc29581632001471e81d8ef6a37726148adc7e912f543be2b090eea26b44d40324ee18ac23b8288fc56126a238343cb93e90cf219b418d830f21df3d548778ee19dc22a22877c561200240ee03e8163163e3f52800cef701e6142c0098f598b5610327aac50d156a025c0098eff9512456c2974d2d81ae1e0c2a18c3e94a715bc5294d118ade1e5a66cc2d5175d32ce05684fb8aa613ea63ed2cd142130ce0d480649823094493b87c50f2a08d410483cf04f530160bf8dd497cb1b2480b4bc5819e0af25c0c9e3140a163c5094b219872283c50e858f13d92bde9b889cd0aa624aa54cc96b140a385450948dd85ba193c6c345df9b1e20722ecc76b170111062be85350ae215bc4ea89e907e61dac2c78bc287ef266c4bc895d1a1e247a0e7c16301c9068e5908a55073e2a02070c42907f611aa06fc0650daa2a6201bc043063e073c13c900117d221ec0b9803704760f6a01bc043005209e418f900117d2072c01b817300ca479c1ed81610292047201bc06100c6135c0d884050db24eac2354029863e010c06f88dd034619bc0e78c7d08820194014827920022fa4070887b02e6047405a80370852447a070c4d729161bfc253873e805303842b8902b11ba110403281a3063e010c3378c7d01c217642ef9481016a00a421483f708d511060d1866f17c9068e070811303460c7c59e811506da0c7c154842584160f6a0f0caf7001d068e08985d906da2374070856d0ae20c7c02181a304e609b40329481016a04542208029084a2d141d283d48347044c1b6831f0086085c0d192c923be071a0d1c8dd17d2068c0328199063e010c10b811306da038405a8115223e51e40f084248bbf0db422f845918660aac1f280b5005117661b688dd01c215b418f82790d021e8c42391d5195612842d8442587ee003c212948888b727ac4fe8cd917a5044e070857101be044c22d8459205609e482c8b251966071a0f0c1fd0bb20782089c0e1178a045446e85df022601fc2b89483290e071c5f482a717792f1646e85df022601fc070857101be0c7c6889483290e071c56c83c70555237606f831f017e05d468845df81be010c18f8173023a01ec07085712906521c5f481c7054e17661cf8bc4838f0c7c021943f042d044e0708571063e010c08980b500163bfc1369483042e2f2c81584d70e7e129c235411381c215c4a418043063e071c0708571205600de18f80432816019418f804304f2135c705846b07ee00da070c0df063e010c08f88dd1a6e02d40b980e10bb2177c0e38c11022634b408985df01be34dc0b98043063e047c061866f28ba073c0078c049a5b3d64572846d26da127ca058064822703847ac80df1a6e010c18f811f016a177c0b981c7007210a4007891304da35ec10b82a711fe044a608c531084e42fa5f2c1a304e62fa22efcd1301c2037c021831f023e02d4a41902b063e010c13c84d5042e2fa4237817f084a00da2ecc0e1008617647ac8d9c8bb3) (q (ReplayFast.packedGroup 6 0x133e0198b0511110a5e01994be80733dcc6c687a9154623da019c0391b1a00cc98140398f5223dc005800d001e00e414b88a509ce075444c8aa1099e475c33887930ade3bcc43386f58b7229c2267c7a911ee3e7441f800b001a003c01c8297114a107c27381d5113217a4267882b27d2351c43344cf9f3a20fc005800d001e00e414b88a5083e0754968889880730034007800b114200e433285d111ee133c418883f03aa22643c0867f0dea00cc44e885f11061e9445e882290bf138442f4039807221dc47b4039801a003c005803910f618b42e84877801e003400584cf106222843b583f3154213846ae485f8ed60fcc550859709e9133e006800f0016110c01981d5113200e47448671107e133c73c92a710be4c9443b85f10dea191c22194990dc23cf242fc00d001e002c45080391d12174447b8033099e39e433892a710be30542cb876709c22a845f3485f8ce21b24305840b093e018c9c044cf801a003c00580391d12174447b8671114200cc14984cf0b1a165c44186c90f4a1f141bb840b0c15133e006800f0016228401c8e890ba223dc27086711542133c44186c90ede3192267d1e900670034007800b099e1ea447b885f155239e401988a51c1a1e7c4508c1509c2165c7098f8510cd00ce26787a911ee075444c800d001e002c01988891fa24c1477988a110ce2a8e2dc8f208067133c42f81d511323e7441f887b001e0034005803310761bd49ec92a910cd217e43d800f001a002c019883b0dea075444c84cf1f3a20fc0df87810c6619f433888891062217c55188a490bf133c007800d001619c4418867d11121ea447b8aa10f3e0a5c60a88a1206a13842cb8b82899f21ec007800d001600cc41d86f503aa22642678e79062e2ebc42f867d0ce222244188acf114a302414b8ff6959f20fc31981bf1b1a1df4551485f90f6003c006800b006620ec2678aa91cf120ee33f8ace899f3634550800d001e002c01c84cf10761ec447b885f166a22942e28e9b23ae3a245f14e9b91120034007800b114213843b78aa107e635765cb8ef2988b199470b4b3590be2224006800f001620ec45086f5052600cc6228b351062016c43383230ad2420a59ac00d001e3a6a42fc4cf10761ec447b800d001e002c45093051de61774433858f17b622942b290be90773714433800b001a003c14b88a50dea075444c80391eee20fc332883a899f075444c8d8d001a003c0058823071e133c14b8dc5220d133e006800f0016228441181d511321bd416c82810072133c744866510621e540c9832300e6219a267c1d5113236341c786f505b20a043be912883ab075418584ce83ab002c006800f03aa0a5c4528d5d10ce3bcc9c287a91f3a3f4447b883f1112139c59a42978ac2217a0eac00d001e002c45084cf061e311443d8a9b1cf2357443380ad113a0bb40ea88a5195a0034007800b11421bd4622887b153639e4444829723ae3a6e33893d083ab0034007800b1aba219c622887b153639e401c8e9b0cca075274dc00d001e002c4508e9b015a1dbc5508bd29f0b2e147794e9b8ba223dc006800f001622842c78ef29abb0c442674bab8b7222a2550ce9b1756219c5508f850016003400785351aba217c4529305296e222274dc00b001a003c29a8d5d297a217c4528bab10ce2a847c2803900663a6c18e83251cf21bd4779853f111219f423683e7080e20c45508f851aba14d46058b13107d44a6539883e9d372eac74d88669757002c006800f0a6a217ca614aa19542222429a800f001a002c42f94b895433574a5e8535001e003400593df26a236f441886f5107e2a8460a91291aba14d45848baaa2532a8460a87f311392eae5d58e7895431e7c29a94bd1aba36f441f93510dea003c006800b27be20c46228039154222946c686e71de6150c433925b2251530e779854311493a6e29a800f001a002c0198c451d3552f6006800f00162284a5e88a50a6e3bcaa60c4f3053952fe6568888a97b003c29a800b001a217a6aece6f1aba22242ab8ef29abb39bc006800f001600e46228ef31aba153455088a0a97718cc3c954b9914a52de29f8ef2a96b0c6c5d7547fa8fe2872a59c50d094a3282a58c991268a24dc4ff8a1d23621ea46968a0ea87b50f410c54af93de167c5244eafa7563abc5075499a5a652647f44ccd96ba4edc3808ccca95b14a40b184bca95706442fd4ad9862e3bc456c81d7256d52a62c78cb68bdb2ebc70283050bd94f1e18e8c1f1be6055c9e353a38cda4f3a9bacdd11ddf3bbc31650199c8a396407390189cf7295421a81d10cc64e5c3bb8e7d2746339c73d93749e63264c50089ef1e6224e2a33ca1128ce287a9f8c30f1a053ece2b783231c264c147d9879d07c628044ed8a350ce2256420f93f11455529e47a87a9122952962df85b913261ea44c154a39942143420485b4a9431f944c9549f89ce3892a4ec56f1f1604cc75f8f01293712942da4b779ba210d4740865f16ee05fc0ff93d0a9331364031827aa92f017c2da54958fd226e2a49c77b0a3d4fbe9f789b6a92327cc4ff859313e138167029489860a2eba95bcd49012e3fda702ccc51c0949ae82a8a709c0b16343328aa924d6522495b87a9175e1e4c7e882d5063a3834a478e05130a24ac50189cd13e6139c6a384151671381629a87a90f0a164c702548f926e) (ReplayFast.packedGroup 6 0x2c62972c4bf02c6002a437c30d10dd4b1617a82db148e3d344c940b1836a2e52049c103020a024c05852a7a72e18b46ea90bd25e148e63b585fe9ca718ec4048e5307d948b650f87a31422144c278922d13b648bc91bd2cd146948be32f933d155948b63d18a110b1e144c278867726722aa491c42d382ae0554169521f8fb6252a901c7dd135947a62de87cca3c3139c27089ff1c1a27b28ebc05b13c1475657b8cad206546b6060814d0a15454e2b7831d0186047a8a3c43727763f5289bc56f1bb544a67279128a26b1c6c88151299e621e8c6d151238b1e2842883d10726a227ba883c4f125ce1e8c2788c03220e25dc50f8a110b1e344c91b51078d060c6c6018a0127ee344c793879d1272264c29a856b1c9e1744a2f51059806011a85fcb85126539ee73d8a109f9727546578a2495cb4f145724f9d9c2a249a7c7c9b312f63c844904f859c2a284254cca9912593dce3fe89ae9e931ff44f44f17936a280c74dc7fd141539ee70a89389c53521c5014c9b8fca25c259ec14100c902ee05d80748faf0a049c5470b860a3c6c03d8161245902ae32c81e30cbe02ac3c885690ac224ac01e870b136e0bdc58d8267030e01c47b1470b8ad224ac32f8a1503c61c6c1f789851ec61e04172913d03ee061c6a1899f16020e3c241c7a7143d0fbe2b487910ac207bc32f85d124c201c49178f1b00ea06a4303852707ca11ec24183a107dd120e7788fe107b111ee8ed817687df0e5c80e839d090611ec7f387b314ce4e42055c65f0cb21c6c58480ab161a2612055ca1503c60acc3c085a10f5e422a051c76709c2154c55784f507de02ac0518f8e8db71eb4092869a8daf0e941d1800a832f101c7e54017832e005c89b46c78a5e52b429546c58c1a182c0d4840900c912f649c86e51261129e8f0912288b719841364425847a06b2136d3bb097908de4e685bd13b502965158a130b7a281201dc1cb0309003600680a500761b14363919e814b0db41898279108e180c0a391d480831e2431880a511fd00ee189800d06da1e7c01d81d11e2e3f0c9649153020e1094600403b80ee3dcc01d8663046e0c4c006802906da2cf4154809f016a08f40cc80750db64b1425387a307ca1e246ab840f08b500ee01d836d06260aa201dc36d06261e94136400d86da01dc18986d7167a0aa405c80970082211c01d879f0f4a0034136c70b0fae0f4c13681fd0e2f18ac9cb87168faf055c87093a48e170f6c1ea81fd1c5218aa36bc36d06260aac1b680770192050c3d086d70c06198c67246d786da0c4c3d082ab1ed2032467291db0c0500363d18f73211a069c11b86330cde1b5c0068a2b0fbe2892006c70b001a1e3c49c82e913251b5e513898f147228344f5921f13511a664c1858f130912764c682e912650ece299852d085e15ea052c165193501de1898079094e127425491ad014a0db4154819900ea504c1f285090f1201dc554919880ef0c4c1b68f0d00ed00363ef875f131a003449940a580f2129c25491ad18920c4c1d981cb0332061473d86d70d3202943eb4e7b8cd209e410843b39cf601e42538c49093a0c4c03a94130766030c15380471ee63a6c3348f489ee719b45544e7b80f2129c254849d06260aac1548f0d017a066403a941307ca39ec284878900ef19b42bc407580ea01da73dc3130552066415580bd1e1a01e42538c4909521274a0983e50a1210543c485351cf61b5c3d38f73279e1eb46d18ced208a43cc68f8d6529253dde3f88a489ee701e42538c4906263c3424e94130952142415580bd055206641f287891cf63a6e36b87d78f4e1f5a73dc313175e15e203cc3131b363f6489a407780f201dc00543b386260aac1d98e0f094e143a73cc5510f1d39be33f856f1e9a011ca1e821682a7384c51a85131272054c4f78b511c1a3f441f18b090ce243bc4ac89771eaa28ac85b83e718c5054e50f84f10a9e054c50884e10b1e38544bb8cad18f2276c6238a2a8e031c0437f800a9b1b17145074ca5885a3622415cca5096e1f1c65390331b4620ac93992491b1a46ec73789bb0bd2451a737c7c71e664ba26c6c7c71b4612dc5d782d528ea4bf4a2e4d5d942619344a54c15940a19344a44be38ba6175421793fb00152cd64cd828913012bce1818df2959f4b1c82e4aa38a12142c20180c500c9038e585852b0a5a038c07393bf0f112a8637e8e5895031b2440f4a5582fe076a47bc65b0f1d00167808ebf094a001245ec64f0f1d22964e287a9136922863bb8e7b03a229545408161059d22762ea85d300152266016802f172a225a260c3150981222618f8af2910702b4557406f8c1a182c0ff8501094a01ba43dc9d51266344c4a94877875e002a418c2930c020d0c14c883125ca4692433c9b512923dfc502485f852626e40c99202907f17144544831a626278a415d31d13e9208e25385088e430fcc49144cf860a0aaa14bcd9d26d908c64e7869f13a5084e32891a083ab198c31640338c9e4b2a00bc2310425002e779800b1cde005c3f08d8c802f002c737879f2209003e2708b84801b0ba43c7400b801e00340058033002e0a5c0ea8d8c85a307cc3908fb0852f0034005800f0066005c3cf93db182907563f28ef280730c2c1d082d080670a5c01c80331fa2222201cc1d511322294006800f001600cc4448ef31142133c2b8803910cd)))) (q (q (ReplayFast.packedGroup 6 0x9f433c865f0c6601bc3a4879f0f42304451a8959132648cc79e4c1180de1c6c3a387e5211509f613e867900de1c6c3cf8b0d07de440a2bdc2a7271d09f613e857b0f8e01bc38d9103060a0db455b92c9156633dc154865f0cee0684961857484fb01bc38d8c11063a317c08dc36d155219e43cb82ab023604540d4827d0981317e2bd87c7226a01ba608cc11206615ec3e3874b0f46368c99487e500dd30462bd806f16231f944f94a81a3fa41a2300c79f140115ee2bd865f182615ec32f874b0f462ae43cf8da31e6115ee037871b0af61e843cf932d25e644a22bdc5d1182619dc3cf80979b46427a037c06f012e286229ecb0d2401025e01c876700de290404b87a3141616f453a409780de00e43b38a410ede25c43b08a3f0ed628943a580971266153c2bd86330cbe19dc33c8a2f12a6180429e879f0f42290c8278a370f2e0fbc911453d807201bc3b3853d148129d63cf8a428c0319e432f8a2f0f4a269c3a38317060a45c22bdc03900de1d8451f8795007201bc3b08a3f0ece29043b78971062e14f63cf910114850dde4c68a7113f5025e01c876f00de25c43b08a3f063a1dac5128c09119227ec4ea8ab90cbe50ba037c0390ed61d840378a27206a180450980970cfa32b4a3d8377265624b21bbc76b0ec2289c60989870f4634b4502409780721dac30090350ec2289c3d18a13012e33141bb879f0ad228aca4a8aa9062e0db422f87c505560aa40a58ff90b62004403181ac88bf0db4423873526960aaa1bbc0390ed61d8451390350c02025c50989cf0a961e8c2ba8db7063a2ebc8f5409780721dac81a86010ec2289c9af8b1314421e944d08cc5161245ba037c06f012d09466968936812f094446880390ece287404b90d30ec2291407685d1141e4b8c656827ba91a24da128c0390ece434c3b0936d1489024617b8090812f00e43b390d30ec229140768a330ce24e1455c804726ca31e4a3f87ab245501be01c87610ede1b2404b89730ce201bc30687930f2a4a7ca358251064609ea037c0390ec21dbc4b987a300de32b41bb8f4d12b600e43b7891b12ca14f43a589691b5229c21bbc6c900721d843b78973123619c4305806f00721dbc3b08973195a259429e87a30ce21b244b48da90c1a19c4364879308be1d1465689650e9608d49c08ab718bd01be01c876f0ec225cc3d186710d9215ec306860b0f261e541bb84a516ca01bc00a81ab107f017c2d84377907e19c43c986c90c1a1e943e28377182120fe33887950f261b243058ab715ce48bca358b63079e2d943e2457b8ede25b43b089730ce21b243cf87a50c1a1e4c3ca897712ba15ec41f893b041251aa41fc7610ede25cc33887930d9218340f1946b0d5f094413dc23504f515ee3ca82d50e9a1d1c55b934512b6377c49d40978d9200e43b0879f0f421e8c54090cf12aa291c51c8a0d0d5e18cc32e86731462275c374883f13fa2b3c1b687c514ea15ec5888ff90022025a588d2c922c1025e7fc8013012e45748954a758c661d243a3831505520aac0d481a10c0e02d48cf807509362c42357c6c90c1a0684305932f00721d843d290cf13521e7c5238a8112aa1d343a38acf06da1f14252919f00ca24d40a592c90556263c16a838f0d5e29cc51846af931e1abca458b6514ea10bc4fe50cf95021b2463c86710f264cbca35825104f5409613d873e90ab02fc18182aa817302e403a440b88a6409201cc9e10072433c3cf87e113dd00e64f5803910aa27a420590d301da40d2205c9eb007221544f4866516262ebc890934515522adc30086c90c161834a35825104ee0f3c52a81ab0f8a18b400a84a508aa102a890c03910aa27a44f58baf1626199489086010d9251ac128860d046a082413d512193d600e442a89e90f3e17b242ac71b10aa412a787cdf90f2a0c9c716937527a210cc85e4d35836a4a9a698ca7112fd2106182884090ab34c44f5803925ce197c554879f21a500e64f589e510aa4e4401c8f0f13de44842b285711a6a2adc33b92e78f3e40d2890cb090f2619dc3004f0fa60634ca535c0cf150500e64f589e510aa4c0c4f492e7272227849e289c7128a19044f3885d11da1d1c3ca87970d1214d460c8a6b1e1e107420c81b507c2384c1f7892512c600f40b580cf00724c020b5c2f1020604040b59120a78b251497389e7061629444bf539193d64c0c825538b928a25fc1f09074a6bf2c3402b8600a6074c0c42a894513ca4b9c4f387970f2618cc33890350c021e7c182935f13dd4c0e4f085d113be4e2c9c2879f13de16f442a89452606271c4f2864725ce279c5e081b527214efe39a83daa7234b9c90b89ef0e8e1f341bf92491de239ac300538b90aa25144f29303138e191c97389e712fe37c44f7879f21a627b481a8c7925294e16869903526db19c4609530390aa27942b885650cfa34d46098ab7267a434a69ac9252606251242ac8550c02331442a90350f3e34d242ad35d10aa33dc825485590aa434c9a2933d8f3e492242ac67906363f2442a831b0cf23f244bf85d118062774021892513be34b44f048558cf2011c42a89dd138e17444ef89e5259a278298ecc3305514c4e32c818716354c0e1f0897f05ca1d343a391a8a5fb0b946134de18d6e3782978c3d504fb0f6c127827ca5cf1e8497352e98e92297a973c9ed0f4e349a58cc4390402) (q (ReplayFast.packedGroup 6 0x24ac8c5899e95ab1e8c3cf8793003615846d1856f0a6a1e543c28ad5060a0c5c6da927309ce4ca427392fb22b6139c53894489b6b4abc5014ad58f461e7c3c9801b0ac2368c2b785350f2a0f3c56a830b1c6a36d4760c9f5130e24b461d8a049c6b259c4b2895b1876246a6dac3cf0f421e4c29a801b0ac215bc3d1879f1b461e5456a830b1c6a1db46da4e358eaa38d42f5914e9b6b0f3c3c9801b0ac215bc3d1879f0f2a2b541858cbf19da1e9462d856b05aa1e846da89811932260a361c6c322c536d66da899b133e2674696891e9b6b33b46d1838f1b6a249c4e489470ca600f40c98a6d03ee38ce46a87cc9b6b316c676918b125224c46d6c4e71b7532fe3d087a50f3e3e244bb8a2b140228f44d689930eda324e273942895ab1e4c00d85610f3e0f3c65f8ad51b5a324c5154dada4a234563b690fa997f1e943cf8db519261dec6414c938f4a1e7c98b897695ab1e843d287a30f3e4c9c6348ad524a131a693984e71c512b568459255192643ea00dc7930a6a1e543d087a50f3e0f3c01c801b063a0c8c2b485710622494c9248b8f18b62b549394b8f8f3e3e2450f858f24992b568458fe280371e5416a87a10f4a1e8c3cf83cf00360c1466283170bda217c63489ee90bf17b41a18d7f10be26b44c98959197628d242fd1bb24aa138414490ce868728444a48929133a260c7a28a0680371e4c00d85350f2a1e843d287a30f3e0f3c1a1925f10be1d645be8ad5140a25244948ba313bd2b5616a87590ea213844f089e30b7a35941858e33224a1f343ac87510dc2485c56a89e490bf0b545c7830b18b638cc8948dad10be44944f089990b7a1f3458086e1242e06d468a485f9b5a217c496892b0e4232fa42fc03910be284c70a896a90bf3b049bd896910be2582760c94b10be250a6d6ca051292259c494937b13bd2e3e54c8d65171e272c4a48967125245745d14d6592c626c49738944971f2e3c4a589cd1256016c4b44b8f864e0acc01c930310bf163c5c1434380721e4c29a8ae71e9a316c42f8a9906862494494892b0e422e621a1d1bb068644849244b7d92ce13844b14343a1f60d0c99589b686871df462d8b8f06862df48644b8f8fd2267a42fc977135a27141a192229063249c4988923125e20ae3748a5e80371e4c3ca82d50f4a1e8c3cf8565096e368c00d8305062e35fc79891710fd24a6200dc7930aca14d43ca87a10f4a1e8c3cf83cf1056006ca308f8890571e4c2b2853515ce3d34415401b9b4612dc16a8831061633b45c793cb10be006c4b289dd13e23e744f9401b8072006c8a7851b1d823594999891b124a247448c88d312560d1c48b85c1071e36b44088f190f994cce01c8c9512b6261470a897e90bf284c4f1885f13e92e3e25b8e35229e17ac50989e310bf261c790892c9063217c3e38b8f106243ea5c7c95d1332266c4cf899d123e163c5c7485f92be25044ca828310bd4cb603e807b0e314cae4d88e1513694c9e4bb8a2b262f26b44e28f7f12b1497e1e7879f24bd4c0e3f48deca60325844cb89431efe26ba845c5eb211520c61418830a5cf3dfc4cc52a1927e0a0c49d529f92ba266470a891e990725944a3899b1efe26ca5d9c76d0326320c5d9925d927e194c4cb409d813a01d25bece5f275e17ac4de893116fa279a911d31712ed47ae4ae899b13422ca44d151d78eda1d6a8b8d45b1329397e72f896aa09b13848644e7b943e39ec4f7482b896e368c826882b1e6122d650b8a03116a27828b0c969129627348eb892a95332a644f1515d8506266402d891ea26b26b4141897681d703ac01a51298efa1a3a719c95b130e24f47198ba312fd44862708e28a1a751944f750cf88fa325c864c0390eb5427e3f48a14a11726f43f48a16a0d30e3c864500d93ee171450343cf8ce21e4c29a900d0ce21b2430682350c160f9c3d1879f219e1e5410481ab0d5e00541858323079e1f142c6850100722d942b28da3096e41a427a8d319a622772834c03909ea2492806c6c90ce24032826c9771236259c4b28f2f12b54036a3587929ff3096c126873c8d5f51ac357860c94c71594335842f14c6130c363476192a6252c3f287f10ec1327e03d8c9e9e8319cc9994af5859a2bd40aa847a9ddf09c41d183d89bbf2544351894c9a4b0dbc6924c8184e24032577c94b0fda1f843b0c9570f3e2562390c721124909f67788aef153501be7778628807309f4826879f00de09f401c876114361f94523427d84fa01bc01c876b24ba4b9c13ec27d21a61e7c6404da98fca25a2640c0390ede09f44b4932700dd21064b28da90b7e1ea44bb427d84fa01bc38d8de5162a2102468c31b034e516410c82391e81210601c876704fa21044e1909900dd2106554827d00721d9c4ec806f0e36197c33c8a3312ae377c6408ff910820c5c3cb83ef11a240d65288b1b8f4e28ea420c0390ece09f433c89570cbe28cc31989c300721d9c49b82f7007a01bc58d8267030e06d40df884111a13fe6037871b2135320601c827d0ece27646ef89370aa619e44ab865f14661d2c3a4874713fe42ec20f88d1060a07bc6404ddf80721d9c13e865f1466276460489ff0a72107c01c87670ba2283c5198c8b143909f613e8dde9ceb02fc73a4ddf9552377a7a0c1a71e810a5e14b852a9bbf01bc38d8c5f8f3e440a608c015254102ae055894a84fb) (ReplayFast.packedGroup 6 0x1e8c00d867d0cca19fc709810d0bae3c6c26280150879318e02a830b07aa0dfc00d87c10f8a16343d08ab30a6a1e7c27880590f4619f433f8665079e4b240528e1319d2368c5c78b830f99029627880390d1e424c0528b8389e200e490c8b8320b51f063e093be98170b341658c0b1ae1317607a825b181700440ee40a58f9a029427a824914c12df64e5915d12cd092627883f30e4209244e54a99821e1cca42fccd70015214e4b68a211376253c4d182eb18b901563cf8054849338544b04055803619f402a924b13b501563d180551c52284202ac4f100aa09241f980390036199433f8633079e214c42f830500e2061c3d0906690bf1e946bf88530036199433f885f138a256451a89ad132635a465d485f90a61e9400d86650cfe217c4a0897b137649e44ca485f80aa1e943d184f110a6006c33f83cf1ad21e8442f485380aa09243d1801b0cca30246d190b30af713c401c884e84930f3c4dc8a2b079e493a02ac4f10f460f3c02a857b1c962a6402a857b1c961e8c00d86650cfe214c124894912ce016c494485392da253c02d892e8493006c02c867f09e201542bd8e4b07e600e4124893b19662462124c4f1007209244b4884f8b1e32ba2bdc4f10f46006c33e86650cfe18cc1e787290af625dc5158959146a489c0c985e924711ca62788039140a25245038edd12cd15ee3d2801b0cca016433f83cf190617149298c6712da26ec4a78f7f134509261f98c0a80b31e8c00d86650cfe1d6402c84b70f3e434c3948853049215ec2708983037e213c70990751369213e2bd84e10492006c3d1879f0cca19fc3d283428af7092400d86650f46016442983cf0e6a1e7c33f884f136215ec0c391a5159b0c5c1b682a8909f434c3ac938a8af7016400d867f0cca1e8c429824907c225fc33e884f0e5212dc3198e1325fa15ea124c01b0cca1e8c02c867d109e0f3c39a867f096e1e7c3198e4b159a318c5be830500e2061c124924898c71e8c02c801b0cfa213c1e787350cfe1ca43aa863303262a4c3d18059159a1e7c92390d2959b1e8c02c84b71c9615ec00d867f0e5219f4427866510a60f3c39a87590e9618cc559830b0a6a49842488b7d05e22b140c98acd11da277c4f084ed05e200f40fb84c9036a46f40b54acd8eb22e8a429ca0709c22792427c9cb09c2271a39aca0509c2278a394c94909c225122bdc92509c224a2274c06300be16c48e64491a592117c2bd884e80b3006c33e83cf10a6318c559849125920db402c44918f46318c3cf88531566158429a87a1061637243d28751003619f4332867f0c660f3c24889f713f2486c274839f059606d466444e998c6214c1858dc90036199433f872909d2203456691cd0a1e1f14032873526952b3642b85db1a4913a636785ab0f8a143c566801120c112463a584e709d213ac50289cb129221944b38929115e23d44ce8a0703261242394c85318c637241858c9f00161e8c3cf8ab30ac2175c6d185cd0ea2006c33e8665079e140475b87290f8a0dc4406817707fa127c21e84c50dc21cc4399cb8907b11ca639986cf0e523b1c2624c6398d2006c332867d10a637242b08b0d1eaa3b8406783e70f2e0b543cf867f079e318c4ed89c512b224e47038a1e98c71d2c87d90cf0fd226e44a08c631375433e4a58a1318c62852634c7a30f3e31a42e64a7393ee2f044fc4853803619f433f8049079e214c53990c9a11642767c08054a117302402a4a73803619f433283cf0c6619fc3d288530f4637647a287a10f3e15843cb82d51f3a1054539898913261c444c54a7394e640064dd909f146929ce6bf87590ea237bc5398fe38e2225427cec52b0a5e40040b18ef70a193d164d98981128e27dc462899a90a71e8c00d867d0cca19fc1e788531bb239344b28f31862e2c241b682ab00b3140c02c4e4d9b8a006c33e8665079e158458490ee9bb31d5427389cb1292260c85d8a0690a737143cf87a10f46006c33e8665079e0a4c87785cd10a636d64c084e71305214e3d1801b0cfa199433f863310a6251c4fb8df113f1214e27389cb129236d449445cd9402139c5084417803619943cf80550cfa19fc31983cf082e1e843d28c971b8a3c7c2e689db140228d476d8a1e8b9b0a04418838f05b6462c5364417879e006c332867d0f3e1e942e6867f0c66105a2e6c5c1213a0e3c8f545c1a24a27ba20bc47d0502105c4a28dd913c9105e6ab847d050224048588dcf10a60b645398a6d05720aec43889d1146a17042e68517037606dc06c84169b9f250c4a38bef129d0fd61e7896b272a261c1fa879f14550fd61e7801b0cca28843c0867f129a0b640df82b9071e1e944d040558036199433f83cf0f3e11f41fa896b129a261c4dc8a2100aa28aa1fac01b0cca1e7c1fa89bb146a006c332909e87eb006c33f86650f3e11f487d83f5128225ec0df82d91b9e1e944ca43f58f3e43ec00d867f1c9a1e941fa4f1989c2394e1f9854b1979393600d867f18a219943cf847d1c9a1e946f74e4d85020e24539801b0cfe2e4e3f4894a87eb25ec4ad893d1efe25e21a9cc0b07ea064c5c98353053a029c7294c83990627d271ad301139d35966b289e29b6b4f645034cbf9302297c4be4ad59336139c8f5401b879e1e7c3d287950f260b5400d85610ade2b545738f4d198a32fc8dd8d7f18b639349398c5b0fd2))) (q (q (ReplayFast.packedGroup 6 0x24cc13ece1512e109a633c936726ca0c6c88241bd925e281c50a8beb12d9032667b8058812b4a7c4ce40598036317a02ac4771f7900d63d08a370fca285a00dc3cf0036199402c8055012a2acc06487a5006a1e843cf856119d206f451089a312da28b43b68249850636ea0dec7a300aa025455980350ac21e7c6d1801b0cca33a43d287a1079e371406485350776016433e867f037a228c42c89cf128623a46e989c913b6248c4b0899724321db463f82f10f9a10841a38b9f181a1a941c841bd845e09240de892d1c4a27d2124d081133508be48d8e2512c906f6332867d0cfe18cc38d876d12022fbc6e78845124e28040c981bc806b1e940648055006a016400d8665079e00e44f189e512c617a44cc8283045e392c4ee877f0eb508be01a87a5133203241e789e3003619fc8d289630cca27944a2867d138e23b442e8039012a0eec319871b124a497c0dec2f1007a17a40fd81bd212a0d1c5cf826907e2201a064c055012a0c2c55987a3003619fc1e792c9045e0db45e384e91f5e2a6c776810d0921025602a8035012a1e7c0648b0d0ac24922064c7a500aa0254725879f006a006c33e86650cfe18cc1e78d650ac23d541f387a124a6325c064894117262562064c0c9032643ea064cd150bfd02563d287a30036199404a80c9133a268c4cd92cd133d05f66d18e24819300d499e80950f46006c33f83cf019205f4433896682fb0254064801b0cca19fc1e791770f3e0f3c00d867f012a032464180551b924c9c69f853f0a8e24aa064c0551b9201643d1801b0cca19fc31983cf060a2c346a585350f3e1e8413e8da3036a40045f78a731401025602a8035003619f4332867f0c660f3c4e889c71b9238d41828d4b0f3e1e8413e89db1c62274a02ac0c9012a006c33f83cf0cfa01248648054812b032404a8055006a006c33e867f079e278c4e3894512fe26c42f490bb13ba1e7c604931513dd032604a8055006a006c33e867f079e384c6e289e3138e25144bf8f5f13b9025602a8035003619944f28dc5012a422c02a4095806a006c33289e500aa19f433f8049079e427202ac0950036199402a803513ca1e7c51a822f213e26ea04ac0550f4a01643d1801b0cfa199433f8633079e02543cf87a1045e03244be891d1326262c8ef8e250e223d1420a85611f39032602a8095045e006c332879f08fa1e9433e867f0b0e015404a879f0f4a08bc00d8665079e1e8464b80590cfa19fc31980c902fa4f8c7a2841f19c62464462891e845f006c33e83cf1e6105f664b847d02fa08bc85d8a00845f06fc64b883105ca08bc20f8803133508be64b92d082fb251c64a893e8193006c33283cf012a1e8464b879f0f4a19f433f86330ac239347ce84151bde4b447f140958f4a00d400d867f128a25fc492899907c21e041728b010f3e170202ac7a5006a01643d1801b0cfa19941e7805512da26244f290ef082e40343cf8a3480ab316c02a803500b217a404a8039196a25fa04ac0550bd2316c02c801b0cfa19941e790ef206202548eb895a812b006c332867d079e43bc81880590cfe02544a18947014b338448c40958036199433e83cf21de40c462d81bf012a27244b091951245025600d867d0cca0f3c87780550bd2025485d8964812b006c332867d079e43bc02a80590f4618cc0c9841705b2025449489270b8a1e7c49c4095837e309a02ac035003619f4332867f079e25344e78a2113c6261c49690ef27b227d201ac0950f3e006c332803500aa13c401c80590f4619f433f8633079e1e943d080a51c26054c8ea834324f6425c2c783f5049213d2052c01b0cfe00d43cf87a50c661e8433283cf192e13c401c847d00b2025478f87a30cfa368c2718d572292105c9ee906912d9025600d805509e200e402c831706da117c3e282ab0b1a2c2404f853509f100d602a84f10f46006c33f83cf15660c2c2748035012a0db496482a923b6045488c80c8812b1e8402a8ab30a6a1e7c02c87a3003619f4332867f079e02940be8094814b00d400d8665079e1e8464b87a500aa2acc29a830b0f3e13c401c80590f4619f433f86330a26392c92f84c5212606d416582d306fe0f1c2ed80a50f8a2e042eb869d0bf2092445a4095806a006c33283cf00aa2acc29a830b0f3e13c43d1867d19d2368c2ba8b8f021e2e241664035803619941e787a1192e1e9402a8ab30a6a0c2c3cf84f1007201643d1867d0cfe18cc64087c1087a20341b680351c26217c6748da3171e134c04a81b502fa08bc2f0848d12d6268414191ae8bc3186c4e8448d89e200e44278728845f273450a8a5f13e505f66d184f124322e0c394858f2161025616582cf078a312c54c40358f4613c402a84e9003619fc1e7843d06da06cc406848d0f4a1e841858c81044e199464b8ab30a6a1e7c1dd803900b219f4319871b0f6a1e142ba868f0a26498484984c5036a00bc16582cf030a09841bf80cf0a4a149c01a800b014a0f747ff8b810dc247ec2eb87cd07ce17e476c88450bfe17843ff8c5302fa08bc04a8836898b49ec278868f2126325c2628b810bae186c5e08e111c7a2e8c4a845d789e24a848e2858f16f9131664b8b830c3510f600d805506161f046408ab309e21e8c33e86650cfe1f141ea83db073e1ce4398800b18c6052c2d8849b087a15d493080c8887b01541858ab30f3e) (ReplayFast.packedGroup 6 0x372422093e91bca263451787810e9d2de63d48a0a94a7030c18e80491f16294c6048f8108123c3494182ac94a7454c18e856f184605545298ebf01f12ad606185889533282c9668a1890f715bc3cc4835837e0b6431d8c2a8a7b0c8c6dc43538ae236bc85a8a41137e110c2208a2f01f6242446188790a7a25c441a803913d2344c43d925b18a226341408ddd06a6289229ec4410f4a2de42b88d130a7920d66e48b790882344c3a7c7a5240111063a789bf0882290c3f48a188e9f1d3c4fd83231b8a3e944f48a25106a2fdc4ea83f3148227a47d38a18906b1d3c1918797143214d47e68dc520ee27a401c8fa5144a27541f988198f462e5c50544418882402a3c8c65f1b661e42220d0b50f52282c3da83231b8a3e9401c89e914322064220879d0cd63f2a220c74f14321ea450583231f4a11047534791955a4bcc32f8ddd0ade2ae47878de9254d1d3e3a78a410a5219b44a9865f144a18cc25d856910921e9c4b891a1146d1d3e294866d12a6197c51285690f4a21244d38e1322e514a62b48792897715a46d79102874f005421a93748083002451f8a430ef21dec3be8a2f13f6263402080c7862215a46ff8a57018e09566b08254818f15a452b84371bfe05949a6404194861df44c6877b13f61de45178009147e031c02084bb0cbe440c0e2839f074d0106521877d131a031c881839f0ef627ec3bc8a2f038a002451f80410cbe0e9e316826d0592400a020c009147e290c3bc8a2f0efa26349d18305008227a45bc89d50e9e28945a6914d06da426a063c04113d22de44ea89330aa6290c3be898d0ef627ec3bc8a2f001228fc0638a19074e0c149d18aeb1de235847cb918d12a6033c07881d700ea3f9c01e800b08f63fdc6e881a923f60ffc0328529137e1e2617b8e028a530dac1e843a794861dec4fd8009147e2864063804113d22de44ea89330aa61df44c68779145e1d443a38971097602b454c865f174a20d46fc40c794861df44c68779145e002451f80c7074e2c743128ef0874f031c52183a70977002451f8a4316f225c402089e90efa26343bc8a2f27464ec21d3c779145e00245568a3e818f290c3bc8a2f0ef627ec21a804113d21df44c68b79001228fc2938a1919ce2bac3c489711ac22a643c893d127610106521877d131a1dec4fd8779145e002451f85611706197c1d380411c023f5431284bb1de22ad47638061094a031c28544bb94861dec4fd8009147e01043be898d058b2a242b082c48083290c3bc8a2f17060e9c0048a3f0cbe289433689530c661dec4fd85610efa26345bc89d5008201f403f84c3232610dc25d8bd1036a14bc6078a1900ea033c16482c7126615641f283fd007a14a44b88d4908f6027c08082f7137e3f6483e8fe707ad14a60c982f103ed01065218b83074e002451f8779145e197c336877b13f615843be898d16f2010412a852f01e2290c3be898d0ef627ec3bc8a2f17060e9c0048a3f16f219b432f804104aa303c2b08a2512a618cc3a787470016076477889710326340455a42558f1214a467340418ac2059447f800b04ba09543188041086a14a49b08185269a2df455a43a7801228fc3bc8a2f0cbe289433689530ef627ec2b0877d131a03bc544852f097e18947768e7d12e207140b289bf00160e9c5c04b8394861dec4fd8779145e002451f85610efa26345c180ef0a5e2a2425f8799061e254c5bc89d5062224cc01e830b137e0b545c78c891842286404f855915f92e3e0b293a49707290c3bd89fb001228fc2b0877d131a1de451791470d8e1e240eb862b17062a248138ce69707290c3be898d0ef627ec0048a3f0ac21e64188830f12a62de44ea8933007a0c2c4df82d5019e28642ac8e0296fb103403181b296f32de45be8a4296f32de4517877f13f6002451f8781131a159450c8ab3137e1fd48054b819efe269a5bcc009147e2de42b58b8096f3002451f866b0f5227a45bc942b170215c450c8c1305a52e060048dbd147d2de60048a3f0aca1e4c9a9867712a628944f48009147e2e044fd942b0efe28bc3358c1312e22de449983111a152e060048a3f0aca38ec51787810f2e26341828311177625c25bec009147e1de43bd8a2f1c7627ea54cc9e9170224cc5be866d15312e069b489e91a32282c2c785690eae00e47e54b7d96fa1e5254cc5d115312df6521832122012a6670a8a0a94eb3e2c2b78a6381863cb2433ca151cae287a42ec67f06420f8c13c856b1cde01fc9694859a7da27fa429cae925d906c69c981b100c649da1a1c343123a256c176897a8713257c1c48976909f2614a528980908b19b43c948378ade20c61928f1c900f298c58b47c18f824d1497647ff8c56080c3a147c18ba21ea43d18ae910491e2e956891e8e730f6c1e981570bb51ca670985e08e4349643f293988e2327bc51e93b514851a3e4b48a13195226122f0c01b2205175e19293f68b83006c4a98a371be229d22c3c0cf1729138e3f98b13143104ee33c813a80b7252c02d8a12898b4dc401c8b8509ea1c844964491926625c45da89a6891b3d9c49c447d88fa24849fa891a88fb11f417882ed128111f64af82f7127510f642989e487eb0fd449b4421936251444db4417936224843c5895e87eb28745c289ec87e326146688a16879f448c4f74347936a1ff45014343a54a4a3c4af42d39416)) (q (ReplayFast.packedGroup 6 0x6c4d38ebd016323344ae80950162006c3d089a715d2269449f878b11d6247c04a80b10f46267432f8ab71c1a267c6f48978816326ac8e5809514d2197c47588cd12ba39ac7e89345175e38344bc8ceb254e0b5487180b094d323344ae89ab11d602544d092f9134e19947e893450f2a2adc706925d127e0b544bc8c5b19d6438c15e81b51dc6374a475cdc51b9d233604a88cd11d620de41b93c914a523ae47583171b9d23ae48f8095119a25e43cb85611336267c5d78db92615233604a8305175e23344d34161860a0b2c54d81611cd9190618281d705962a6c0b080f487ef19044cc8095133e23ac4d3801b1c0a26ac2c9899d0f5229a45c6856107ed2e3647589a7162602521fbc99b12f226b44ae801b13560254332856f0ad6247c7d18995268a2e344d283f71dc52e3604a8b8d07ee4a9a5c6c93f12ba268435185eb24ba32a25c0c6d90d5d29a604a88eb134e199455b8995133e23ac4d3801b1356164c4ce87a9240523ae4cf9309133e1ea44ce859325dd1e2e7b089a087ef06d41fb46c182fe06aa320c4f1133e163c8ab801b1aca269a04ac99f0d822e0432085d1133e1e2c18b80948f171e2c4758a6897031e2c7018995133e2e0438d9322970329a44d38b81260a34525c0c78b133e2e0473586c18d8226525c0c78b14d219dc56e86410ba226745348d61279529a65348dce877b403c1de4ad58ad22e02534c78b119a269c32085d1133a266400d89ab0b2e265c2708039133e152c5d5891f18f22e324d1c1870fad23364cf87f113561f943cf89ac8c831e2c4d18ad5127e0b7c6e7830b1cd6267c46689a71756247c5708e29132d0b7e56a878b134635a44d38def1c0e0b7c2b588cd080e19dc717846d88e211b425984a3165d0b7e4ca893f12f20b7c32081bf132e294c534891e9c0f1e2c6f78317119a265c703891f1ad2269c56a893f1346267c70885611c5335dc4cd4e11961237ba703c78b1c072eac4cf4def9ad237bc6e292f49bdf1e2c9ef899715aa24fc4bc895d05b2268c0df8781123e4f644cd85610b0f3d542c38ee09ad325e456a893f0f16268c3388fd10f2638344cb856f13364f6448f4ad58f1619e456a8e0d13352b5656a8d69064a247c190899512f2267c3f489ad1b731ea4696899c9ad334143c54ad5a6ba1e2e4d1878b17d636e456a8fd3132e0c3c4cf87a9133a1e5c2b08d6895ab36e45f587a9133a1e2c4bc8def198a19fc7068ad49bdf4bd44bc8db917d61ea44ce878b1b8a0c8448f87970ac2267c6f4cd2d1335374e8d089a49b73268c5f587a9133a1e2c6dc85350ac215ac4cf899b048a265a6dccdb912f22acc6e7c9950b871b044cf43bd8a8e107c273877f0a3a170c06a83bc8d831fd43fe86c09b731e2c49f89a11346267c6dc801b1fa226ac4cb87650fea26546e28b09123e314c9ec8e7313360f9c7aa4db997d6269c6bfc7f125dd35c6a39852e8f171e2c5f5cbeb13592e365c6895c97d7267c3f287db0d811e2e5f5879f135635c46bf85710aca267c4d589990fe2269c33e8aa90f1535fe584931b160a45d26b8c99f0f3e4c844ca4beb8ba226744cc89a1132e35c45f5858f133d2fae5f589989ae3265c2a5899e97d70fcc2708bea8d831b044d54bab934637144cc85d1133a384c99c899b1756265a6b4d2cd133535964ce899f0f524c226b0c99f0b7232b44cd4d4b84f20e845928d25101605547fe4d2587420c1c1e941a38cc6068c7d04287850e029c14e4d15932a006c97089aa8d83006c4d345a98d821b120cdc60d0d8a06a4062850b0b5a16a43d9403b833600ea685c3fb282533be03b8efc99c303ac077c0ef0139335e1838cee99a31ea45058c2306361e5c50c85350ac227ec2e08c3a996728742668a40995f1d9461a422f845e25b25c0c0c7170132a63b6883285a318d41684bb383c62eca645c5bf2925322600a9006990700e4a3b4c7f89e24752634c0152915319e8e2936a98c7006c8e14aed80722bb2625cc4b205504ee00a813a98bf19146f8440f8f52518a0e1d44f149504be3c081c2817b1e142074075817a01d2096c12f00e903be0968074819703bc03a40b3816601d205bc0b700e902d605a80748133026403a40138026032a09ac01302690046008813481e7004407940f5802203d207cc01101f10eae6c2892a86f32bcc074808d07420ebc1d683ab111a23fc6f5852d18be400c2b4837903ba50e403a437983423fcc95a8fbf0f3e0aa405f86d906f2394262fc42b0ace14c2628ca0f143a16e44ff4c4b99ee3792615c7a72135309e27386f498470d4c4994abf8f4e2afa610d3bd14910e261c4895a95ef4dc457b89e097d700e427a4bd192964f644954bbb8fe227325d2c99112ae2e8e4ff893727b227621bbc37712652e7e6b4892112820b944bd4b97930a24ac53889f2972724ac2de8928971f264461489fe849f0f6c12783d496f352bc50f4abf8d7e1adc84d4a999ac22d5c03a4131826201d23a7d2b501720aaa2e0c5130b722de482944418012194455f424f849e3f9a1fec3fd07c90d4e2208a2f06a627543a785d11416170429a8569171d170654c8441145e1e4c66e8f370c6626343d085c0971f27ec20f8c8b14312a663a7835313aa2e3c4fd8441145e174454c4b8f9c264fe25c1cbc5023d2e060748311009249849e3908296fb4b344fd474f9b8a) (ReplayFast.packedGroup 6 0x502c9a28ddf0022094c1858ab3193e1584086805313460b7e3d5829680a72acc2b0934527aa0e8455b830b0f52014c778946d1816077403287d5002a2dcc381872f0916140c28284aa84a71cd412981831ace1a8c3da87db1afa3f4447585590f52502ca1882df123e2c242b08c2702190b7e3da86a30fb635f404a8a690f560b7a39acdc50d471ee404a8d670f6a24fc2e8940b09c2220c982873511d61a8c1f981830a962dd2441c2530306220c48f893f1ace266c33e88eb0aa619fc3da80950ba2502c27087b90f6e2b2427c8f19013e288c45b88fd22aa1aac0bd80a29107359c4cd867d11d624fc2a987b5012a1744441940a933724fc3da80950ba2502c27087b903062aa44cd40958f6a02544d24bab864e2eba5c6c2db176902566b387b504664ffc0c187ab012a359c3da823327fe1994534891f1552267256fc5450f1d2a4e3bd8d2094fb14fc68f42338f6a08ca38cc73d1a721c62534ca69152624fa534c7f520d629a46e2825294d31ed4534940b0f522692534c0fb0f6a2b7c00882831ace29a433e88eb1bbe19943fa906b052629f408685611eaa2acc7709431019e354451081bf0f020af2549cd6714d219943da8adf0022377c1a5828317f22ed439a825294d31fd483587b515be00446ef82932552094c5c687a914d2502c4d1810d1c1a2a4a5c6c7b513492b7e6b387f5268a41aa549cbb5127d268e0c18593123e359c4d18a7d11d64c147e8825317b624fa53ecd51259a2882534cd6703061ed43d4940b0b26247c34e86650dfa1cec39e86290c56093425981b5001629a40868bdb1a1e24fca188fd1156e5262534c6fd154237ac4cc9498945b15bc58949a786462eba4d2c1830fb635f24d1c183133b1fd4835499b970a247a39ac7850f6a4ffc6b392e3144203ec3da93ff0e6a35343c08a21192e359c191832506222d2c53e916f20b61eac04a47358f6a4ffc68885d10e6a28843cb85350ad215c46db810d17de23aa4ccc3a51f891f5e18687d6932f14bc29580e704d9265625084d892bb1c0439f47d781d22b7a0c1c1831425079e7ec83c5236500460f3801109ff4ffc119d41f0fda060e3518a16821b27e435189f4802313fc0f3823303060b548449305175e384c475801114a624fc2e8940b0b2e2ebc2e88d57096e00e427a83f30fad00465d78ab31b921744008895d12f204345b987b307423bc24bcc011164a1eca4aed2c322a913fe0f38ddf05aa422448f82f327fe2ebc0f38183046642246ef891f05e64ffc16a8d11127e4c144758e131f721744a0584b70b2e25744fa853909fd257635183f3270627e249fc9e70d46278a475c9d30d46273a3ebcdb723d913fe27a83f313ea36dc5f78a2083cf08cc0c182d521125054514895703ce25d488e82f327fe4c144ec8d110ca62a4c4f641e792ae08cc0c182d5211213fca1882e727fe4c145298baf169627b4604903103cd0e761ce839f00151ac680e8af289ff1ac40c1823321120b5427f90588d63422416a8183046613fc9ff80090f520e84592940b15e6033c4ff8a1d215e30fa0f3ca3313b250440f3937289ff4c145d789d91b9213fc519423383060b54844823312ae270c17c82eb27fe25d45d78f71146601244ec8a7509ff17444f68c0913fe3144454423383060b548448ddf046626e417c82eb27fe247c5d78f71144201244e78a750ba21cd43cb8c090a6a27d46db8bee84671a8c4de87f5142d060e3eb8ddf04a60bdc835823328621f5c1298ddf05e2247c17e93ff05aa422434e8ab715662ebc33e853511d63bc457580cf00a6060c7d784ff193e0d5c03886a30ac228b44fc86b113a5014e031836900a6228227fc7d71bbe094c17e93ff21120bc41199431156e19f44e782d5175e288448f869d11d62bac0678ef1156614d40c18faf193e0d5c0388561181613fc4fa491fa6ee25aa475c39d073e002c1cb83a1175e23ac55947d7846650c416a90890d3a255c49b82f105ee0bf44ba89c327fe2ebc58687d7074240741cf839711d722844668bc71e4641f403883c509a6140c2829021095523360d68faf153603d42b085d10f6522861b4827708f62ef23ebc93712ae0bdc4e1908905e225d416a87d706d232c23ebc2332862255c49b82fd27fe0bc44ba8aeb019e3bc484482f71386304c33e89d9161a14d416a8baf1466060c7d78c9f06ae3e5c2b089ff0d63302c27fc41f0d623c2c273940a846708cc4ab82e5126d08ce6ef82e504a5060e1198ddf04a60b9417e8d9703064ffa129c9310d4624b2119c957126e0bf417293ff2862060e7788faf178d056e1738440826b033c802409b8dfa197470c8e551ff22952008c35704960bfc1cb8b230596004419f8253030608cc27f40118136056c008409b8136056c09a46cd8d9a405a379cc010595170e3798aba89ef0c445fb43f7861e228214bcbeb012a269c6bf899e816315942178297008a0c8478e40959b9e0fdc04a86650162266455483e312ba1e745568c5306460c2c48f87d712f10fde04a8665016226641fb84f70ae215944cf891f20f2170c4ca8aa9255513de04a80b1132e13dc2b4899b119a26849178dce919b267c00d89ab016250fc4cc44f7923e265c29a84f68f172ddc62c44f78b8626540588999012a1994554895d015a0fdc27b8bfd07ce2684735860f134625e2058c0b12512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c71c83f314c628dc31986e108a21134391871d082a31ac86d8d4d036a0b9417b81f5131638dc0c3836d178d01466d8939b00721f1c88a865f1c7219ac3368a630f4618cc37285eb10f224246118a0b12a627546358553007a0fcc35386a5103213d4256859900a139166d883530f8e38f63f2859c8e4336c49cd91150cbe19ac33682931c7a36c488a865f0cda1f1c3904e3d86a64ec26d8ca630f3e36c271ac58f1f9538be4ea8f73139938a634f8c6a9c23308c5058e07943227ec702cd2d131908c64ea89d31286273c1188def12c1380e4a58a1714263be44b44def8bd632a26e9c967123634b44ad4db19b6228f45218a8d0cbe38e42f5869f0cd6276c33689590092298c2ce91f713de37bc6e989389bdf15bc5598a7526b5374e521895901f61ff44e2830b26b62bd657a824f073e11ea6d8ca3d14862a3432f8e390bd61a7c33589db0cda256453187a30c6616748fb89ef1b62368c50085cd0a7e32a472e8a5325f536c64ac935b0ac2276c2668959181224e47ce803d0ab239fa531cd190ff34c446f28a630cbe42243368db10dc21fe45078a29148250544ab89d9230647dc4f68dcf9b8a24dc50e895714523d844ba8b090ac227fc6e78d2d13211fe6531866d0ff22eee4a987f112951fe6531865f0ff217ac75347f99b621fe45dd89d48ff3379484d8a630cbe42246d887f918461fc44958dc526c51fe6370865f0cda18cc6e987f91bd71fc45014dcf862e373a3fcc65f0ff214d42ac8b091bd3284c6cecf6112d11fe632f866d0c661fc450987f91ec225a45848d9d13e615844f08a611fd9367618b85b701f6144c2738a71130a2c943208d9c8ff303ec3d582970faa0dfc1d083a3074a261417282890ff2377e78989f28ff3002c3ea9005086e03cc3fc4dd38dc228945058a1923ee15644f48dd3234225c26e9ca1901f62c2418b856113f616e42738a71131a373e1d08b250c821f546cec1631cda48a2668d307147532be3f8895694eb0c7453a4a8da46628d2531cd9d222a36c46118a371486275451787a9141628642ac8a63151a1a246f286e115660e843ea85b7040e149479591fc951b44545318a4306a61b8433c8de515660c2c1d087d5059a058c29280e500fe302a531c98d1bca28bc6d889d5222a290c50c8d970f52282c2c98a370be218cc3d5829714c6254c33c9089144a31ac4f48cd1195e2a32531d11514861eac14b83bb145e1e0451b85f10dd61bb44ea8c231186365c01e81bf05ca42ec4fd8dcf14c61aac580838d22c607e26e7c0390ed21584584897094c7275488a8a430f560a5c51b8a2f0be242ec4fd87811432365c3d48a0b0b26296427089e90ac22c245314db18cd619dc3419115192e42246d88a25146e290c7428953145e373c4c68de50f560a5c6068971161215ac2b291fd1c9e32526e7cdb10cd64454521868306a61b846f28db995660c2c1d085650faa302c166807f039d36c63358d9d9b2e29fe3f88a7e9b2f28cc52086e314750e9e32f83a69b03197c3054d7f8f6a41246bed345236135a63378b6e849f0db412782a89acf196c6b2c2fd0f1d35862b0865f0cee3d52443c2ad0352221c15548a58b7216fc452446d880e19dc2b5846c9aa7107c2a38b3a9a9b1b843918db10c6133ae6a6837390ae0dcc6754d4d9a421b5466fc0c506ea337a690cd211a2a350e30882a70f8934862878d158812299c3e24ceb90ae06a41578857035216b436a85070c2123ce03186d311e5116e722856701ce116c2954cbf999a5262658c95f0fce25c2629c01b236109f6505827d1845309e61280812255103677b921d081a1432600c8c5052d2a0654089f897f31d6c8c4828113152fc64ec8d81126d2fae2738d808ff31f447b641ff8cbe1bf43fc8dd103fe42f43074b75a482246c172895a964f24ec4a28bb512312c764b089c7176a248a564c9e7126225bc8bd89508147165c0514a69a896304403746238c460b2a531d4170f7926963dc88b0919b06fc66345c7923e171c55b8ab31fa24d1431986650ac2325c4cd9197119a253c4a88943128e20ac4ac48cd8b8e247c55b9345156615844cd88cd2449266e332830b193e0e849ea82cb181607743ea80f50e623d2a466c91f156e199455985610c663f444cd88cd234225da466c91f156e19942e38fd1268a0c2c64f8ab30a6a15844cd8a3513b6280420f8c970f6a268c1cb839f114223341568f05036a2a6c0b080f500e9268e5008a3506163bc45758c0b03ba05fc0678d431e1648842e6499b9f1a40f47e386e91e51247e3dc89871316266c48f499d882a2c9a4cdc99b0cca2ba46df8aa9127a25f44ad86532341266e4c4899b0c7218ec4be893d0ad64c6a4cdc9890bd6266c49e867f07c62174706856b0dc232fa4cdc989130a3f444be933b0f52260c9668981091630344ad43bd807a0ef249fc7db1309247e4bd87f51309171e7e88dc9130e03ec3dc897d1a220c8c192831d12f624f46a986531df5146e27385c701aa146a47ec31914c5047e05a882f023d23ae1818f0c910715843cc8b1d06223d523dcc18300a6267239ac0d725611cbe6e491370cfe294a351c5971e3113fe5848f5489171584584426f816e047a129c567008609bc5f881731bfe367400540538f6a014c27f40958a6a1e3a029c7350d4602546b3869d0f6a060c3ed8d7d0f52) (q (ReplayFast.packedGroup 6 0x1b0e3d0909a8b3b10544ac8b590ac22c4c6b943f193262804a3483f089772f1477043f1a5222802169c3f1142905f618d8d028047008c0be909a84630f9c6bc417d846205f451a87a3143e12ec50085cd1b460b4c76d89da85a714f488141178cee101c57181171f0505f651e8231146a1e8c50f89ef148624e40be89590b3a0b4c87e459d94861e8c49c817d008a256450f8d7713b615ac2ce89771612440a2ceca4312b228f42368c17145505f6883911f13b628042e6817c85a728d45a88ab314a2264a118c7a3142227bc51e82310cda197c51582d321fd12b618b836d07a60f6c0ab835102ed0b4e4f78dc51272256450f8a431ec225dc18b8b0915ea2d4469689928463440c3d18ab7226e38343c98a010b9a368c29a92fa804713c4011906f22062aa43ca8977064639ea04bc3e71b01008e278809704621e8c2e8866b004508c651e8097145617ac521869f143e13c401c90d30fe229241698959046247dc4c989db0cd628d42d987a5052d0b4e51e8a43012e28ac34f866d0d064d3c51a4231945617ac521869f12b247dc4ed866b146a47444bb8305220614f457a4097943e13c432f86770ba2434c1e78097046225dc8818e1321ed08c632f86770ba2025c8699045146a00e451e87a5052e16cc4c991030cf20fbc58440b180fe42f2028c0b105a601445008dab0162014491f84ac80a3014436186e515d242d2028c6c304621b94028877314c616744db894b0f562aa455b82971b7e38b44b48b7514ff27845da892a94c712b43f886c28ee71b0c3f984ac8df328144968d2d130d1b0e16980510ee61be43618ab70e451b0e16987730d861be23b9c7a90f46292237cc23101620b4c02886f91556393a37cc6f90f3e1dcc11880b10dca12b41698a3d0b3a368c8838e3912b217ac34f864d195225dc9e488799272150c97d477384621b9416987730f3e27bc91691028df31b8437280b10462264462887830df2374420a87732752145a3b9c56b0ee51be651d80b118a2283c50e86e5046221e4603856b14c6150c49b86f9063a42a2531c99114c60a4c8548d131851298e5318a1c90f3283c4c88a1d13da21e4531c9752792094243cc99105263c848548d13126d1c864f98985247a25a2118c72104621c8e3cf8de48e4308c48814529862221ea118c051016208c425ed26d0f2908c63728ae900a21b9489b80b1095a0b4c37082311ba218ac20a81b50e460b5418583170e421ea425e89f3130a24ac4e68a0309ce351a25ec79f226e12f429447e78c1e05fc6fc44bd862e0c2c370862b036a0eec25e89c91bda343c4b044bd955a14d43708dd1082a13343f384bd128d1f9e370862b036a1f9c49e8d0f12751f9e266841509791c8649c8a01132633b45ff8e5c846312b41698231127224ac3cf85298fe224da118c231095a0b4c294895912961e7c6574231969a014455482308a532d3405886e5095a0144370803d0a521c842ce84cd0ab239fc31447218f522aa455b879312ca259c4b4895b108214d461d4711955225aa294c4ad05a60a4c2948a2b14461e7c3f38a288a530a4c5a684ad05a6380c294879f24b114a614984ad0fe2429c51d40b180a2383437285290e460c8c02880b10e420c8418b82d5095a0b4c388879f0f564de414b8b270fce2b2240cc92d1aa2246a3f3c7f11bd11c8e02887948e43014470686e100a21b94294862b0f2a0c5c5bb471d96ee18aa294c5291bc90ade1c08289056d14a63cf86e100a20b4c3728529162e1c7425689390b3a1c8471c869f0bd6276c9dc8e0d18d627ba390c0c91d0237444ac89db082a3a52294c0510a511c7683f84ac8dcb0b4c2568a8d0dca1e7c6cb46e594fe12b22efcbe318c112b6169805114861e7c52084ad156e4242256c05105a6290c25685df0f3e29044b88c23131a0b6c61187ab052e38345da89e88bbf1e7c3d48a0b1432308c4fd8de5156e3812256c2d3148601443cf8a41155242d2228c78111990b4e3e384ad184601042ef8a410f461144372898d0e3a0b4c4fd80d71e750b4e3e384ad0bbe2904028859d0f461c849cd835322022aa4169472180a2383238ec4ad18461f1c028859d0a9e150c9cd8e0d13f51b963e386c380a24b022efc7c7209116665c682968a3715bc3c944bd8cb235d2256c6e519a212b43f38e36895b1e8c22886e50f8e01443ca8aa90646397425e84ad273638542ce44ad80a22adc3e387930a6a1e5419187a308a238346d189f909ce453a028cdb10f8e12b402885991c6e371428d84bd1845146e6d88a630a361b9401a451b9b62445425680510b3238dc3e3865f1c7219b451b80410bd6146c2b08ab3161239743b68bf88a3736c488a866b275a1f1c531865f0f46114425680510b3238dc33689530b3a156401e8e39146e1bbc37880411186371431989fb0bbe0c2c57a8e5d03260bc40fd851b0d85177e53187a31c2116666d887c70776440a256cdb10f8e12b471e8a36895b36c453187a308a213849cd84e70eb2445433593ad0f8e197c71c866d0c661b9437886ef118621e44848c2312a627ec01e85610b3a12b472e819305e207dc3f48e37156626341ca81b70bbd12b66d88a630f4611443e384e12736139c4fd859d0ac22c24880445194161b9450440519b624e6c3e387211cba01446d891150cda254433589d31c8a24c401e85530f8e) (ReplayFast.packedGroup 6 0xf4c811823e94bb231c43e8a5c8c2709e433a8f4f1a72184c3828ef313c2479c53c4afd8cea3d3a309c67504f2184c69c87450812101c26c4ad986120e845a087d50e0644fa546ca0d0fda280a4e2ca030fe2282a4d1c40924ed22861908d02910b0a4c5ba893d05b6246243cc9b51cd6260a412c7f111f112563348f4e8927125424987bc8f7702347cd8df28ee70a0465c471f8ad633fa372c7a90dca41ba37dc3f9184a1432372c7a90d6b008c50f801b268a27143fa8a488bcb191432d89db1d6a28d22f0c7a920da008c33c906c8b9b1e1482c459d804625641798a468a2b1e1483644cf8a0e140444344cb8f8a355406286d4898f46348b282cc88ff08ec0a48064889b12b4202c36d049e0aa423d807b1fcd0a161ce8ad884fb09f450c40a98152426a0f9c40508e103be41280a98f4619dc01180a90e522adc7ba84b71b4640cc1bb87e5172d02a633b85711bb61ca204bcccb01dd008e04b80230f42426c04bc097015207cc4bb8b150e5107ce00d809703e627145829305195a14d42b58939140227bc5bc8bd883e7006c95d8a488153025c0f9856b160a008c05487a1149102a604b80a912ee07cc2b58b0514860a1491d8a3483e70a140548977012e287c4f785d121a61ca40f98a49089a426a0f9c28512b228ac0548977012e006c23f8a4303e6025c05482850ba2434c50f83cf13de496c87c447f85d60bc44e2853d127107ce51a85e90c76064c4c981bf195207cc38f8f3c889b4c149434285850a314c8818285812e38ec04b853d015225dc04b8a1f12721b0c00d8fd1149227bc72792848153025c054866b1c762aa404b80a90cd6304c04b80a927924bac5008a1f1b46173443c40a9815246c405485e082a710542508d6c8153025c0548565161102a604b80a9260a1b0a054c09712b228d449c80a913260b940df81531402035c50f8543146a393c2e88f0b1b461452054ca01143e24e42a18ce9012e02a457580cf050a407a1f8c2fb256d0a1604b85d11fa21eb401140a9862e0e7c1428e6d01510a1618b82cf1e360bec0a9c56b161102a607a9228812f025c4bb895913b6054c3b9859d01522d6449c8285146a0fc450f8317099651b41598a01083e00f429f8d77089e113452184c707ce006c5468ab71492327c4d185c7073a0e7c35d86fb03ce228426780650a0611fc25544cb8dca276a142c317175e1b0a054c3171272276c50f828501da197c74e8023015215d2142ca01146a0fc47358d77148502a6a3785a8812f276c3b98939143e054c500853f012e00e44f78e4f015a13e41e787a316f1025e4ac8097004628f400d8a49015228ac5ac91a08153025c0118671003602a473591b0815325643b9893905e20a4c0a98a0113b6264c67693d901ae0a0451a8d350579025e14980a90996292435f87731272287c4ed8153140214fc4ac8285148619642668d77012e386a142c95913b61dcc49c803d143e054c500853f15fa19c414244cb8f6a02a4149895913b61dcc49c803d143e054c500853f21362bf433886b7050b378499288c107ce10242268647146a1bdc36d8e16812f025c51a40a993b6054c50089590ee624e45158b5903261e8484d8afd14921db401e8a1f0a7e2ee42278b170d6a287c4ed84cb14920bc401e8a010a7e245444288cf0bca1eec08280a101522024001828505312c5e4ac8b5914561e8484d8b17181a28d258bc95903261dcc49c82f113b600f43328b331dc52bf620a841f188a28d2546cb1315660fc451a47738ee6264c5468afd0d871b0c0114afd80363ecc8d84a8d82a6287c4ed8a010a7e393c546801b236220f49178a350ba2368c5f7483d803620f2546c9ef143e276c5008a8d22051dce39481531b9227bc50f89db14021dcc546d09b245a220e3d18a2b14220f3c78c4773803639ac41e47298bc246c2372ca01146a174463e45998186221a1b1c7290b31042e0858ee082a7054c1b185999c2646c21b1c72902a7054c00d87a10045054e1b189ef12722924372899302a616643d88e7a82a71b942ce897721360c5c5d781528dcb0d8c2ce86e5120a489a372c36316f227bc4ed8939143e1564876897706c62de44f78039143e276c49c85590dca434c27a46e58ba21eb42f680228b3b314c87f436392b2276c49c803d143e15642b0859d06c614bc06786e50f122712372c56115650d8e4ac89db127200f450f8559082a0d8c1f386e5146a191c22646e586c60f9c20a856112b224e45898b1713b50d8e50f83630dca290c01187a11eed1b962b0850d013e16744ac89db127200f450f855909fe52244e2847d15f90d8e2b0850d013e16744ac89db127200f450f855911061b9434484ff138a05bc1b146e593b6256451a86471106105401e8a1f0ab219c4372459d8ac224e44ed859d151a10545bb87731ac62e34338936e971b256451a8647007a287c2ac86e496ef16745a8c56115591dce2ce840908022a3420a89590ac21dcc1f389db12722c5e01e8a1f0ab2290c32c844c951b16742b08a1f13b624e42ac89591faa14bc0b18ef70a1a0f9c5468a430cb23a5a546c5610a5e3f540b18ef70a1a102490e8773a2221e4a2cec5610ee616747ea852f14c7058c77b94b289ff158458984fe8ee71674206c5611faa14bc0b1840c8b3b25645ac893913b600f450f8559082a1674372cdc11485))) (q (ReplayFast.packedGroup 6 0x36344ff40678c1e0f7c542404f9aae27fc628899113da1e0c6f3404d936e4d1450c404b810e243417589110036242402589150fca23e2025c08311ae021c48682eb1222006c484884511ca0c843ca868311d2019c034804d00d6012c02782851752341443685e90f2e14d431982f9223e1e9c4768e2910350be6142890085d7021c486808311ae12bc41288e5268a2422142c0870dca24320fac555015a17da0f8c42f08b505e613c831f1c15056625f839c810f23e43f5879f0fda2442041c8f9010e020c3f0890c81130db483d4087922a021c04181f0810f1e7c48840858ade380460f815902f1020e04189110db623e4041891100361f944844083893212bc472806700d20134035804b009e02245d4808503ea236c041808711d2191c76c890107ce384c27f88d311da02b45aa408780ce01a4026806b0096013c0448ba90cfa4c146568ab711a6490447890310e6a237a041c8db00ce01a4026806b0096013c0448ba90a6a2acc46f82d90f0206fc0419305195a234c5ff88f08107019c034804d00d6012c0278089175214d455988df037e236c16c8087010623a432381f883eb12bc47287b503c64d1c47480490a9e12bc472934718f2019c034804d00d6012c0278089175221b42f4863b095e23944748e71091623b40fa87a70f7247da0fac9150fb623e209ac3051dc904961fc8508811304944888089121a23e43cf87e112290496026804f00ce01a4035804b026a21b4044890d0ca20bac0c3812517ae206a044c04d009e019c034806b009604d443682eb030e020c04280891c821934329890911d22c4c7168dbf0a6a234c4768105015a18bc46d4089809a01ac02780690096019c092881b026a21b4043808903ea18cc332890900a21a7c39341f585aa0134027806700d201ac025813510da07d43268baf121107d61758187010e020c0fa81b505aa1e6429a813503c6020c044862d272e105422788e9180e2fdc46982f105ca0bdc46d88df050a239209ac2eb030e102c47482f9121a04d448486590846390209ac2f9026a2432211c2d51f4904d600d813512210be62118909081623a432d82eb030e390432e82eb05e60b9c17c82fd11b6237c47288d3035235148cf870116da1b2c39d440b88160bac29d86571b121bf435a89148d87483c0d546b58e0e243232bc01b1ba223e435a89108a7719840c381e3121214ec4868dd10c5a096c52a8ab710b914ee48486610cae021c041862d036a07d2205c1e3085a10bc20589090d861fec29d890c8ff723b44788085011202a43e394a711f2163c2dc85370bcd1b0e3618dbf12191b0e2058909085a14ee17581870cae021c0418e4103ea0b5417382f9036a237c472839d0595102e214866105d6078c29d890d003603b447c89111b7e1ad431587e702fe1824205941b03551ad637e87db122914ee29d8be50d8514ee21788f1082a23b435a853b12211fae48a87078fc223e229dc53b00121e8c3cf88f5225a2452175c6e5121a1b0c17588db0dca2434211890905e60134035804f00d2012c0338e9110da064c3288e408dcb23e409a8911003624243f286db8f3e245209ac4af11ca20944848cd9104a24243328083010a022447c87db122a529c37e8593156e237c3c98baf0a6a0c8c2f388d31a5a16dc08188f113322d0409a42eb85d624343178909104a2444566885c8c5f006c3328aa90c5e2442175c6c30dca027c36d8083010a1c1c17588e506da0aa418a810511a51c1e16a82f905520db447246db85d6239436d88f88dcb1ad448882af06da2394175c7fb11f104963d0883b05d6049236dc54d0aae156c2a088ed11d21b9446942eb92220bac317c8e5095f1fd447c42eb955207c635a890c824b1e844888499024a236c035806900ce013c025804d1c3a21b441d81f1036a3b8a0f8c193010e020c0f881f505d60bcc178865311ca2434469930511d1049641d81e300d601a4033804f00960134460812510da06bc0d9817f00c608f425789090dee1b6c31744af8f42244441d808701121ab432684af0c5504960f188c1107604943838e9312111c1e0f188c1024a1e84488883b0fd624343f3862b0e0e1f6401141258f42244441d8609024a12664128908824b1bdc3d6869b0932049470b485d91ca21163fe88f890771e8441d483d8fca008a41dc91111f21b0c48686650fe22422372caa711e11b0e48886b58fda23e22a7c8f90a96156429f88ed11a6527447844af8dc21c9a211c7f711f1103e5058a9313f50f3e5078a9313fd06e62f981b9107212bc211402380461b0c42283cf146a008c41d910713b61b94a3343cf8d6a290c50f8023079e447c7bb43cf8d86287c01189ef081e28441e7854f0eae28ac41d91071e32276a41dc6b52089153e49c854f13de1b0c50f8023081e3e122a7ca1f13de153c01c86c3004625dc7218aff02fa174491390d3079e13d2099c32501863c3478081330a1a46b4a4d46c38e521b0c57480228d8720f42b5856f008e008c39483210d8609e441d885d04b639ba41ec023107a441c6bf8a48907b008c3948cf7110615a43948a2b107a28044ed89ef143e008c5218ae9186228d2441c72913b627bc50f802316b233dc4414b59808e008c39483211a0a008c599d09b03630c8413c867f1076331410c817f036115762ae8d66962f1d0413c8954962b) (q (ReplayFast.packedGroup 6 0xebc9158acf0e5218540d087a70332061c0c043af959e1ca43cf8de50f4e18540bf81a10332061c6098b0d0cfa115c07a8561075d115e30a856f075f00e499b8181275644ea07aca9b1de20ebc07a4411930a25ec3fe87f5131a006c4c843f78fea25021abc987127a47dc4be4343942a3fec51842b790b626a212fc7950f2e1594344418182221fd44a58a13142e49fc50a4111937626e44a0927f137904261fb8343056e00a43c2811102123f641ab81810f0a40ac80c8ba7283e12bc0df8fb70ace00246b8920b05122e9c25781bf00122f12090c1bf1465042618a82a90212018c08880290f0a04840d681819e8240aa090c3f7022206040bf81210f0a416444e825f04d71e14815412187ee04442b3878508ba14ac7a9842b00162d04815410987ee048422e8315021222741d1841102ea019413583d2882322741d1831507a9082660e81ac8213159c55383150a563d4ca19852d0856479400592b51682104426d847102120aaa090c3f70ace00a418a8785024205d40b9806508ba1304295845708560822260c17500ca0c5444e826b07460f4a22ec1110b99115e260842f08ae391c343412187ee159c18a84e908561174090812301ce02fc005806504d60f6a274c11107ee159c18a878520b240ac2958eef113913062b38531020e0aaa088c7a306da0fdc2b38aa7062a1e7c28c84e90556467c36784d70f8a129408884c1211e2084234c165185d04462b381730222041c234852d0856177228cc79f01790fde1fb879f081502d605a82aa889f277c2dc89e088170adc20580290f0a113c81584f78ce600ba257c44b12ad113e01c87851496507c3c784411f6a112e3f6894a881715b4061905f1fb2100c28643f787ee1e8c2e643f786861e1405e83f71496102c82c802912b213a48cf8f4102b628aa205c785149600a42e684e90fc2252c8cf8f4102b6284a1fbc3150f0a030ca3e42b7856e0b9c1a1c98505af1dc43f0879f13250ade0148aee84730f6c11c92f084cf06a4267861084132d0400541eb8cba1cea063cb870cba203493b87c504ee215a018cd450e023fd2017cf41265e467a015c02f119e00ac25788c6805f22cc015853b118d00b6337842f0ace265a015c02b113e07ac45d8209114619ac459802d0f522aa445788931b7e229c70a93a7111500b606388ab1166233c2df877b006200b464288a6805b07ac45d82091b7e228a015c2091146031c45581eb117600bc0168267112e1e0c459802b11164f24449828105ae0af2015c02b005a05bc17085430205099e13388a703d622ec10488a3018e22ac015802d116614dc15b88932792222c3c4944b111d0ade13388a70412228c0f588bb005a218c27b888a84cf07ac45d8209114619ac06388ab005600b47e98529111e222c45985430f11082606388ab005a00c4459853f0412233c3d488af09ce102c28c4209818e22ac459853f005a00c464540c783d622ec0158031041222dc71d88a3018e222c1a1888f0ca6099c15b88a684cf0fdc44f80c711160d0c44782f703d622ec71d88a3041222dc329802f00561584589826686870fdc063888b03d622ec71d88a3005600b4a25866d2746224c70683431f32229a1fbc1eb11762ba40f588bb1c76228c10488b7005600c4447865307ee14d42b08e5b114d0fde0f588bb1c76228c10488b70ca6031c4458b0911260bc476140c783d622ec71d88a3041222dc06385691812225c4498831111e0b643298ec2856f154c72d42099166082415b830b113e07ac45d80c711160fdc447865f100e228c015802d0ab21e2215bc1eb11760adc465801b0192230c44788b31c762ab445185350cb23a0a15bc89704120b5415b88930896233c3be88988897225c15b820903d622ec32f844b0dfa383438e444b91661fc446142b784120b54017802d062e227c22588cf0f560adc44d444b84120c5c44f82d5005e00b4313420983d63e9445d41eb83d622ac2a782090f02225c72588b31116112c7ba935d1146223c2ac8647089e1e543388e831185113e2a781eb1156112c7ba88a304121e0444b935d111e22cc725888b0ab200ac016830b089d112e2a782090f02225c45b844b111e18ec30f82d5060a3b0c449461f8a9e08243bc88cf11661ea445781eb11562b843cb88a70aca163c78c88a28897153c10488b303d622ac3c088971c9600c47a6830f26b2230c5708af71146133422588a68413153c0f588ab0412187c45b86390c76228c9a9888e8c3f07ac455854f041218cc70688a7005600b47ba87950f26228c16a85350ad2191c445888f1dd63b2c449420983d622ac2a7802f006246fc2f885e9117e22dc55f861f0dc21e9c46786e7118619c46f0873d0f2a1e4c10486af18f23dd4706860b0c1a4344460869a8c5f30241828ae100e1155618483a11be5153e46384af119e22cc29dc79f0fda232a290c5d3236912be3f088b289330c4c560845b8cea069c1b584e484cf099c461444f8f12227a211ce69034a215a0f5c1eb115e139c3bf802d00621484205c5b9116507ae3bf802d00621ea4467840b118e22cc2a081ea88171ea446788b30b7e1dfc01680310a3e14fc2a188a311161ca498287a311861f6446542f98cce2d72175c2d312d10a165208971110a1242098c1310139021e3408f4e8107282c00d8a0c80d74b4c259874280d3) (ReplayFast.packedGroup 6 0x3ac43ff88af18e2069c0018935131e18cc01c8047119631246778409138200ec4fe88cf118e436478a89a8919f42d43ff403b98e200e43198cef216a00e46248401081251640d388c715e24cbc27286b716164364113800b0076025a465c8af0ffe31c43198fc90626442a463c039018a1392457c8af1dd61ffc4578cf70ed2313a461c74d173522de4b488b712c922be3ff87690c6600e4a5d85350ac215bc45d88ae917f1f6c01148bb8e962aa455b896912ca246c4ad88b7908229c2457c039297615ac3ff8769216a22bc3fa8969129603b443948b3925e281c6968988915f26bc4af89410c8e03b44dd487390e62732455c9c90c8e27da058c0390c16183420081a11baa01bc0588a54914f27344a58659143121ce3238a1489d300e46b184e88fff18cc0018a450f26000c52287ff146600e42b585610ade27644ff91b7126e191c31f895714823d3467189908fff000c52280390ffe42dc51494bb0ad62764329864b12ae52d474247ff8006291431988730006291455680390ad615843ff8c4a914b27fc3a5926a8fff4d148d881ff975e1bf40ff944309661ffa439c87312ea18cc01c874b12ae2ab429a856b0ac215bc4ec92a70cb21f9c52084010a0a22946e886fd20aa229c0eb8b8e914f3a249ba8e6b19c22e02452c0390ad615bc49b8561087201fc45281db1cd633ea452c1b513fe075c6878990911b0b1c04e488b80be511411a84e490e718cc01c80ed148220544ab865913b215ac44b4815834e390c18d8c490a0a0ab23c6c8150c3d145606183030ac6221a26ec9d9143a155c2be89ff18a2449c62b84878dfa1054a2143018cea0ac61808f68824330cc83e40038eba1d7c26e8a290f0a0a9401c902b20b2417400182ff11c6366c36c81210186327c6a586c50cba07740d082b1090d048601c82ff1b361b6447190571eae3fcc4398fd90a1e2e1c250911b03b9000e3c284dd20ba40ac3c6875d1116276450e85570ebe28a415285150afa11cc01c80030242068482180610563018c4354121a0ba416481589d9054a00e43a5812113fe314415888730a1e16d45c38bef146521ce4398038856327fc4c8905d20b240ac4ec82a50e96018402f82b102ce410c8cf8609126e026c7848a3282cf017c03080390a1a467c2bc4121807226444ec88a500c2229c287850d1f0605040a381211b9a10c4293852323f22d040b3888c82430ac44ab89910e9a1d1c04e80cf0a4a332c29382bd16823f9409048a780c200e420090431b361824303927704e20f2404b85210015229601c88a510e710247ec887300c9229636c80390a1e16d45c384a11466126488d8957113a22946e685331996443c00548a58e922292001c75d09ba26443c2905d20b240ac3c6888b13b228742ab875f14522204152851508e600e43a4809f0186031449b86d9103e026c4ab8a33007a42ec4ff81010f4e033c06980d1147611e423b800300ea3734452c41525a1000e01c817b0342000c3088a8f0c4e14b4121889c90ef0eb443b48a39c1e143a44fc0c52085225e75280389117222c3ae875f09ba28a401c84070f0a0a9428a857d112e143c2868e0f0abe15b482e8c511eae350244bc2a50072031436c902a91171d743af84dd14521e14431c039202e40aa369c88f10c5137644580390da61372447c03906e6223a26ec4dd0ec625a226ec88b113e225a255c03900c216ac77384ab0a1e14242b1860b01023b4c479867509ba360c2598532913f00e4369c6d3113300e41b9889891372c2c3808c770015226644787c4912f1d8c3cf88938fc225da369ca6708121b4c431488f8daa337c01c488b8ebe284c3cf88838fc228aa436ca2b0fbf1f8450945158a2a1e8c3ef85150ec61d7c01c8967140a0dcc68a886380720dcc6a1850e8fbf14543d1875f10c6282c3ef8f8890c71e8c76745158eba1454507485d947225bc16e898a90b71e9482c48458ef2306c167483b99960272412c6ab0d52153a410ca1b13fa40fc2dc87a91419109e20385b7143629142af8bdd1d5614ac6b1850d0a5a41b433d85b5084e283425491410b7a184452381a10f5625cc76989a914ee03a440ecda512aa48244c7481b9996057404e48138fb624aa408d3df015120260018626900f25942738966900b1e8402887cc8dcf1b9c922480199ea2792383c70712c91fee11686e4838306fc01e82e503ee07e40e0822d01451fae2f48c948e6b1a1c2a7471d944a006c514448580da153a052cdd9083e02949ec84850be224c2383c9611e12246a1ded21f12ad012e0258a5c805700ac02583bc80ab012c015805482d7012c0b540a38056012c05143ed8056012c1f640198056012c00c46e58056458a36dc04b0056404235ac02b1b1d007e015804b003d0626025802b03110e46025802b07211a6e0158804800700ac00146878056200232bc02b0096296a313c02b00962072036c04b005601b230fc04b1011154e02588128a9f012c408453b80962efa298c23524ed14a617287d912a514664db88a5136513a636c86c489b71b2c7ec44c1a7fa38244a6445d97ae115e51489ed282a4eac2ff43af92aa289c51c927f146106665078a2913b224dc4f684e12756154c65e418182fe2b3c394818108ae37941d781992545115e02c8ace875f1ca46f28a330333199456d4181959e1ca40cc87ab0f3e)))) (q (q (ReplayFast.packedGroup 6 0xe42b0840d099b19fc3c9440d803602ac01c85611202103420a8b13121229dc00687490e8e2edc474440d80721584297840d14c614aa055c0390ac224f49f88049099a240405544cd8072384c04240ab958200e42b0893d27e2003456d830b1d3e02ac29684e916862d2c7aa83e7230a1334267452d80720c2c2b084730a5a221c06280f102ee04842048509095218440d082a701963734218901d00163bc412683d6815700e41858ae30ac24fc44e68609015628625aac7fd13861da44af4b4b926e1da448d4b4393b21da44b04adb9bca2b063cf801b0072158492b493d8072158449e801b0f3e495a048c16f012124f601c8561127914b62968a9b15d614bc0b28c7294ef261c3b2899094bb4b344c04a5ba05e2642521c74b126e28cc4ec89ff18a23892117c6090e9608bc3b48937146627644ff90551c4908be3a58961108208ba511c74b132f28cc4ec89ff18a22fba4c5c0cb1e3524f658690b68e1701d43858e6c922b40ec7704911894a3b1c206490d9776255a45cc74b0ed2246c45c89649213255c3b2894c920300e447cc56100ad23d601c8749138628cc7e889d9217627fc24584ff1c1a42dc2048401222123c65288a1491cb1d2400688e491db1d9449648e994421d9451948e580a23cf246fd16d0f25236e011874719621da49344195832a235e2b7831d0b3122e642088b8919f294446748d3939616e44e648cf94421db44b648cb86be1f9408b48af984627542ac904e81b3447c00d846d01b2011236ac01b24c5108e33d85ad0daa108a44bc5d31799218e4108bee8fff018ca4b47e3807a06fc172800d03ed1e364b7876d1445024e3c680928f3324ac388c9210ffa308a326c6651bc9192632489c321323a12324ce850eca499a31ec7a9291d182650e876912d11706507876912cd15e603f807b27a514c662590b689d3255c3b4893a899f29043b4897086bf25c43b6871c858325343b6893a856317044fd411794261db44b4403b930e1db44ad400d822e003401d82b10d920612158c03b001a045c0c2863300722cbc306860b08120ac429888568563045c001803b0c660034305879f148e00e420487c5101a469a0c2c79f1689045e006818519ee045a0c2c039007618cc00d800d0e96045c3d18ab71b8a4f7c7068793114e14d43cf80231b461f941bb411780b200ea06cc11708d9003601d8633000600e4006912f003603645558b4c81b303643da871d030a273c31f8a2115d2499a0c2d3510071036601c863300361db44b8864b15562582006c03b000603645a180030076036400689c100064022006c03b01b2000c00687a3141a00e406c836d13fa17140c28d6b147e089e82f8201926a00e41b689fd0e96356c538898f25920bfc06281ed908e1f1442b82770e71061601c80d9030a0c4c014836d01b200e40b3863d0c062cc40ab847a82cf0db40b3418586da289c4eb86530c722554518816780f201dc2d587c4801b000c01d80d9144e18cc01c8185147e059c4eb86530c72255451881ed06da003413c807924ea1f120f6c79f234e44c20b3c03b01b200e40018185144e18cc0f689550c76059c51841ed8076000c01c855f147e07b47738aa314ce1b443e241ed80721e7c2d580790fc5059e630842f02cd061601c80d90c661c6c5b386490c7a31840b3cab102c609b206dc0db0c9a353a06dc9530c7628ba06cc6330072006ca5d856b17aa2d3201dc63300721ffc3b2803b20c642dc06c898701b60c6c571887b10b224b43b290630ed21c440b340dba16e418c06d8765062e26e43fa8a1282cf284c9288d2d00461ea450240db8c6600e43cc856b16962ebc5a640d9a0c642dc3198c1280771ffc31988af18e200ec15887ff115e31c401d8633000611cc4aa80d913ae19643238a3f146200e45c3932f00ca031406d840102ce38640d08ce111361c04a2182010e75059e01c8401170e4cbc03280c50c121adc55a90eb21b2142c2bc889b00f6338411381d70309036e01c8b87265e019406284e90c1e182c28781a11c1e21542bc889b19c210d46e640d9915e1ffc6388633007203640628b2f0db23d4206cc8af00721ffc203803b0a1e218c025cc711c1e3d5c885403b8ffe22bc6388633007200ec058804b0ada225a058c0c30632069c156404b800622bc4eb87ff18e200e401d863312aa19643238a3f14622e1c997804b233e4e0493b8f3f09b1012e01c803b0c66000c45789d712aa196451f87ff18e2191c518932f01622e1c0328049131e182435b848f1d7e28e450689fd08f211dc06c89a922fa0d7c3d582d52346012a06cc03918e23afc4fe80c30a1e051c4c780d90702059c4e040d998e200e4061874d0e8e012c16a81ed023a033c160404b8e9a1d1c15c82bb036e06ec06c80db009502c601c8c7101860ab418a910a8077000c457898f0ffe31c43198039126a00ec4aa88cb13ae19643238a3f14622e1c9978065018a025c15690430655025e6388039170e4cbc03280c50342233c20086090162142c2bc8b0b00de136404b8d9f0e0251c2058c0390342233c2008609170e4cbc03280c5099e0504195809d01622c2c665806f09b2367c38082710e7d233e01c8b87265e019406284e90a1e05042bc8b6300de149c04e48cb800618cc01c874b112e157c29a89fd104229c201dc7ff115e31c43198039034e) (q (ReplayFast.packedGroup 6 0x4a410f821d00a900ee0019009001b02ac3cf800d00724f7c3d0872900361ed401c856b15662c246de935100760d7c3c688cf058102ae01c800d27be15ac85b8b09001a02ac09ac67d1bc902ae0068aab0071003601c80ab0336008c3cf800d0c122d0c85b81351b8a2d2c2ac82950ed20c9c3f884ce864f19c445d42958336008c3cf800d007204d46e28b4b015627fc85b86090f521704521865f156e34b414a41358336008c3cf800d0c1204d45aa84ce845f1ff44e14135826a066c011879f001a42dc5a186090f521704055803900ae19c42b787950d5e0c9c365822f07121da44b292cd12d90e260cd8023026a1e7c00690b70ce200e402b856f0f2a0c9c35786cb045e1ea40558a42845f1bf459c8c771b963fa209ac19b00461e7c00690b70c121ea405580390e96022c09a8f4d052a22e44ff8c5117e104d60cd80230f3e14c4006c19b00461e7c3d480ab00720e242b7800d1dd6331447c8e850fe2512c521400d8336008c3cf80ab045e00344ff885926da43d2006c22f060a0e2429a819b00461e7c3d480ab001a2ebc609867111f224044748a2301231d949668a04801b066c011879f1bca066c011879f01561ea40488c510f4e0144369800d026a4ba492141d9925216e449540918336008c3cf8389007215bc4868091126e24ac3f88c228123066c011879f07121b4c29a940d012228cc6f28135815600e41c4856f045e1904182819b004611cc5548b2511c6076432f86251fb20ff491440918336008c3cf83890da614d4a06822f060a490c0488fa511f102463b2803d045e0c141c48535001a1fc4512865f156e04d44df818701211b4e4e689d90a0b1fc44ea422f80720e242b785350336008c3d4874b0a0a08bc4be892311a629c2117c5050336008c1178aa9071214d43cf80ab0da6213c53b865f281a2622369c505045e0c5c01c83890ade14d40cd80230f3e1ea4055874b0da623e44768f0911d22ebc74287f118a229c2369c19b00462aa401c83890ade1e9c3cf87a9015600343a48c790cbe01445218a5f248514160cd8023045e2aa43d3879f0156260442c894718f2197c47289f6845f00e41c4856f0336008c3cf87a90156523c1178fcf045e14141c4422f8156066c0118039071215bc3cf87a9045e1d249f180ed1bc91416055819b00461eac01c856f0f3e1ea4a4787f527dd0e260cd80230f3e02ac01c8b0d02662c243d488df045f23e442c89010a7e523c3b28db71d81066e05584730072066c117830507124e8c282865f1b9219046a4807502c218948c783e48c93055416645058336304c11741d98c824e8ca44830508e600e4889907b0a0a01d41f28161086607648dc901d00163f9c0aa83d08713066c1178c1301561d2c1c486490ce2216447c88e90b7e3b6c48046498f8e426c1c4c19b007237243e3819b045e1ca4105c01b060a0224256820b15e908be0cd80ab001a08bc32487a10f461b4c3ab8389124627244e689d31396274418585431782218454147578da6192400d87a3045e066c3e380ab0e96368c1c48ab30a6a413c3f2892b13e6389450a46d38336192400d87b50f8e232c32f8ab70e5119260cd90b70f8e24141c4c7c70e5108be01c8dc903371f1c01c822f0336006c6e29102833708bc01c819b026715bc0998a528337066c14a422f81560e244f983890e8e19243ab822f00361e843d286d300a20a5c4e5838f1a3908be11786488eaf19243d1822e8da71d1c00d87a10f461e940288297071e1b4c68e89288da7230c3d28297071e1b4c54e89688da7006c3d186d3095a0c5c5668aa904161012369c5470e963cbc4da4649930a0e261c486490fb62642324c01b26810e261c4822f0b7e1d1c274c01b081b1e843d2805118ea0a5a1c4c0ab071227fc00d930c871302ac4c087b5045f066c3e3822f0eca1f6c84d872918f2284a117c7c7213628743948cc50fd22aa44ab866511e9066e0cd8b4b16861f1c055822f13fe151c452422f83362d2c5a180ab0e961da44b28547116d066e85b819b0cbe1f1c05580390e9a1d1c2b78757226e21ec95382d5036a08bc3b48389057108be85b80390336197c2b7875701564a9c0da913710f60b543e3874d0e8e308415c419ba16e1f1c01c91810ce2066c89b8728833708bc055c0390ac2103444388db033602ac5a58b430c923d541f384e88d8f375c01144e989d200f4267800d0c121564563464989d22d2c01e90b7099e00e42b0800d0cbe451c36384150c1215646e0429593221da44ad40ab8336103401c87b50f3e383401180ab0cbe232a055c79f0046066c46d8887081a02ac01c85611eaa3b840678ae105aa00d43248c2312a6263450c89d5145e25c42ac87e3007a0a5408046498fca2614478894a8337221c05580390ac2192449e87a10f4a1e7c1b9888f0da632840cd865f121124f620680390ac248d2484d1c71dc124064ec8765139d23b6476893691f328743b28a128c9300e4570840d062e23e43cf864891f3103418b910291b700e446d831b15c1236e2068039223e158485b88a11bc9221e01c8561110e447c0458133216d221e055803914a6221c46d90b6910f00e46e280390156294c206888711b71e7c1b148878e8e23e446d88870f561da454348f996a200e2443d2690a5b1eac86f440d881a006c01c80ab270e294c47c90b6881b) (ReplayFast.packedGroup 6 0x1cc0038c15141625245028653139618ec50392e312523f4471d84b70f0a020c59089df170a280a00cc02300321f6c50740198f0a1f9404140078f0a0064041834700321e14041800713be01cc50283210f2a1e843418a09160e272a00cc00716420062003c00727d224a20bec80f0c4d001e9a889cb0602281c003831b198a2b8450589f10686008c0be80731e522812003c073140a0c0450393511396001c1878f4d15c2282c4f88343004605f4794400780e6259c502935113960c0450386391406156407d80190b1a260c1ba8a0b070627c462a83e71d5a0b6c2f18006870b1fd44da430194062ba44da83011d350e0e710890919410d0e5018073140a0f2c1a18321290d006650183830cda281c00c89df26a2272c0398a0506ea282c1c289b506422b844f883cb138a07a4011438586ea3a6a1c1c37514161e54190834686eb006c9a28327864e283a1a1c7851396323c67f417d8f4e014200cc0191252344c4e58343141e01cc50283750ad24c64418817c86eb280c0398a05003224a468989cb07e6152c3b58bc2868700644948d1313961e140418a0300e628142eb8f39140e30c44f84019940600645078785010620f400c81e98f3e283a00cc01912ce37ac6628a0a82fb282c4568a06803302b40398a0500322ff44e540198d062b9c4da844300e628140f188650032280a09dc4151915046609d81a702fa0174023811903d10216477856927e201240428ad480bb069c33c831b042a086412688d100ba2f1c6bd4327936a1fd45014073940601cc4da83270603006c180432780e63c5a180c7f5141d01ce14a8a0307761e9c03988790f3e282c3f88a0e80e7282418089cb19ee25240398a070c8e0a5419381bf0f02259c5548c790f3e1fe46644073860201ca19cc65f15522ab467b87cf1ba2316434283df0fcd0c9e14a87a70602272c67b8949140e191c3c081bf05b20a543e38a090be2334c5808cc90c3a0dfc3708051083e1f5433889f1113a174ca024301852a4f7c6ee8f750cee24a44f88aa912ce1e7c4ef8b2117b50a563c28a0d0046280c3ed87e50106283a039ccf70cbe2aa455b8fa5064624a44c1896700e638344f8822799fa4a9a039ccf70cbe2aa455b8fa505aa0c8c4b38983050224a44ef922f074e2a140c38072844701fc03d80e484432a2c4f5421d8daa0d0a100c14b06ea0aaa063cbe5018d00ee602860c801b29146d0857e8007000c006803b1472066e3d080978f4e416202ac2e51971012e040850e8077003400184b5001a000c01c8a3f0096015406e8003001a00e451f804b00aa02ac518855f007627043a39063225e1e943cf836d154e025c4d48a470f8a2d2442b906904ee263c17f8738815739646308ab10cce1bfca5640978da21efc55140558006003401d89c1012e44bc01c805506da417c51f804b08e602ac0b3819b0b56215c3df827724ee1ce417f8201043e3e742819043033a087210fcdcb0c424b3a10ec3e5043a483c40d8e270e0218c210ec5db19e220ea100c0390b5614047638f9c83370db401c91cd0f8a1b3c42380c52086143ca4081ac8157000c0068055169200ec4e08097225e0db43cf8a470f4a26a451f80390e8e28c405587c5108e03149649069131d02ae2d588570f7e01e413b868b24ed025e02a87a30006020c23a8477001a1e7c52387a5135228fc01d89c1009621f401c874b0e8e1b24063819b14621ba404b880d0f8a286c5a4885704561f342c08390812f1b242398039081212aa02ac003001a275c025803b138228fc348847300720a948318055146212644aa809700c2018c204886b1d7e061c0d0906d126a1f8c4c782ff12f2262c0788dcd086205dc640800a812f003483182a5000600ec4e08039043e000c006803b13820a9401c8fd920be24d451f906300aa12644aa8a3113ae012c348898f0fc6061c82180c50db20194836861104ee2a3c200824100ea088c11087b3112214ac7338f0280ab003483182a50006291401c8b870cba01e47ec932f20be019406290431eae025a025c003001a00ec4e08a3f007227f402580ab04020a9410e8a31170e197403c8fd9265e417c0328fc100a9087e17f8d9b02410876001800d13ae27f43a5868d10c50806001800d0076270402580ab13ae27f451f80390e961e8c3cf8083148e031c518868d0b45031e36480c683370db444c40ab801a000c4fe8a3f20c61e8c3cf8083148e1714001800d225e00e4831836d044d012e006800313fa00ec4e08a3f0072012c831912f0f461e7c041836d148e417c2e282008097000c00689fd0076270451f80390e962f9433986cd1e820a94752919f0a6a24d4410804b23c50156001800d131e24d483182a5148a00e43a589d71e1228c45c3865d012e231c821403b8006003401d89a9001a1eac1dd87a5191900ee001800d147e00ec1c2838107060e1c5238003001a1ea450684770c4e205c3cf9063054a263c50d8055009602ac4eb404b8006003483182a5148a00e43398407165e1b64062804b0a1d0156001800d0072263c180895513fa145402a80dd8ce62f7202ac00d0006286c49a89d71ade00f40b782f70f120374082403b8006003401d8a470f521e7c5068a45068a0152055c00d0f3e418c00187a9141a1d2c3a385b91db614fc51884870a2d0156001800d10fa1d3419c8337024e))) (q (q (ReplayFast.packedGroup 6 0x16e45748235114e27343d38a1714321a844a587d50dc2139c3d582970f6a213c3c1828904e6197c6db88f91c0617ac45a85f9026607646a382e501ae2f5c22282bd03ca1c9a139c1c90b6e1eac14b884f05121e0c10a818d1f8a1ea402985b915d208d44538a190f4e2aa43ca8e0305aa0c8c95381d9036a2e8211ac1c90f52014c2dc85b7042a0634574894b1f8a1eac14b87b51b7e19ac9d392db15522adc0ec896916ea2ed20c6c1c90b6e08543ea87a70f52014c2dc8a1709ce1eac14b87b5142a06344698233109e08d455487950f2625a4191856b03b2113c61c8bda846b19dc47c85b28467496c1858ab71e4e266c16582cd0e2a31720c6c7a70f52014c2dc8a1709ce0eec20f818d109e2acc18585351b8d063620f80530b72063402693f3129508560e487a900a616e43da83a1109e08543a4803911f2182467b93df18f22aa44a589cd0cbe42ec921421583920e84427837f0f4e1ea402985b9142e085450a823311a608d49828fd10cfa113c61c9033155229e45e94235943229444a58d130d062aa439042338f4e285c3d4805309ce107c0c688e11a8e308c9a2894a842b07243d582970742213c144878307460e94005837f0f4e1ea402985b90f6a1c34574894b039608d44e68233042a0b54172865f03b236dc68888b4846b19ac483423380a616e450c8ae9109e1e0c4e688a7042a197c6db8e03116a04cc78981d8842b014c27387950c520c8c20a8d4703b1072e1d183a50016199459c8f95175e4f0c1e48b1883931ed42db88211ea2514c82e9059002e1d743f687a9140607240ec8ad90ee2072c37e8fc513323e544e6806b095e0b9c47b406b84f219a40358628839716dc56c87710f52280c2738b41002e00245d381cb042a0b74173896915de102c24c89cd1b6e085e20f851d056a20e210ac5b71682072c3c74213874a479a0e5cba70c8a072c25786d7001609e48f341cb974e18cca168645167e09e425741c989ce1fb43ae87b503921dc41d087ab1f8a482c5d381cb12d2471417a834b28aa0a6c53284af173a061c13c830714262c5430941cb81f6352c25786451ac907260e482890f56482a0e4c0d705d20024789851d06fe3f1415e878f0c2e2e9a0cdc9cd281e285205bd0d5225d005e3c28017030a1e1400b902a812f1e849cc4017802e1e1410b8d59046a15046ad8a4f149614d404b80b7017a42bc0cd86d90d76284c1098a16833702f4254869d0b1a1d8c02f80c1033630d44cf419b9d461ebc36f40bd8b5a211a05bc217046a150405e91c50f4a1e1405b40bd802e1e1410b8d59046a15045278a4b0a6a02f40cd8a170a1a1d8c1f38407142619440c9908683371e8400b8785042e356411a85411496293c85782f3202e284c6a887af133d02f63c282171ab2005c17982350a82356c5258a4f013e03049f28a1303262b4204bc785042e356400b82f3046a15046ad8a4b149e025c04f80c127ca284c0c98ad1238a1e9405bc7ab20b1025e3c282350a82292c52785350a22101c50980970bd6066c50b4097802e1e1410b8d59046a15045258a4f0a6a14442038a13032619441f387630bfd005e11a85410a6a1e14525894b017a142400b82350a8214d452787851496252c05e8d5b08060194060850a802f14d45278785149608d42a0894b017a39946ad8043039242bc285850907ce0fe405b80971426252c11981cb042a005a0e5c1cb04df3e4c50a421592961e14a4141c98f0a02f456791cd030902f63c28d5b017a0c7c56740bd8f0a356c5278043149614d415780bd10ae019420184a1290611c205ec30d0a6a293c3c28a4b1ab60abc10b8d59046a1504139826f042a072433d906d1426280c3ff84e7017a0be44c240bd86de09cc69280bc85f328542f4876300122fea0e4c04315ca01fc0e481c6842b09cc0318043001219bc6b482151d3226140da850705020b745c1426f861a1e146ad8a4f008614d434082f904de00da17cc2350a820c3452787851ab61a0496b8a1300860be40c38179036a292c10b8d590ec6002450a85e90c6e340450a8a1328e63ba2186c785046a15044db87ef258e42ba17cc68104ea0862157c0c1028e342210bc2350a821e146ad8a4b149e14d410b894b00860c6401482f923a5085e3c28a4b1ab6293c0f182170f0a356c52580c30a6a143411a85410f0a356c5278109136e292c06183e7080e100c509875f0ca21fbc8578a67055e061c2ff85eb06031e8450b42f99cea23f2137c42d09aa11ba11ac9f306b61e7c3f08a00842f14d47808ef50b32030c78685891a9214340a6819d080601920e4c043061a0be4032890b07f208540e4882f04dd085610a8235042d0be620184d108e1020e33386fd05f23fa2039d25b0d1236ca029c29503d22714003ca030036283c1c2805312ce001c4a4808312520bc400d8a0f052a1f1c0398a051aa2334a041ce1300e6281498289cb1b8a277c1f9801b1642280c8b589f080a7006c507829500e628141808a07061e2aa433e89cb010624a46e289df11621e9c0294083852a0c3c554867d13960c04503800701f6020c4f8899b1bb23c244c14083852a0c3c554867d139601cc502801b141e1d94041848b0f4e277c504940b27990c3e00d83268603006c5078a030cca0c3a041ca03000e01cc3c28633182a020c507830112ce0c3e55483848603) (ReplayFast.packedGroup 6 0x4c145c7427b826a4f7c0d1899113fe02a494b893701ae4b520d1c13504f646c41858e6b0346301c054427b8cee09ec15acab7029d09ee09a8a4913fe1dec13d8d1325364ce4934427b932227fc09a893701ae053c50e827b0ad623ea13dcb05114220420a7d1b1026b04d40a787a904f6264460987931b6615942b58937164247d213dc7a900a604d40a78a1d0f2615942b8827a826b053c33586830cfa28cc4ab8a41026a40d44c842658bd23cf209ac14f0cd619f43418677026a0c2c92d825f046736e43d383a1046504d609a814e82d305fc0ee414f943a1ea402989d9029e05a462889ff09ce14fc13282b5143a27640b489ff0a7e1ea402984e718a2053c162912705f32adc37e8b3918ee52642198cfa858b053c3ca82d50f260ad44ab87ab052e1e9c51d8a1d13b205a44ff853f0f5231444c88289058a0c8c2b789c313da0e044708a330dfa3a2a162c1690c790ad63d4805302d227fc2738c51029e19fc7a6879513220c945f842658cca449a0b4c14f04ca1c1444e8703001605a410187ab0fa20a5c15a867f0ce2437472580f115122bac9bc42b5852e053c0b482031466270c3d482b500a509960a78169040628cc4e187a900a61eac14b8265056b38348f087930f2a00e459089ed0a6a15a449b82b512ae0be49d584f4856b0b5427c80ad12ea0c14228899084cb053c0b487ab0f5219c415a87d304ca0ec472582c503332c840cc42b5829e19fc33881690f560a5c4e187d5113a0ad4514895722d20c36725830515d62b8474392b6856b053c33f8169040614b2132c14f0cfe05a41018a330f5621dc915426381e6487491442038cca1bf45d78b0b0c5633349698203293108be37e8b130faa148c59c4169829e05a4519866516262c2c59c86fd23f2148c3ea4169829e384c30a81690ac2383427f8057156624441c14169829e384c49b8a1d0f52014c59089ed09c205a463c8b8512e905a63d48b211c2606620a7c9d9056a08bc514814f0c2a428c0b487a72112098c45889ec84c72b8470683210d1105a615a814f13b224dc3d4805318a2527c4ff414f82d228cc18689d9056a08bc6f28b1b126e2ba44ab803d143a1ea402985910b2a2904514864b19662204348869f00a2373c386870f06321c9c00589ff04ca098c0a78b7b090905a651987a714760c3450e89d9056a24dc2ac822f196629043d4805321462ba4187870d0e1e47e418c8c5113fe179c696816913220c2c61b83279d920f5218cc70f1c1a22743108fd4861f28cc57487a91b9e014a186c9d9056a08bc50e89370ab21ea401c8b211d5e27b215ac9d9143a1ea415a89c31b8a0c8c01c8b2113da152c1868a331f4a3aba186c7a900a60ad44e18dc513da13844ec8a1d0a9618547098996845f08bc85142b5943a1ff4520422f926e290417c895713b228743d48053045e25d4554830d0f560c5c5848a33052e35dc4ff87a715c20fbc51d803913da264427085b2845f28744ec89370ab20be44ab8a410cb232cc149822f146635dc4ff82b51c1a11246b0422f943a1ea4029822f1c2a27b2117c2f912ae2764520865919660c3432f8a1d16a227fc953853f0fce0f9c1178e1b126d08be50e8a411b8a08ba186c0ed1482197c55490a085f319e417c9367126e0c344f687a9143a014c7758e1512e90be63d48053061a27b427089d9143a152c62882f9224d0c363d48053061a27fc2738c51143a276433c88d9126e156489382f9061b19e470642f98cf207fc62542b5943a1ea40298b21001e27b2158ce0712650abe00a84331ef909ce36592b2846b01947ec814b055508561588a1883cb2afc30641d9868a0b7a08cc1a70cda2b0c468860f102a119408c41cb80da20920e4c7b5117218220cdc5bf0b72008c3d4805282671eac6d1410d8f6a16dc0e4810d0a3242d48d887f50fe61e9c3d487ab140627cc50b813325461dfc0cd86330cfa19fc33889cd0092252c6db89a527ce113c53a802b25b9066e3fa87b5236216dc85a87a7142e04cc951877f0f52280c14b87f30f2a0b540cd81cb1e9a36cc4a592dd18ce3f444e688730055072e2d0832527dd066e3fa877f17aa304c4a588cd082104ce3da91b1216a1bf43328baf0faa0b5431581b5058610443c19400821b07241dd810d208e008c3ed804d0f6a07240868da32136008c3ed8133155241c40cd83bd039636fc98287b11a4e24ac14b91c524de2d6a0e5c1c90266072c55b884e8397072408680230fb61ed41de8da3213604cc554907103360b640e587b1245e398414b41cb839204340118133155241c43ed89f30f9644dc91e419b93e628542e891371fa24d1455b892b139a0ef49ec884e8267072408680230fb61f243da909b0cca19f4338819a821b07243da85b70f521eac3d3813313e643d4a48818d13ee4d144a381cb0faa1b840ec86710e6236dc42c810d181a1ef44208341062e0f4a0ecc7a713f227dc2f8829715522adc3ca896513020b5419187690696249c3de8bb51e7a1a743dc89dd165e22aa0e5c1c9026643d42db818d268a1eac1bf83a103961e5416a8a6c839704cc2db81c921ea06344fb9345128e0e844c087ab166a0dfc3d389f90be21ea433e8671139236dc08691f713ba371402a8926831b072c7e24133839216dc10a87d5031a04cc1858623156d04ce10a85b7031a3f140e487a900a6)) (q (ReplayFast.packedGroup 6 0x19f4982892b14e22adc4c24007809e001c70981990046060c278805b139a355c4f9810d02321dec3328f5d1bcd06663d3805a8307016c50c87d90905053e3da918680b7013c003832300b638ac003804f00b609ec8244119856a285202dc05b142e284c2f5818309e229846ab89cd0ece04643e08c7b1295046627887671872433202dc0071c26013a003c7b500b6001c8c38052800f016c50c800712d2013c3b384f109c21f6450f8b0915521eac2ba82970f4e285c9b1865f029e28542d9898480b7013c0038969062e13c463c8baf0ba2014c61c84e11905001e495804f0232066400387b1052e0d2c79a89851cd6016a0ccc92b015a13c457b8aae82330a4c0cc904880b7011c49589cd0362016a027c7b5136e013c4b48119125646c41768295976a0b7a08cd167143213c496f829d058a046414a42c589e2013c4b4916714324b7c14e89b706aa273415a8a150cca36cc2eb896912962614140868e853b080c2b4931915aa0b1208cd16714321ed408c91b104061e4208cd167143213c496f82030aea015a027c9b7139a13c414e82d101da046432f8a1912962ae4027892b2626019a168c29d2072286496f936d198a0b163d585a0853b13c414e85d1142a014c61c89cd056a13842788c0919050ad64f9810d11510a76278829d207228645d7820316260c742ba429d936e1f740114295821a42c213dd339139a0c8c27887a91c263e946ab84b713e609460868bef142907ee33b8f75155249c20a7c7b50e36053c625894a829f1c6c0a7865f03832adc85a414f939a196427888690e3628542e88a030fe626dc82387a700a2053a0ccc4f115ee1ea450184e109e230e401c8a7a829f33dc4a58f75139a384c49584f115ee165c2708039038213e44c28a79161a0fbc6094135988e2892081c91d12fa38944c4404f982629a200cca21129e4f5c517400f829e04d413d8019020617b44ba804f13da00e40078a29260a24dc71d80ad13fe287482a825112ae44741788f3313220c2c14e8283267e26aa081c135009e09ec33e8a49020625d455490e8820700644f685d1026a2c8414a84e1009e09ec52483f5260a43a206ac1bf15f60b42034ca6b1089013e027819904f6392c08180d5003227b44ec8135149227fc034877b0a7222a46f38a33082a31120ccc0d50032003c0cc410393b200644f681fb13fe14e409a80d5020507ee0fd895701aa003c00c8199026a4e1c84d41fb809e27640078a2903c6194c0fd8187223a0ad44ff862f001e505400c89ed009e4eac514948921123fb215ac00f282a00644f6813501aa0a54270804f13b228a452485390b4631ac5199489211107ee0078a2913b2194c51d80190072117206ac0190ba204d4007804f03f603549bc8311175e426a0fdd3a30ba1035602780190ba2522413d404f8032013c2e882b5026a46c44d3909a809f035415a81350ad2415400c89ff001e28a44ec81fb12ae194c4f6804f11521054519909b0bda199488e8e1706310ad60078a29003227b44c881fb12ae24dc9bd8975026a0ad42e885ed21350ad650e800f1452276400c89ed026a0a545908f1883f7003c09a81fb008e2ccca3f4251858a4d1452041fb81aa276400c89ed026a15a44ff905503f622a451941fb81aa15a400c8535001e27b49d5801921e200644f6803910a62c8427a40d581aa07ec128883112ad09460fd8991001e00644ec8a290ca609440c982b513860c646f286651dc606d418743198072115a187c2d9050204d44288a48856b07ec06a83231d7609ea128c0d5109225d20fdc01913da27640fd854b143907ee00c89ed026a1744081c29509c2003c51489d91642311a06ac135132224dc8d8827b003227b40078a2907c62c244ab937b12e9006600c8fd104f5006600789d903f6006409a80d504f6040c1c191b1044f158427f89110f2507ee06a8991001e28a40818a330bd227fc86080d504f60064a5840d5943a04d452480d50a6a2acc87440d5820628cc09a827b003224dc0078a2923623d345598ab71fa2255c2b0863313b246dc4ff9055007a2ee426480d482c3058491440d5826a2924440895713fe006449b8103146643140078a290a2e0f3c28f84eb01aa14ec7d887ad2171040e0078a29061e255c08186531b7e2762081c27b0cca040c15a8990820709ec332814f155225d40078a2903261db400c893704f619945898fd11c1a14d44ec803d126e27fc06b828105260b94159810303f60a645c58cd480334fa46e48018834712fc167816511fd00666e280190a36003c09a8a490346294c33e8faa8347264409a8a490efa49a200ccdc50c9a146a007c14f001e068c09a801914660c6484d8e6b268a26444ab879506462e8a00ccec51322197c09a8019052a003c4ff81a3143a48bc89b8250803304d484d83251466006418c9137126e003c4ff81a31cd64d145548991044e25d2192c019063244dc00781a3026a426c735934517490c6609a90ca8033174400781a3245d003e0d1827b0ce20c3c00780ed0032053c7358b13074e158454281872719006613d800f0ad22c4a007c27b0ce2287409a8a49001e15a46ed90e6801f04d413d8671143a24dc0a78aa91c1a25d44f685d11642003c00c430f84f604d46be42c5943a04d43f28a4884f704d484d41a39eea09ec9ef90f1034604d482a93a9029e) (ReplayFast.packedGroup 6 0xf43238cc30c1d029e04780070fe225c2047c14f0306023c67b8085009e384c4428f75000e13c49b887a7037a1ea402984e10b3e1d9c12f87ab158a0a5c1a58bb517922c9c58e8ac9123a02bc05393f309ea10642498188811f06f40ec814f009e42d402b86710ad206c414081830f52014c27080070b3e1d9c278875b1c2a108404785f1030e079449841bd810606f400341d98106001c0ec81bda426013c04181830f52014c2708e13037907660a7804f010a060c3c081b11c2633dc4428295123906c604293e1000d053e0d8814f03061ea402984e1000e167c3f88353217d053e0d8804f010602140c1820704be0764656814f1c261e9c9a287b924f61e041ab414f8306013c3d580830362001c2cf87a900a6081c042825f03b232b427084f1029e13143c093870879097e3d58ca6840f1e9c64b41d983061ea402984e10ece1d6a0d8c04f03061ea402984e1000e167c4b587f112e232b47298960809f001c3f881b1009e060c3d48053000e167c1a9825f03b227d44d993051e3227220ecc25f009e0d4c0d88085010604340c187a900a6001c0ec8207259a167c78c8a20840f081c4e893051375081e3d4805309c2081c98289b9165225ea103c7a900a613844e78b2912f907664b692e318dd06c6027800703620b141a9867125524b620d8c04f000e06c43f8808306a619c495492a28363001c02781830f52014c9668007058a0d4c971867125524842027c085021a06c402781b103061ea40298e15000d070637c89f48363020c49780852062060c3b381b10be21e9c49841b18f52014c270891d17f6246a041c207010607640d884f10382043404281830f52014c3d382c523362ebc3d582d5052e2c9c40c84e10ece2ed44ad896504c7397c64a4207838206c4278820715522c2433585748107197c0418aa901da42d2041c65f03b2070408681b1010a060c00384f1040e2ab491787f123361bf46c480831ca9081e0d881c1021a016e042805b000d07660d881c1021a02140038ae900b507060ec81831c762ba40e041d983b2197c14241d9830602140d881d9045e1eac278820715520c5c131870d0e1e188444e800b074a14cc7cb81551fce0f62131c317161238ec14e8263113a17541d1863108f63d0a131c3170faa14cc1d28262853b10dc21a86850dae1f52117c6fd045e0e941d187d31672367c0799004840f001c04287b5040d0a160c181d90f5613c40d88007010a2aa43da8fa50f161bf4103c7f1050907660c18e3b0383080c85a41b19c5a06c40c184f1058a0d4c37e8665045e175c25e87d52776088ca4c41b1810a060c0038e2d0bae07043d586fd0cca269c8618cbe810b02140d88311000e2ebc0e0c7f106a506c604281830e1202140c1800709e206c43da87f51bca52245d782d50f56105a0d8c30b15663f342ba4085840e0c140d882d5030602140ec84f10aea08cc00387b50381081e0c1808503b213c40d8857504661e5433e90b483b306c40c183110ae20a74103834103b226bc1d083d5021e4f52162c7f1000d081e00387f10306001c2cf8767040e0ad63de87a70f710a760d885710a6a0214086800709e20a743f8820723d90a760c187a900a61a8c00342339e4e08ca103c3111c560d4a0d8c2071566060c3d58b0d000e13c43da8f4d19ba06c2042c183000e392c0428ab3056a3d343d58b0d05390ad60428207956642d2042c5651c9602140c182b5058a2adc1d08689040e2da407882051a4a4d2461b42c5a16a0ad60c187ab1c96001c7a682b50ba6175429287d30b9e2bac14e42b583063d343d58e4b010a001c15a8b41075a0c3414e42b5810a15940c18f4d0f56392c00384f103f61c0c788829d060a18bc0b48a9b0303060495b429d89e21ed40d8c47d036107ee43b800b1eb603c40ee8533002a10ea042c1fb1c2602120fdc25f03f6001c15a8cf705390ad6003825f03f6060c1d5829d156e1eac55983ef0fe225c424882f112a50a763f889be84f71fcc611425f8fea001a0fdc183000e13c43da936d0ce239ac3ca8e4b05aa07063d581b18fea105a0ccc961015a248a0c1c8bf000d053e4be8f19130d04663b38e34810711543f340738fe2263202dc7f51f1d013e4b28f3312b5001e3da804f2136013c50c805b000e09ec8b340078f5213c461c805b009e286400381fb22cd016e027800709e21ed402d86830cd63fac08c8083130a37941828b2511c601cc1f84083823213c4003805b0cd6174402984e1009e1a0c0418b09062e097c7eb853516be04348d54119800e016c3358a13142a17a40278683129618cc50c86ad195225a202dc04f1432284c356800709e2016c2e88a15187217a431a8083155225a4654894b1a264c6c4958bdb16bd020e02790b480b7013c003805b0aca2d7c2b8808303822612041c92b021a3cca02dc04f0f6a426c0278a1900b61fcc4db830b0f39016e278805b1872020c08689f3009e286400389850f4e04646ae8e0327924f0208cc0071c86344c93240839c76001a02dc14f009f001c65684f1009e1744029810d13e6001c33e92e30f2a24ac97f8305202625a2027c0070cfa013c29a8792809f13c40278c39000e016c08c8a1f162638b459c8459010633149384119a1ca016e0278053000e19f49828aa914f22aba027c4f109be04344f980070f6a1ea48d893052066))))) (q (q (q (ReplayFast.packedGroup 6 0xa140b880e10dfa50646fc9443194a002c062842919c105c63308b2f00961adc36c86c9080e346c14280e11bf20314247850f0f6605040a3836105860ea43808e54828f4ecc11240e18cc22cbc02586d91d4a15b42b584070c1e06840eb8b6b065a39547d6800b073a05c4396884311460f5a025c04b0f3e1984752856b1689012e3308ea50ada0114070856b080e346c3078b2f0096068414e85a90d2e03142878e0f028e0504155809d0c560b1c7138fe107ae0caa070c4070cc22cbc07094130962128a14ec661080e183c0d08d1b165e3dec36e850f2036504c03a404b8cc23a942b684071a36183c59786c11bf20a747bd86dd00950a763308b2f0d2e18aa14ac44720b10a1633086f3080e346c330860f165e07440eb86c11d4a15b4022825f018a01d424b806484bf228c155424786263da2113c5090a16100c05d806483cf09e41e986031e9e055c38041138eba1e3a081c073131e1e7c3b840738226264403981e71326261408187f1131a1e9c48f4221844e0e0a039c0731326079e089893f132101ce081807327be25f2039c113130a1ea44c1810300e6262452d86711c1a2972089c79f0225079600d846c8227261400d94a11319040e0f2897f000e1e7c4c84073930a044c4c6801b1322001c3ed810312fe264c48f86fd00e5044e81689910f3e52844c24103930a1f6c3d3899280e7006c4c8800712fe2614332807301da2c4c6df8dd11caa15843f38c690d0a10443ed818d132501ce0398ae9082101ce4c28103132210449a280728207079c88f81030f4636d2081c1e7223e213c20881e7223e260408983210e3e040a0f3c97f000e079c4bd8991003626343fe898483cf25fc0038991003626241908cf70f2a261c34181e712fa22c43d3935683cf1a0c4be867f131a19e44c38989132607941e5911f1301044e0898dc50821047620f8a7c822700e44bf80071322044c08e89870f2e14d42b8856912fa0fcc3d18699178507964c9897f000e264400d898d0fca261208ec113119225f44bf87971f4a15a44c4884f11522602089c323082103e633f88d881831bf472a8e2703b6088c7e240678f521e7c3d38a451b42019c08983410182418ca1040c180ce1e7c815811303ce2b3c1e187a9148a36843e8839b07420adc4c789a9240a0dfc50681e51462419407c80c1126a01544aa845b0cea3d3c34e824681f300e411040c18ac6166459691ad06f612cc36c8ed080cf1e9c51c879f20561f4456783a1131e0e941d192050eaa17c47478a31055e197472a944306ce2c2c20a84b313ae01ac4fe8b190e76012452a81db1a8e0f341e486d900ce03e449a80c10239044e3d3879f205629143e987d1159e0e6c4d483a1056e263c1d283a3240a0dfc0898a31194a275c035895503ca289c9ff91f713d6097c82f893505ca3c4c4fe8437200a18c407981da84bf25544b9881d1aa107963cf902b0fa22b3c9028ca500d61ea45228da107360e844d483a3055e197472a944301361b645858a550d3a079458c8247018a4562089c7a70f3e40ac3e88acf073626a41d082b7131e0e941bf811304be4ffc14a893515fa0a1214ac79f148a097c3d393ff0f6e2b3c1bf83a5240a0e6c4d483a1131e0adc81581130f021ea43e88a0d14362a2c4f5901713ae4b344fe8563165a105425992d1162d097e56783a1131e1ea43cf8a451b4240ac3e98a1b141a0e6c4d482b7240a0e941bf824704be0c5482f82ab13d6079404f8aaf0a96511c53741138c2a1ea43cf8a451b421e9c34e8247052a097c18a905f05560aa401c89eb013e02fc0c386d9075e13f40899436852b1ea45068da1048e13844f5905f04bf24d412f828580aa255212fc31308f6180a123cc71240d07963d48a0d13fa139c56783a120520e6c0f241e78f5228344fe84e7159e0e8481483c507360adc902870303ce203436791b283cf2b3c3ad9063054a136c0f34207800615fa0f2c0391921076617e8e1e837b0eec00d921483630a041234189863e34f20bec55f1cc9053e00389b1206e3f44088c7b5022246c208cc9b3135e26ec96689b68223001c4d881110ac226cc4d789bb136e1ea49668052822340dc08c894125be015c4dc81930f4e044208cc4cd206d029e7848a20810b4adc8dc40838bd61762009c01323c9016e5ba88851275013e1a98933144a4dec4a940078f6a013c02d80a7000e159491a400780b60214162898d010628bc3c080a7009e060c003826912a64ae40df87a700a2332451b4007858a016c00381830f520464029403f82fa00fa053c05b010a060c003810d0fe21ea402984e113f626341a989330a6e29c202dc04f014e32b4086867d15524b8c02d40a7809e13c4053814f00ae19c4177414f814e021404190310306013c66287a900a6053c64b87b906ae0b7c270876714b1053e3d38182814f060c3d3804f03061eac14b8cc5010602143d4805309c21d9c0538c970f720d5c1448cb51442253c8fb89d0814f013c041800718f2029c90940af851232d2053c671009e31e40c18c0918fe1eac14b8cc5010a1ea402984e1000e167c3b381b1014e061c5f640a7973e0fdc9088647037e07dc01e808f918a2482027c083010a060c3d4805309c2001c2cf8767009e053c047895b12da029c02b8671195a1e5429a856912c20b5448d84f507ce313c67b893b037e) (q (ReplayFast.packedGroup 6 0xacc16c8b951972331c8a592d1025e29440a88dc5083a01b44938827007a3ae201dc785063201cc3d7803b011603cc3d2800f000e0cac05089dd13ee251c7e881bf115629cc04c40a182660cac04587a5001e043400380f3063201cc01d80a1129e25147e88dc51286354c48c40a1833e04cc195808b0f4a003c0868007044a00ec18c903100e60b64052887113ca3f446e289d1125e14fc01e80d704d21ea4011810116763a84050841b05b20a045ca8395036206dc40442699a5a014a052c225063201cc16c832b0f4a003c0038133050200ec04590310f5e06fc05289e711c2271c98291a8814b04cc19580f3063201cc01d808b20621ebc7e88dc504d224c449185f10c8e02943d4882b004509a618c8073037e343c112419f86561e94007800701e60c64039808b00761ebc4f98a15142e27844a585f11fa242ec4e640f3844a067c01d87a5001e053c9a280f2847726cc28c89bb1242527c4d74225833e00ec18c808b00e60df400d800f000e08944d989bb12be1ca44d88cc50f523f445298dd9135e3c24490422581160df400d800f00761ebc11287ab1552008c319867d0fb627cc50a886715ad08961be801b001e001c01d8319011601cc838896d12c61ea46e28fd1100e1c1a0efc11508f5067e1dd81338f561ca2064c8b313ed022e1be801b001e001c064808b0076067c4f2894513c618ec099419f9c1a18cc099c37d0036003c3d58023000e032401d87af063201cc099837d0036003c3d580230fba1ebc064803b063201cc9aa837d195a022c01d8319032b384c1104183801e053600391ee827b099451240f38f56426a064c2ed223e003c06493450f564b7a064c2ed0ac217bc17680bba23e42d4007408b811603cc09e879b019202ea09ec08b00761ebc18c814d00361eac656813c829b0b7c045803b0f5e0c6499880728267279c4f28df1128903ce0798f75011600ec3d783190266006c3d5813d801e008c0c1937e82671e94096c00f000e412a079c08b01920d5204cc7ab0589022e2b08099002a10047318d6301e6235c0458df90ce204cc3d2812c8267018c1968194825b34642da40f38ac20264200850d06321eac3d880f31e06321c2ee40f3813210042b08d630a1a30943d887a51cc600543d7807b076a04b4544815f01e504b603d87b11ac61e9428687af0632243c079c5b50ffe0cb41128611054e0cfa04cc03b063202649ef812d04d2294c09980f300fa058c21d8fd48267158477f412d81324f7c2b0803b063204b47aa8ee1122a03ca096c099025a067c8c887b127be1eac2b0803b0632022c0ef807f00f610ec2ee852a825b04b401d87ab27be1584032840906c63d52096c09900760c643d593df0ac2358c770891506c603ca04cc56101324504285812d0b5a003c3d590d71c1904b604c9141025a15843d294a2825b02648a085610a1a00ec09f8e0c8133158401d8a890a5e12fc9ef843a80770c641878367064a04cc34e814d0476012c32f8d810c1a102420088c100761584168833f0132502409e8b3d0a1502660a68367064a04cc34e823b061e197c30688c10632012c6c0840100760b4419f87a50f6204b404c42d1a28e0ed49d240998ac20264a51403b80764a9c2bc81da847704cc3d7823a829b1ebc099814d04771ee4168414d82661a741928367061e012c32f8d810c1a1024200847f047606ac1ac83650076053465041338f6204cc195c7a50f560caa099c367061e0c9418c838100a6006c0078133061e1eac32f804b063201cc89b8e0d00461f6c1b0c92b06ea2732099c30f063201cc1b0801b0cca003c3d580230efa1ca43ed913716261ec47068133125627cc29a8053070b035c6264381945a2eaa1bec7ab0f4a426a1b0c367061e36fc5a687af064a1e9400783610fe2380a1b0c971146e28946f78952864b1e9400783610f560c5c192437b923234b44a34375821a2fac4f9436795d20d863d287ab23610d5e693800e86ab003c1a3c00725290d0e3ed800e865b12a4411432ba092003a048c8f910b223a40488900829b05341be43198f560b4418c830b065638ac824432b86320c3c15990490f5e171a103c74b040d0c965d79048863343940114311882a347a187c7ab0f4a0c3600782ef800e349a176c7a5001e001c3cd929485bf001c168c7a5001d0b2e14b89a8858b008c52342c388f211d439a412590ae0492157c27504810a7616782fb1e350a561818a6710aa4c72142c55f1d4507a6215800a8277033c09d40539406014c50687e1151a07a45084227993e22720eac2ff0595065e57c82b8824b0494113417187ce30f20a3c27906260f4a07bc2ff073a0f4423d8155237103863dd80e90d622bcc0e28c870a65030600b878e8177001c007404b8cc22cbc02586bf1d4a15ac82c87a70097012c3308b2f080e346c0708f7b11ce065c07b80610dba02ec3d180c1282503de3308ea5080e346c070856b01be40aa070c661165e012c752856b080e1b2430780e108b203dc37e905881ef39540fe874281c3012c33084070c1e2cbca2181d50e56348a060c4b90911012e3308ea50ad6101c3078b2f00961b24060817f05290306070804b0cc22f74752856b0ada101c6fc8b2f0db203142878e0f05560cac0608141091e1adc3648d1b028e322404e87b301ee0e641b040e18cc22cbc02586d9080e) (ReplayFast.packedGroup 6 0x1646e2807300b200ec14b87850192011402e8fd10ad602943d187a103ca2c243cb82d501ae0e3c0de40d780a601cc01d82970512144c7088dd323fe34b448c8f61125902967e880730a26003c05287a900a602be3f882b0814b003c01d82970046123406b85291bad017603980c90f06250c02e892301ae0b94052803b015e0a5a064c059268a0c8438f805d1246035c6208d1900a502be3d486c6814b30fc0294091811627da02cc0590e51017629f80ae80b31e7c6f2819f00ba1ca43328fd11c1a01647a6813080b3006c007805d0cca1ca47068a2d1fa21e9c07c87a900a6164c02c803b076e01cc1c081c903fe024202ec729033e3f44052856100b902960cf8fd10f2619fc088805c81231ee43de405d81f2047408c405980b20c74048801b1ee2003c02e83468123016405280911a260c744648fd68177355c25b89dd1b4e2fba048c05d025a01641a980f900e31e143f281bc80bb016453a93e90091016602c8091019202ec0a880c900ba029403880db137626bc4d889bd137226fc34f88b081b7032468c80f900a6036c2c7904a81b701c4064805d1a3203e49b880532096138471787fd02690326662805880bb016418d8071008e19e495a805c8123016403880a501f21ca466287a900a637947178799047608743fe89fb042a527a047c7a900a5016603880a501f2058408887290f52024406480a500e2016400781610222024403987290f52014c1a3808f011502460a88059001e0584394936d0f72029403880f90f52014c2c9811101220d1c18281b101ea05fc6168bc6815f150c49140719a2e01c400d8fd106a901c602280711bca07943cf80ee80e301c405289bb01f2053c052821c80e302940b7805301b613c405783051e4e01c2057c15102de014c06d84f1007213840528c9700760a5c057807281b7036c918820281b715f406d831b27d62bfc60189250a6a12dc6d38d3081b703e406d8941128a3f443fe895281b701cc0df878100760a5c0a880a504423b344818fd101b601447d84221973e00ec14b8cbb00e5080e07c835500363d244d8419f80360d52047c07301f200ec14b8a4d06f634b40474195a59a022a052c059014a03e400792d91bca06541018728832b38ec00780a525b203e2052c0f9014a0164007800725150296052816f8f521ca20a8c7a70e51029605280ed9b9220da052c0f9014a150c0ca40a58a2603b40a893a3060a52243208c071a92027c3cc80f9033e05bc3fe80a512a62d4c4ea419f81f21e144df903703371f94110415181f2066c039805309ce067c0a8931e833f01cc02984e701f2066c538871081db014c27380f9033603b40cf807314e21e62110c00f037b1e7c162419f8cbe304a0cac92102a21e6207cc0f902c31c8c39440f9833e006c007800713c203e43948fd104060442098c66505f103e64f9801b001e001c4f0803b052e26dc1a2816101f2067c4a582f701f64fbc18291c512d218247bf829b152a284c04f81870ce23acc6f081950c1e4a9c2728401058e075c09882f90f650656007800713c203e44db819f12960bdc01d829702c203ec4f993ef060a25a454a81871efe284c7598195236105860b08728836335243858f1a82c305844f08181800e0262038c07103020a720b0c1b115c21e543cb89f30a6a15ac4e6872300361994128800e81eb2a6c07a816083631ca43cb87a900a6139c27089f30ac227820cfc7290f3e06c40cf800f000e2b844f041b1833e03e407d803b063606c4007911f18cd06c60cf800713c2158426690b4833f27cc0cf8a1501f206c439487a900a6139c04c89f3000e04344f08fd31c4a27320d8c03b052e26dc07c807305c20a2432a8dde833f27cc07c80fb00764e8c9f740f98e521e7c49589b7001e03e40cf8a15000e27842b784e281f324ac007800713c226dc07c827a833f24ac0078615000e278401d8dc90b41065608e89f3142a27344958195021a02620cac547083e1dfc3d48d1f00a5047608e87fd037a28ba08ec11d02a24bda08ec7a900a616e43bf87fd023a27540a8c01b029f1fd400741198f5204640294111822219c400d800f1c1a0d1a088c01b001e001c94a801b001e144c01d872925462b840458073060a313c9f3811082670b547b58072814b308c17b89528117022c099814f0ac205443cb83210f3e252c052895282a31e7c0a8410b8ac2142c710810b070505466f2814f8ac20acc00d80570f26003c0ca867f12821fd44a54133811627cc4a3813300364d1496c800e826727ec4f980f38f3e02963f8800e81171e9c04580998f3e003a045c1e3056600ec04589f3013224ac6e285a0813300ec14b88c501f615844398a17056626dc052805100ae0882045c1bf0f02022c09980fb05ca1fd404c864701e504ce2b081e3056604cc0a89293032a053c4908a5312bd05460998057184629446c28dc5137904ce01d8c00813315840df878100760a5c07d82e50fea0284079803d013226f4584858712dd03ce2b0803b052e0a244d78b0909763d5204cc099037e029437186eb00da209c75c40a5837e1e04664409980760a5c144838b1971022e0df81e300760a5c3c082b313f22724455808b12ca294c49382e50fea156401e87f109920284807809881430a2406982bc813301b441381bf1d71022e2f881bf03c61e0401d82970512))) (q (q (ReplayFast.packedGroup 6 0x289451b84e705e20a0c8bc800f0f3e01046dd40a9815e02a205dc7a1185502be3c287f1033502a602c802b15d201349cc40a5864e0f6202dc7390f89015e02c856100ae003c559807300561e7c011877d00760a5c1c7804d1626447c3d080510f46014c8f4939c80af013402c802b0ac22c4c01d829700ae1e9c574879705aa1d8475391790fe236749834057805615845899048809b0164015865f0032110c7068ab700e6013467687830f3e0ce4007818d21e9013600c84430056016432f91371c1a3e9416a8ab700e600ec67b92a7036a013402982970f0a200c15f82c506fe1e7c19c800f1f8a02bc1b0404d80b200ac32f8ab719ee00642218e0d254e06d40398fa505aa00ec14b87a9004633b4401402b8032016401587a90f461744011800f009a4d146e2805700b639ac03987db142a2f444f9405b80b200ac2e8804d268a1e8c3d48dc5001e008c01d829720e21f6c1de892b218e284a02bc5d100b2371400c84430ac213fc5708e0d156604fc488810a809b3464015c0570056013402c85350032110c6d7937080af016c015804d12c600e401d829700ae02940078b2106960ad402d804d06ad029600d807113d1015e02d802b009a015c4f280a5001e006c3cf805b009a27a441e802a814b258c00c8059077600ec14b8d270f4e384c67b8ac9124a25143f88647007a0bc44f484c91cd601cc1f08781025e02840fc81f7031e1b9202bc9e50032110c05d404d8f0a0294162879f00b21e1405282c51b8a01340158053001e015c0548073019227dc696892e819301340158785014a0b1402c8dc5001e015c054807300a60064221819480af00ac3f8805300ae490a054c059156e3d344cd40a580a600ac2de804d0032110c052801b0fca27ec27388ae814b0d0c015405796fa0062026c0590ac22acc015804d0046421403980530b7a13a41a1404d8ac2144c00c844300b237145598e0d1eaa01cc1c1891101161e7c02b9243001d00ae02d8019088601643c2802b0a26278450a8561009a0b140458ab300e501362b0805901922acc01d829700e60e3c50a87790ac247144b48019088624ac7aa82db1d1a3b82015c053014a016c00c805913c228544f98a171b8a1dfc20f892b015230643bf801900b20eec026802b129502a650a8019088601641dd88730c7e01344a540a580b6014c00c805913c228544f987a11b8a139c007892b021a389202dc019000e003c00d805b1432285431f80a513e61dfc20f8c190601029600c8007001e006c02d8a19142a18fc4b4805909e200e402984e10886384c57b892b14f2060401187790782284c67b87a112960b4c01e82f106160404430913c80b7001c007879f00461f94003800f003609f201ac0070fca1c7200cc019006a271c00380d7001d013e08a82aa806b00d4027807324b601641858795156619ac2b28232809f029402c80350032013c341866b0cfa036402d879f16123f5c0078535000e043406a405b803200d4052804f0d0602a4159805b0ae22bea06cc5650f2e006401a80a5009e01642b28b090d060b54054c79f007602a4007404fa53a2b7402740a9800e4a32027c7c71c9e013a052c059006a006499c86771eea01643e38e4f156e01cc027c0992066001c08680a4806b006401a804f00ba02a2027ccf700b100d600c80d91e4e016455b804f01b633a42e8802300b219f401a853d1b4603bc07a836f06e23f8407c837f1009044601d82970506326c8e240f980b20c2c1668c6d186d03d602c830b01ea1e843e2823919ca05dc1cf864881eb1ce47f08063107d03be81985d100a6016418582cf019e2a0c588948481b701641858fcc81b3006402780d901b6003c00c82ee81b719ac03980230032016400d87a30a7a070c3c984b71b460ddc3f291ab16c10366027805900ba14f42e88da3004600ec14b8073071e33b43e686e7257903562e89388814b34bc4ee404f809e017600d830c809f016402e8e3b0046421403985650bde2c24699804f0fca25a44a58a130326035450a404f809e25c202ec5651566016201ac00f000e213200cc05900ba036c2b580ef01ea2c2471d80230032003c3ed80a4803301647e88e3b004615ac01d82970f461e8488f80d91566014c0528073210a16f400c9069006903d66df80ef0ad63f448ec80590f422acc2f78a8081df15ac02c8fd100760a5c584879726364f7c16a80ef12ca27ec4a389f51aa2003c7b087a113f103be2b580590f2618cc6df93df26362c2455980731fa21e9c028801901de04f44a940ef8ad601647e88b0926364f7c6df87a7003203bc160894d12a21a7c0b8856b00b24c6c58493df129a2acc0398fd11b8a36fc3d380190f0201443c986331ac614344ce8c2681df15ac02c8ab300e63f44584931b27be36fc3d38019192e01443c986331e79036e02e80591392158406d8ab300e603bc589808b13a103be06d89cd01e6275206dc023139a1f6c007801b273d017602e89cd1b7e15ac02c8fd10f2e0c2c190831727be02943d4805309ce286450a894b1426045c4b482eb03261e84389800e814b01647e8856b0f2e0c2c0398321143228544a58feb14a20c0202ec05d014a01642b58ab2814b029406bc01b0f3e4e8401140c99b8a0162052c0591b8a0324289800f00b201740528ab7133622fa064c059268a0296282800e80bb) (ReplayFast.packedGroup 6 0xa9207ac007205103ce003907281df001c73b40ed800e414206dc0070d1903660038f5081af001c6b740d5800e356a064c007169102ee00385728167001c4aa40af800e286a054c00710f9029e0038576814b001c51c4099800e0ca204bc007131d02460038a3e8117001c5224073800e275a038c00713f901760038a4a80b3001c4f54057800e25ca028c0071269013e0038a30809b001c5134041800e1a2a01dc50b0a1e157c13f403589ce2b7c2a28216801b001c3d4805313fa139c410800c8057001c52280090f52014c2db889d002e31344ff40238166027200ec0072055006e003905c80331c14005400f8ada3a92003c785000e003c3d382c4801f001c3d0801b2301001e00e8059009a008c00e802b289601cc026803b006a006400d804100a60a5c003800f0fe227ec51b8a251d0a324a003c02b000e0074076801b00b20c5c226404d805600740268058803300ac00e80590032013632f8aa8803301640158007006a27cc00e80ed12560064039802395d2013200cc04100a6139c00c8547004629c2026c0410056001c01d801d01da00d400d8059062e1904027820d0f6601d459283a1284e39b40aa80a48083006c68c401d803a285400d8a2f008201c40074041803a006c921403580b200ac24580068047001c02c802b062e2b840868099021a01046d1401d803a006c00c84430046078c30a804d0d12014400780590056001c18b8ae121e9007600d80190886008c0f18615009a1a24028800f003a144c2a3810d006a17847958052806b006400d84430046078c30a804d0d12014400787d90a26043420f801d0a8e191c01a4051800e00ac02c836d06e6132a026c059155200aa01acbb1081e1eb40284023806a007600e80230036308c02c80071b8a1f94495401d8032016401580070f52014c6e28b0912564b3400e4035806a015c02680570036139c837805280af006c02c802b000e0c5c3d480530f3e139c57090f2806b03ec30a80590056001c18b8019088600d402b8aa901162b84039894711c60e84102946d01f1015e01a804d8046006c02c802b000e0c5c570930e806b013401a8022809f0164015820b15510136289879f001e04347128018806b00642a3803480831e8c00740358f8e006c00c909b0f46168c029401b8056006c66280350f52008c02680410779013601a87a9000e006422180230036003c02c802b0e5e204a020c041009a06fc01a87a900560164003803b0916008c14b838f062e2ebc6748724809b010401a87a9000e0064221802300b200ac18b8baf0e5e3314245803b052e24bc4a7917f13ed010601a801b001e01640158c79000e1eb42e3403580b200ac18b8baf006a008c00d800f1f1a0164003802b091600d4011801b001e3f1c01a802300a601640158b090a6a34fc00c403580a601640158317175e001c00c84430e5e33145548c790916266c039804109ce00d4053892c808301640038019088600ac397848b155233144cd8073062e2ebc04840358036003c02c80070032110c015872f09162aa4662899b062e2ebc5848535021a454400d800f0eca01640038019088600ac397848b155233144cd8073062e2ebc01d82970fd6022a003c05900560c5c00c8443009a00d400d8baf001e30242e88007021a12dc8a24035809a0164015831700320d4c0c187a315522c241b68e13096e18cc29a805d00460104027866d006a17642f49244806b0174020802300ae00d2027c0590056060c1b68b09009a0c5c027824e80bb1e7c0c14057809a060c02c802b062e046a026c05900560c5c0268007001e006c256805719ee101202bc04d000e003c3cf804d0046015c01ac0351425015e0158059009a001c0078aa900461e8c02984e10032110c319836d15ee0c5c2ec85eb06021f9400d87a1146d0136020801b001e349c02c802b062e01045d78925003233144a2803d13ca110c554863318f2200438d89e115ee0eec01d82970f4e279c264804d00e60f843c082e51e7a1bb40fb81f923e608b41c686e4809b01640158cc518f20c5c59283f111c501064f0878513d234cc07982c480570064221804100ba016404b8e130f46014c0158ae900ae008c026803900760a5c0888d3309c202a43d0865f1f4a2adc16a8073074e0e3c3be8a8527a205ec0bf8717048602bc2de85c90b962e4c4348a790cae13ec15d83e901a21a6a057c02b0032110c020804d00ae008c02c805d15d2025c70981111a6602a432f8ab700e61df420640a9a57e1f948b08a12812f00ac02c805d15d21e8c02b8023009a010400c8443245e02a470887e5012d02a6015805900ba2ba40268019088601049178ab30aea0d4c057809680bb015c026909a80af02640268041029901360158665008200642218059175e2c4c55b83230aea08bc02e80418056016401d829700ae371402087a90f46008c00787db009a19945d78ab713e604cc495404d9a3201060268041216e3ee400d87a101520d7a020c053005601645748dc500ae013401d82970082006c3328baf156e003c16a807301921e9c3dc80bb12ca201c13140bb80e6014c00c80bb00760a5c1a5807300a60064221837b17660702064c0590056199455b80730036003c6e280570032008c3ed80bb86ea24aa020c04d00560164574805300ae00ec14b80bb015227ec611897112a6)) (q (ReplayFast.packedGroup 6 0x2e1c1f285271e3502e609c80b9104a0f74343417f804e013434e87a505960a0c02b836d0f8a04f604481a9034e068496482ff06da0dcc100823500b63c1c25291410c160a74167865d1fc1009e2fa813d004e04ae3d282ca81f737c4027407b86ba12547ef87c50dfe2652036c4f1015e053c2a5901900e5009e34e80a50bea04f4157830500da009c07d84f10bd604ac03d817f00ae086c0aa81e786da022496482b703ce1f140a582d300c606b47d7808d2391086e0388117175905fe03d817f015e0adc0d7c4e10b1e05ec0cbce1500a105fe2fa80fb00e2045ca26417b9ca63924039407b823a17d407d85eb00f504ae2fa813d014a17ac182806d01f61a741578027023201ee54582b6804f0cbc2fa84f1058a1d4c0b8828300ae009c003815506da3d5c17f80890f8a032415b814b05a6018c3e6837f03aa2cc47d740278bea0b140aa832f02e20a0c02b84f1015e0db47ab82ff01121f140f382b702960b4c0318faf035a0b3c8e480cf011a009c038406d860a17d4157813d014a1a7402c81550f4a0b2c03d82330f8a215c13b806d02e20a0c02b905f05fe016a036c5f5055e055402c813d0d3a0294182807b04661f1442b82770f4a0b2c06482c500da015c82f805b05aa0bfc08e8097071e1f341c782770d3a1b8439e821f032d01b62fa82af027a055434e80a5060a01ec11987c50b1a01643d282cb056e032416286a70d4a02a414c830b0f8a16ac3d282cb01920b1412487a505960d2414987c510ae09dc2c682b701920b142fa806d0f8a215c13b85ab04360cc412081af02fe1f3408b811d0156098493b821f077d01b616580a500da11dc2bf85830ea20ccc3e6406d8152187c2a782cb014a17d41c8833d025604a40368243208205ec35a829b858615fa14cc76d05261a743e2885704ee16ac2c687a505960adc06482c50d4e1a94054830b053602cc0c9829905aa06341e9873906fe0e743e6919d1c02045a14dc2c5049304dc631811d0f9908ce3d282cb056e032416286a70d4a17d405483410f860db402b80b7050608cc377869506760cdc093839084670a0c02c82c50bd609243a884e70f9a01c41c780ab0466025a124c28300b217ac1248117023a02ac119c13700e602cc32981930bfe3b5414f407b8bea04f4157805902aa1e9416582b70192029418282c50bd61a740278119000e01ec1b6880d00ae02dc1418287012e1f341bf83930eb617ac05484e709da13bc038823300e618e414d8fb1036a14ec5b480b280f70b140038119009e1e9416580c90bea02943e285ad10ae16ac13b830f00fa01ec9968b470e323b4426c84610d02119c2868287012e0ac4134808120810c3e3e2885704ee16b402780c9061e0c640bb8bce86330c245c483d2861f1e9416580c9061d0c5e1ce8fee861f0a1c04b430d8ada2c0a185c6ef0de21a4c2c18129024e1212182c5f50f3e04f217bc1710eb5089e5c2805083cb155478882ff044d03ae384879f0f4e0bc417b8fc3060a03ac0f2801d05f31c3417c944281d70bc43d3879f05ee0c147e180eb03cb1ee408d81e500220302075c2f10d3a0bdc7e180eb0f3e0072075c6fd0472510c32e8c7703ae182c997800b07be42f40758453164a4092182c69d011604f413a86fd0472510c32e8c7703ae182c99783df05f210e40058f4100ca02e467042f9897e3f1217bc3a102a90abe05280910d3e013213ac0a50d42024212bc009172108a62f886eb1575069633a827528121cf411481a5055d08a612b8228833f25a402b854d0aae067a178c96900ae1fb43cf897485df1e7c07c42ed8e063c42175c0f5012e2c0416542e380b200e403880af0b1e336a0d1c0e914ae068c6ff425983ae1bca070c08d04b22bca01ac0090069005600a80e0800318ec00041e78cd2079a10fc667043d00be330802e85c315f42da42df8afa1eca16cc57d0bb90b4e2be85b085a315f42d742c78afa1222029c5a500a50b062d38052857f120402942b78f46014a15ac7b100a5099600a843500dd00d631c8034837318ec13240e186060382000c0010371079e18981e6843f018c10f42b380fe3332018c66700610ac6184885e800b158c00240e38ac6038a153c7750f0d0a9633a8f6483b3196c0ec42a18bca0b1214dc7790b85094e3408252852f4b142ce42878f0241a201bc66f006d008601083ec84ff060c00e427d8cde335a13dc77d100509a617f91b884c71dbc14342518dfe3292127c67b25ad08ee8ee808a84731bf472a42338b563b9a117d0af011508b6a1680ae844b507c0264221a86a0b2a10ec771012d085e90582ca842b2e9c027420b86b601c2102c6050595080e88680a483ff118c16241e59f6a022a0f1cd93058907266ca80b283872bbc05941c18e020a820d8c58b00a5067e4b1901712c103f680b84070ada358c36c4023a3ca008a003c00701f9019e00380668337001c2134195800e21720c7c00705c50636003881c816f001c05b4185800e216a0c1c00703090606003882082e3001c15b416f800e0eca0b0c0071d1d05560038ace82a3001ca01414f800e129a0a6c00723e104fe0039436827b001c9ff4135800e473a099c007240904c60039064825b001c8cc411d800e423208dc00720c5046600390aa822f001c8524115800e4162088c0071689042e003913081f7001c85640f9800e) (ReplayFast.packedGroup 6 0x3f40328175002501f60b980e6806f00dc03e81f882f305e4043422983f60b74113c2f1043f25dc10cc7e112d1052610c818d03f60b741788977031e01540a481eb1b31086616a818d00aa052410c818e83d709e40f5421984f208640f5811484331e7c033823f07a61eac811404380861a047d4823d043101560fd8dfd00aa015a0a4c111029202bc3cf80910fe2022a0a4c1fb05ba0bc44bb8da92875004e2b38043043e039c091800b00260524a3c40e781ce087e2b38d36843730d4165401984f23d3c69c801883fb1f844c241fb930a0b5c04b40df86e2037a009ca9f002505e60bc868104f2096c0e386ff006d07e6340827900fe13544ae81c683e705cc38041ef84f232ac0f5c6cf108e20340c441c385e6070a007c67b001d072e0b48610834f197444d413597de01ca075c03d05ca07e2036c2811515015616d8050804f1e7c08e400380da0b1400181a6802b013c2f8800da09a0162001c06d058a1e7c057806d058a023c00180590b1e13840aa80a5004e0054075804d0d3a0034339805504f212647a78d3900ae1c1436b800b23ce089a02ac04d0ce6022c01c804f0be21a7402a81cb026a015c3d5855505960634306834b1a19072e34e804d09ee0152094cf41265e3f7202ac673015e023c02c858f0072053c04784e118c90036052808b00da0b14047800300b2138401c8155004e0054075804f0be2013434e8073001a1a4c09480b30c8e32d452f809700e21eac2aa80550595049e69c8df6801b022c0068127025319d413c860b0e8a127c93b41278f560b2c047804f194604c41d08df500ab072c028889d0f9e327c0f282d5176a015a001c155014a009c00a806d058a03ac047804d015e1a743cf808b0d561aa42c98129000603e424c9017001a008c02887ab059602cc001874b009e023c05482070b0a16dc2dd81270396154c04b86db00a904a60aa8027009a1a740e2806d058a019c0aa8027009a1e7c05280eb009e17c404780150d3a02cc09487ab202e0784079819a83c314840e5889d0baa1f3c88d827103ca13640309023062d066e64c80708253013c05780970262066c3cf808b011e02a434e87ab0596405c03985930251066e033879f011617c42db810d0faa066c370937d00e5072e5a082ed03f5071680b867504f2268c30541298be2191c0df900f0c3608a43498583024e04a40e540239d7e10042b18ebf1e02129417090eb02820684011413580b200e409a40eb804e013403682c50d3a03ac0e2865d1c3208e437e860b288607ac25981e083d7222c39f81fd0d8103ae013804d00da0b1434e829301d60714a2c865d1c3208e437e860b0342389c0ed944305f24edc39f81e188a637da0e2c06d058a069e13a879f0115069632e8c690c1502663f2809081030164057814f0a9601740f8807280db009c02680990102016401c87c7015e1a7408881390cba163c30583e700da336c038406d815e163c270806d09e906165da805082730adc08a4099814a0054040803900b2013c3e3811919460adc076408181da1e9401381550102013c02687c7018e0442040c2b701320554013804d0f8e1a7405181111a421f1440683710812143c30580810cea23ca051c7c702221f1480b880d00e610242848dfb0a6a34fc038409985960554013804d014a1f1c05780a90d3a0dcc42b82c100ae0dbc2de80a300a204e40278119000e04440d2827701661ce480b809900e605ae06b8647007a17c4264861917821f3420c81b502d60dfc7c840a38146013c09cc0c704fd03ee08e81170612303c70081c504a902d633188288147215c1b782c10dd21de405785bd0f8e1f34143811106fe025c13b8e3e802b00540aa40538f560b2a00ac753004e0134057869d00a6028c09682cb02e20a0c02b8015011609d440f8185005e02d40388c3f019e2c9408a40b58aaa0452017c30900b202bc2a5805d00e62bcc0468673005e4ad47cd401582e20b2c141805706120164057836d2592022414a9117013e068405a83ff002a01c402e82b70e9a163c5e940a380a6009c02680a3025a0b2c0b882830612015c78680c31fb2102428740a380a61d64013804d0d3a04b4165817105060c2402b8d9b0b320dcc28a85350ada022c3628071030201cc13a865d17de013a029c05302e21e940c28053012e0a0402b81710f4a022c13a8027009a028c67980b3014a022c05785930d560a0402b828d05161d64054869d0f560b142de80fb0d8a04e414d40fb8c66197407d40a3804e014c04b828b02e201443ac874d009a02bc05280a90d3a01640a787a5011609d4355859f056a028c27a807307ce362a0bfcd3f00e502e626b81f280a705fc029805705060b2c3d5811480a702e40bf808b04ea009c02680a50d3a0a4c17f81e104ce366c3628235034e18cc32e8053058a013c16f8e311f7507861688185811e045205cc17f011609d4013804d030a015c05c836906d604540d3c69d103e0bfc07588e3193e07740b4886b03dd061614182cb025b1eac0c240b982fe022c13a8027009a029417f8f570552068464f80b9034e4504096824b23b60b7c1d083d4825b04847a083ff1e0e398c09680f10a4e07820d3c2ff16462c9416f40b98d3a207c17f80a9056a0b2c148828f017204840d3914100ea09a414e84d30dfe07aa0d3cf4107fe3c1c15f8e63025a)))) (q (q (ReplayFast.packedGroup 6 0x2f63f08a16806700cc05e80df009e025c016807100b2060c0aa818101921b8424a81eb1e660142064c02d0191037e01687a1014a1ba4064c1810f4a047205ec18302aa013405e8137009d02f60aa8307005a01c40c187a1014a09e43748f2900e606043408b2b101a2e2459840338306055401680710f4a0adc16585c50066025c1c780bd009e19a40b38055023a235417540bd805a01c415b85c50f4a0b2c3d08287014900ce0aa81830f4a0b2c3d08161060e00ec02b80b7050600ca01dc15504f20db482f80790d9e016a019c02d03360ada016c183005a055413c80270f3e0464334887f056100b60aa818304f21e7c019802d0d9219d43d08cab016a01f401d8086816b1b24093403b830600cc01686750d92055465582791a722bf40638701016a37dc06f819880671e7c0aa836d0626051c30187a506a2055c42382ab08f6077c014822903f100b60c1879f005a038c01d8033143e0b144bb8a2b127228d42ad8297042100ee0aa827903d6158c18f807d0076068c0aa8563007611a415b87a50f3e438416c81f90a560f6c58f87c31bf500ee0aa83d307b220343e18dfb1d52127c08387411dbe2cda019c03302aa060c071802d04f200ec06487e112d2028e50a89cd1ede24aa01dc0330306038c3d0802d0f3e00ec043869d017a3aac1f387e104de284a01dc055016e035ca03878e806705540c180e30f4a1e7c13c803b03d6158c18f803300fa20341ed8b3102e6068c0fc403b82aa060c07187a1005a001c3cf8279014600ec064c1250d020e7469d8bcc807705540c1879f01c61e84016804f000e028c18380c9009a09e40398639108a03c4076805b07b62cc439c86d1108e050c164803b24fa03f2076c15506e205dc39940e383061e7c0aa80e303d601f40768a1f058a28ac4ed89ef22be52a415b40ed81da33e40aa818301c607ac03e80ed005a06c442582b7016e065a0d8d40722be09d2076c02d0f42038c0aa818303d603b403ec07d02f1065e3f08a1302cb138450a91c517e5038e016879f029e05941628977145624e40718a3482cb059415b408782aa09e43408b2b101a021c38c87c5265a0974a0e4165829e065c67c84e10f4a1f8409fca1312d247144958a7905ea17da076c0b7009a01cc09f8003014a013c31c8d7881c70bd45ce402d82aa060c13c879f0cd200b40558af1161601ac00586e101da038c0b291e681db19a40aa8cd700aa02dc06b80a301da28ac45e89da81db015405b87e101ae06c43c740a38f4a0b1404b80c9014500b60c1866902aa09e4076802d085e2cac40681990e021d0c9fd84d5001506665a38e2302dd065e02b8059032e02ba076c79f055e34ac1578155030609e433482b100aa1e7c05b819903d607bc24a8c9d0dc21c0407691e706fe08643ef87cd041e08da0ccd15f02aa09e433482b10f3e0adc0cc821992ee28ac4ed88dd132506663ef821900aa07f4270828111ba06642fb42af82aa060c13c866905620abc05b805700b2058404b8281057e07ac0f78495193a1c043ad84e101d90afe057805900a20ad670a82b685630c1c3eb804716dd0abe0aa86f70d721252091c54d259502fe18a8175017e048a070c0e102d202320f4c39d098d01f607482af00fa244c0f442af8ace295a092c155060e157c54c8b57024a1bea14fc3e70a1d0a6e4c2892b1e4a27ca14cc309034637d214ad4c115790a3627086bc85170964212427580aa02dc3c7426988822562133c4c10f1d096e02782558be2066a127cc950595092e4bf854d130909265f38b7e8487279c2a68a16848319144a5423d8bd61a9ca5542338af601ca034c6370dd22e7416a806884532bcc18181a2842318dc965420f8aa222f20ffc09f228507ce7c18f591d5106c6509864f1399065649d896d12de317c4ad412580be04920c7c5b90b7a28020c6c64f13b5056635a862682930a04568411d812e1f1c08e80a398ea0b2a019c0af030616ac03087a1108e1f14186836d0066015c001807302b2028c0278137018e02cc0268161016e064c76b40a3856e00cc2d58159061205243cf81170f4a0b2c03088470f8a0db402b82830f42029416285f10336028c05b41598f4200cc05287a505961e7c16282b7012e05640aec233009d05662d58061108e1f141b68055061a01cc3d080030f4a0b2c02b8341018e013405b81590a1e027c621415980c2211c1f3849f1fbe02cc3298bf4806716ac03088470f8a0db4186879f0fc225dc4ed855702b208a40ae8a35018e00cc515415d86da515c4bb41598aae1e7c15b83090292280491b879f026e031c0e18959088228aa0a4ce011be6056460741398cc210bc03740fd841e0844340804681db05cc13c874524ee2224250816502ba06c2073c08f02710156114805700aa0bbc03dc7a70f56000c165879f01160d2c3de808f0b2602ba02ac0550f42045202ac18f031a052413f80e701da015403d811480ab063c0c68055029209fc076849503e607ec0ff822905960e3c0c7818d00aa052413f80ed015e19a408e80e704f212543a2927711121b843808c9d094205940ae91e9036103b60ff80fd01da08a41658229015e022c0ca804f03fe07ec15b82338b7a0a1a0fcc3c721c20ee43e28995211d03f611480fd0f4a022a07ec1ff01db1ed407640e7831a063c13f814902f20152009c681049e) (q (ReplayFast.packedGroup 6 0xec2ab89da80d306544bb403b805a001c0c180210f42055436480250f3e031c01780550fc22564150878e805f252c4c28a17005e287a012c18300421b243d08007005a00940a7805d22be092c0cf82430f3e07c480a80b5129600be62f8a14804b0094065879f005e009401c818300421b2415b802d016a2dfc1f38b9913dd00be3f080258072060c01086c90f4a001c15b8055005a252c4c289e1133e515450a865d0136287c13d8aa5036a2734316842f082a2a4c4f94021800e00843cf802f002e00ec2ab88930ab6220c0c187a518b61e7c02a802d0fc2264c4ac81e31b8626b44ed81930bd602ac51a81b91972009441a803f8dd60e3401f403b805e005c003818300421e943d0879f00aa00b4509894b130a25a450f8a17133e064c62f8a150156375c06b80cf166e10d40f9809f029100be003879f10da0154017879f005a1f84134402f805a00ea010c0210f3e001c02a802d00d2078c01740698fc20082017c977024627ba010c0b7000e01540168a13129626144b489e105020c040c986510bd60a549654007805a05540c18007056e0db496482ff013e018401c802100b202bc2c784e100d21b243e2813d005e13e2034c1550f42000c01680b30112061c0b080bd009a0e748fb807304a2013c31d8a908043060c003815505fe1e7c03080392592027c044836d056e008400b80690d9206a43e2858d046a3d042528b7f01061f845008bd313dd020e4f98a15143e34fc4e640698306055400382b705fe0184010828d002e1e7c964809f0f420db40168069010a130404e87e1145628f44f7808313b502f60aa82ff01120db401681d507a609dc7d7409d9426285c4f08083139902160aa82ff005a199c018825104b20212034c0690fc228044f7858f15a501a600b8a1313e6285c50a8069143d00860c1800702aa0bfc030808906da00b401086c90f8a04f40708d45034d01860aa836d20be366c0f6402182aa060c00387a105fe1e7c04492c906da00b40438c9701c20084022829d01e24adc23d91c9033a2ef4030820104121f1434e845f0e6e1f84515895913de47dc4ed81d308d5021e0aa82ff011200b40f3845f051500860aa8007142600b44a5865100720224070814f1aca24aa003c18302aa008415b8087000e01c404e879f018e0b140278be501b605fa04ec18300420adc04380070d9202745bf83e705c5027604382b70072001c02b87a505960a0c3d0825b0149001e0aa81830042021c02b80af005a02cc05487a1014a0adc3cf82c50b7a0274063804f000e2f9403980c902d6014204ec0870306008415b80570f4a0b2c14187a1014a00cc00a408783060084043809d017a032e1788892817b060c0108087013a005c0aa802d0ec6070c05e879f018e1f844ac9455146902f601681c303060084043809d002e055415b828d017a1e7c3f0895913de4b2c2c78b850cb624e401889da817b0274016879f0169027600b81550d9200b44a5896905e61d8ca2a8a15018e2dfc1f392cb0cb627340188aec810f1e7c04e8893013a060c3cf8155004200b43b181c3017a031c3f08959146a021ca2a40c98ac60a6205ec79f005a00cc05a409d813a25a205ac1c30ec61f844ac8a35202a515204ec15503060084016894b03861d8c04e80c7142a2f94a2a85350532035a04ec155005a252c0e1876300662854a2a85350532053a019c155005a069c748839f01e2339c0d586c31a8a017c6c8816e80431e943cf8033043e02743cf8033005a05540e180211456287c4ac8441010f14d42ad829912710086019802d03861e8404e879f0fc2284c4a58a17133e19440c985eb016a27845ef8d87010e1a9c4e6814f1c92219c50a8abd122e098c2f98020816b284c3d08a170bd600cc016894b0ca2070c15b809d03061e7c0aa84410a6a0a6402280d70156219c50a8fb10c3206d420a82610a5e14ac16c807f09aa130c6af92cf019606cc89940878386021a04ec0330f3e005c016809d145625dc2ce8268813b1f844b4802d0386005c043c7e10077284c220894a806702dc3d08057009a05840c180af056e00cc01d405b9c2a0162019c7a1000600b4059803300b606bc02c405b805a02cc0c987a1000602ac76b8072807704ac15b8283033500ce606804e805b00b4019879f022d00ce01d8155030600cc3648675195633043d082791a722bf415b80b500b62cac064880d058e1e7c3e2808708460b4c06687011a1605045a3809c807705540c180330d9219d465582791a720c1c1ce83d316da2032019c033030600b401d805b017a180202dc79f00b502f63cf80bc81bf501c54b40c982aa07ac0bc40bd805a02f400b803b00aa02dc0c18033056e139c0aa8a2b143e063c97d878f03d605e40c640bd806606f201dc033005a1e7c5008033005a060c0aa8279060e1e7c1628a2b01da28d431b82b7021603bc27387a1192e02f41b68bbd0076051c1a889ef073a211c07e8d390d02276a05ec18301c6139c89a875a80671e94019802d01be060c3e380c900b602dc01982b70fbe316c3d08dad0179016e0aa836d0626180c0a383510f4a055c42381f902aa09e43408b2b02f2203402d40fd82aa0db42ec40ed826e0552071c155060e0d741cb8b30819305540c187a1026e0adc019802d01921f8450a40c9802e032406fc7e113e5032605e80690fbd) (ReplayFast.packedGroup 6 0x2240a280c8819b005c051c78f0fda08b2003c7ab011e001c34e80a30106032e05782cb0b2630d2051c3a1054e03742aa80cb0742155415380dd0fda028a003c0dd07420a9c3d581c5000d0246819809080af015c06682ca81970204065806e819b01640c2808281973dbc01d40ab999e021a036c6431cf100b632286431285005600a805700a602bc041808f0b26024c0164027815601b40134007800e0782011c0070045032600382e0818f001c11d402b800e00aa05ec00709b900460038010800b001c00240b7800e08fa05ac007275102b60038216813b001c10a4099800e082a049c0070235024600391388117001c07c4089800e408a043c0071475021600389908107001c0454081800e24da03ec00713d901be0038a32807f001c50e403b800e276201bc00713fd00860038a28803b001c4ab401b800e26aa00ac061000e007410a800704d6001c2f4863700a60bc43d3801b0f56085c00a8a1d14762e7411d80170aae156c2aa89d9043a04bc0108957106a3cf401f8772804300ec03e4015800e014c17887ab042e1e9c31b801502361fb43dc8a17238a0d2c5ce8535046207fc286401d800e0894003801500a6023c00e801b0dfa00dc03481370042177c10e820b002e016c035c7ed021a0a6a02dc00709ce287437a8936806f001c02987ab042e0bc401b87ed250100de0038053003a1bf450e8957006e39644ec80478aae110201bc007045e1102017c6fd0929005600380150039009e03480b2802b00540138058805b001c3d3800301161eac10d4027800e022c057859f00ae046c02987a70f5600b2010c27d007600da00ac007005e001c1128007004e055402a80210012046c02d81c300de0054029808f0f561fb40b24015802a01ac023406f800e00848af89d9143a014ca54808e80d707440e0839f10dd009e010915f0012089c029802702aa037c034c6fd00d500860038021005d018600382248043001c010815500aa0b5402d81c305ea1a0413c806100a6023c3d583a109c234945ab8f8717d224dc3f6813e80c3053c129805c80b7001c17881148043001c010802f9a5227b2010c0070042507a012c7ed14250086003801b000e089c08d8021004a153450e8a150c6e17a402d87a70f561ee4017822080b7001c2e64025800e2e7410a40218042053c80c805c8043199c1138053011e1bf43d584e100b6008401284410fda252c030892a8043001c010844112ae018601d8f4e80b7001c141821680a7001c08a40438506014a01dc279063e010a019c00702361e3a017c5f9069613cc621402d8006086a013c0070236099a012c4e1176a07d44d04021800e28a449b89ab05ea02b414185f6802b09e43348b70800f1e7c088800702aa009c012801506da022417f80210d9219740d487c504e608d2010c00702aa009c00a82ff004a1e7c08b8061010d005600380250f3e045c0aa80270012005407d803300b200840264025800e1e7c08c4021800e009c00a8009015e1d443cf811702f6163c15b4015800e00240aa8051002a0134010879f018e0462010c0070012014415b805700b602ba00ac0070012015c3d08003005a02cc00a80590f3e045c0368d06802b001c0048057056a02ba003c7a100420054675879f056e00940528161009a000c05782c5013202bc2de8007012e00540aa802106da1e94165905f005e035406b80ab00d100be0aa83bb00420db400a8007012e00b405987a502e20b2c82f806105aa00ec3a58051015e16f4278829314e201c40368287009e02ac039802f02aa0db4115819110ae1f1442380c5053e17f2017c03d0b7a02a40178206807701441c780af0b7a3c4c038806d00761d6a036c63b0ca6013c055807280770e3c7898071161e1c6c0548287009e02ac039823d007a00ea012c01502aa00841b68007005a060c3cf87a500c2417c16a80251456287c4c989591272156c0ad403b89da13bc144803b05720aec0dd81b701a6056201dc38d07161b6c372818b0d3500be2ca85910bc6024a012c7e11426252c4c2899f005e24ac3af8289071e3c4c4f980ab0aba273200ac7a10f3e0adc0888025000e1e940b8801500760554010836d005a1b2474887c516fe06940d083e716ca04e4171403b8f4200940b0802500b2001c01c82b70f4a138417b40258f3e00b40368155030600841b6803b0d921f140038025056e00e40168081143e264c4f782e728aa28d4748865d034a2dfc0d08b6500de04e420a818f1bce2802040c03b000e00843f0815503060db436487c50b1a00943d082b7007200b44f0802f09c2092201dc155000e0084012802d007601b64a587e112b100ee01d8a2b02b6264a01dc1fd05ce11044364025829e04248af40218f3e1e840128021058a00ec0578007012e029408881550f4a0adc063815d059501a6143804e804b1e840108057005a02cc02680b7058a00ec057800700aa029401281610006013404b802d01660adc2de87a505960e3c606804f106618cc3298073015638cc175403b8f4200ec034802100ae001c04b8281056e020400a40698f3e1e84010803b00b200e402b8007012e0a0405781110d920adc2c784e10492005600a80a480771e8401080590072015c003809702c201b415b40259ec20242010c007005a05540c180210f4200943cf80c717ca00bc03487630fc2))) (q (q (ReplayFast.packedGroup 6 0x76a045d10900d6022c048815101550246045805300d6003c03484c10155022e13f805300d61d74007802f09820304035800f00a600bc260875d014e02d203bc59b012100be0038077005d004e2cb801280d701ac06c407ba65e001a035c155000e01ec029808f001e0424550806a80f7003c029866702aa011600386fd05fe2c947888ff102c64b94136400f801e09fa015c007018615b47514025800e0c5406182ad0352366c8cf86c50812097a00dc8e3164a001c0618b730419003e0aa800707760094037805300361c6c004803f001e00ec32185570056126400e8045010200f403d8085037e0284580838b01150256264900f0ff5022e26481f70ff6076203dc03f0aae01bc321808f0146025401b85b92819011601d8557011e01ec0218245006d00ae01f85570c8600ca007c007007e01bc047802b0102031c0458499003a011402a808500f6003c696803680f700e4a2a4055800e1264051807b00a9022e037802b018e2e740104089800e0bfc4718c9f03ba05a404582fa8057001c0848b250aaa2b6406782230055008e0038303011e008c1bc4025a212022401286450139009600380250932112a044c0890eba02dc05680c0816f1d7404480b581ae1e3a056c007004a1264022875d00a6023c007814f0f1d025605180c08113001c18a80250eba014c0448109015602542cc40ab8eba457c3c740898eba1554060402582aa0274044863700490226003808900a61d743c7801722be053c0518108811302743ae80891f6e1e3c3f680530f4e325c3dc808f00c2005c0518f63014e011406b853500123e4c1f385091ac618740a980c8814f001c18a80048147001c1d088e3164a07940788521179502461a787bc8117001c17f83a111c62ad40da8c9f19921b8478881e5181502263f680890c6e284a044c113000e14d413c8313002e001403c80d7065a1a0499a4087800e2c941d08d4b1016006403c810f065901ee00382ff1b364f92036c00705fe4ad405f86d90242182c1ff811e80ab19cc02b80a7008a02e40038057008a19cc17f8fd902421d3c1fd8471121601543054057800e0bfc339812880ab1cdc07b4043800e0c542b18598805b0174188400784fe055402987a70f560bc4047808b0156014c003805507421eac17882d505ea070c13c8d25011202dc00c892b0fda020200cc2790aaa2b64109919d01c900565858aa10121001e00380090116014c03d82f0800f001c0aa40138b262782007c6730abe0a14203817d029611c426b80c8800f014c17880150116004c0038071011e060400786fd2886105468f805d0096036a007c08f0f4e0294021825a800f004c003805305e21e9c04780150116005c007828d003200dc03e8085010e00fc14085b9199e01bc37e942528850066009801700a6023c00a80190dfa510c20a8099021a347a00cc013001e001c00c8017011600b200cc08b002a014c04787a7241a006402b879b0b2e1fb4938400f8026014c0478015001e00dc273806d00de012c05e406d80a60bc400380850502023c009803709ce1e9c043808b199d003e009801700a60054045800f009601a43c787ed1296196c4e6400f8116004c0668013001e014c0478013000e005c3f6809903f604341c2892a80af027404c80ad03f617c47a3400f802a005c045800f005b1e3c3f682410139004e02982f10f4e023c3d5802d0026020c00182cb00b20d2c2cb8056802700b4003805305e2023c00a808b016a028c03e803f00de13842c7854d28aa13d45c2801d07ce01b4040867504f20c7c305803b167e1b2c00940b58cba08e4550806904ca0acc52a8a848147014c17887ab005a001c05180ad06961fb40fd89e11e6a24aa051c0530f4e0bc4016920d000e1f1c5a780150116006444a87ed130a252c051853528a9028e2f887ed12963d8c32282bd1596187200cc67504f20c7c10980190db205d477781c722be028a016c05305e21eac3d3808f005a02bc04180030596164c1a5805681230acc099889d1f89015e04587bd010500b600a805301ba022c016803f0076155c02b80691ef201ba02bc02d007e005406e803b0aae022c47b801c805b005402980dd005a197458582b3113a2664005402d802a014c06e80070f8e0bc45a787a7011600b406b80a2805b03742b1805701221e3c016809c8123080c0e491c10be21fb40fd89cd1ec64b4415e8415019e2cda02bc279038a1b648d68188800f014c17887a7011e022c3d5800700ae020c00182cb00b20d2c2cb87bc80af015c003805307421eac1788015016a1bf432e82391f8a335ca2193bb03ae03940e78df91a8a057c16683e707be02b4446809f01222f2469440b580a6001c02b83a10f560bc400a808b019601bc05a9455003a09e418383d307b202240a282a481970e843d58017019a19cc3c787ed013a02b432289e112962ed413c892b23ce2cfc0728ad880af001c02987ab05e2023c2aa8057019601f40408e15007d032e05687ed14fd001e02987a70f560bc4047808b000e02ae04180030195001e045801500a60bc400380df0f56034c00d8283011e00dc273806f0f4e02aa06fc01500a60e8437e865d04723f14025877728864eec0eb942281a7022c00a805305e2001c1d087ab011e005c066878f0fda027405686450696252c6218279060e027c1e983d911ce) (ReplayFast.packedGroup 6 0x2a84029400582aa0024003800500e5001e0008667008a014a002c00901ce013400180590af602ba001c1550002000c025865d00b62e1c01580770121000e0aa800900f60004029800f288202cc00280510126023c3d38161000e002c5508073007a035c0268027015e025c1728003014a00342fd8d790d66027c1f58101020a03440b6801e801f055400280070002014c01786fd011e002c00780ff1c4e076c1268fc5001a00846c883d900360f5a007c069001b00240298093000a023c3d38161000e0004005804d004e000c05286fd0bf635e40c383e7006600dc43a850e8017002404b805100e203d40c080d50709001e029800502aa000437e80611e22001c012806f0046058c0eb8e6d007d00160aa8009012600ec008800b00a61e9c002816101ea004a005c009015e004400e800100d6019409b8031006a351400b8faf003200a41df82cf058a01c406d813a8003055400480530f4e0294047800d001600043d58009012e00e403884e7009e17c4127400180120034005805d00a6023c03884e70302000402780550269002e0048053001a01d4079800100da1e9c052804f0016003c3d58170801f01ec0048181011e02bc2c9820700120952005c023001500360048053011e013c3d380a50be21eac051817102620034004804f000201b405980530146025c0df81310f560b2c05783bb0f4e029438d804301ba014403980d705ca028401e864705ca06fc075809503ed0006004800101e6024c02780530f4e02942f8804100b21eac004807b00fa000c052808f001e0b2a020c00900a600040798093009e1e9c05285f100821eac009c0090026023a020c009009e013402080b30c76000407980530f4e029400c8088808300240008053011e03cc049804f0f4e02942f887ab010e004e0b8819a8003002402987ab011e000402c80930f4e013c05285f10146138409882f68003002402980a3012e04c4026804f000201cc31c8013016601040df8067008e1b847d840478a424b4c3ea82711139004e049800900f6014c04780af0b261e9c00180670f7a0d0403c40018012014c0518097009a013c3d380a50be2157c0008013268602ca009c2790d020124031927500ad0006004807d00a6225c0998443011e1eac0538051014605c404b81310596144c026804f0f4e02942f886e10dd61bb43ea85d5002602cc0df82e50142189c416807f00021ad2009c01300be011a03fc0930eb501f600480a880f70024041407584462d0202dc0210db2016a014c06500ea00a43eb81d70359001e0f2800680f3051c00340779f3e001a03ac515000d01be471800680db1264003406b91d6001a034c075000d019655a800680c3352c003405f88f6001a02dc6c5000d015e5518006809301e400340479016001a01fd229000d00ee8be8006806f45640034035841a001a019d043000d00ae7ec8006805302340034025964a001a011c2ff000d00860628006803b030c003401b8546001a00bc369000d004e189800680230c540034009825a0022007c59709c201dc3de875b069a0a44147833505863f6a004c00902a9002e00388e31b36048436c8b870812072a004c00f0016002403487ed00650026003800b00a6023c0078011001200745928023019e004a004c00f0016006c13f80530022008c00b80210012015c0248ad90b6e1fb404c809d13c22f844e64021800e1d74008800b00a6023c00782d5018600ac0218ff30042081402d810305ce251c27387f712a61e9c03d89511bc6253a010c007008600ac0618b2511c6017c012882f081201ac24d83e50c4a077403f843e8023001c0058053011e003c008801d164a033c0748013807e095c01b40118016003c00d827f000e014c59280e9002e238c010800b011e003c3d38ad90022088c00981d7041a027c3f68aaf13c1004e0038053011e238c009800b001e0b540b482a906820192010c00b00a60064007801b8fda016a00cc01b000d002e0078019001600d200cc27f000e00a400c8053011e12648af8047004201f401d94a9007d011e8af8053011e004c3f6806113c232dc4e64019800e002c00c80b10932003c023849c8033014c00c802f04fd011e03687f1008d0066005800f003200d603687ed008d006600380930016014c047800f05aa00a40028019004201bc01b8085006a00ea00cc007001e0b5402980050052024c005808f013a1fb40fd8061013200d44e64005800a001a005c00700a6002c6a5827e8017001c029800f05aa0e845ab8b25105e09fc00381cd1a8a002c01480870932006456c8413190d017e003812100be467a00ec01d05ce0212036c08505d20202034c01d05fa0202032c75d0f79016e4a582e71309011e4c282e9125500ce4a582fd1255003e13f805300ca011c01b800f00b600ec2a28155007601a400e865b006608e403681d700f5016e0aa80070cce011404281090102152402d808e808f09fc0aa8065001e014c550803b00d2028c00e807b007e011c010407b800e1974055806d013630440d086d90d96227a032c06502a901ae003850f0a16181c547406584fe001c007806b011619740328c1101210196003800f00d6022c5c38fd90cba01ec03280c51f3e0246029806d8156197411c80450121012600382ff0156012432e806d03d22c2c05d40ab800e197412340918566)) (q (ReplayFast.packedGroup 1 0x1bf40228015288603d40388181005900160048005000e000c02c80e709c200e402987a70f5605840a682ca800f0024073804d0006016405782330002) (ReplayFast.packedGroup 0 0x4fe05540048001000a19740018053011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477955 : (runProg 6 (evenMask 217) (s2477955,get4 s2477955 0) p2477955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  intro h64 h112 h122 h123 h125 h181
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477955 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z4131,Z980,Z980⟩,Z1727,(R Z2566 u178 178)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3935,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1220 57),Z1883,Z2692⟩,⟨⟨(R Z551 u140 140),Z4003,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1403,Z2154,Z2839⟩,⟨⟨(R u65 Z824 65),Z4067,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,(R (R Z2299 u61 61) u173 173),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3415,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1031,Z4147,Z1031,Z1031⟩,Z1763,Z2626⟩,⟨⟨Z424,Z3954,Z424,Z424⟩,(R Z1295 u154 154),(R u70 Z1946 70),Z2755⟩,⟨⟨Z578,Z4019,Z578,Z578⟩,Z1419,(R Z2196 u171 171),(R u64 Z2868 64)⟩,⟨⟨Z880,Z4083,Z880,Z880⟩,Z1567,Z2342,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨Z164,Z3903,Z164,Z164⟩,⟨Z1105,Z4163,Z1105,Z1105⟩,Z1798,Z2654⟩,⟨⟨Z460,Z3970,Z460,Z460⟩,(R Z1348 u155 155),(R u71 Z2003 71),Z2785⟩,⟨⟨(R u70 Z668 70),Z4035,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,Z2229,(R Z2909 u128 128)⟩,⟨⟨Z913,Z4099,Z913,Z913⟩,(R Z1608 u160 160),Z2389,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3919,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z1837,Z2676⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,Z1381,(R u57 Z2070 57),Z2806⟩,⟨⟨(R u71 Z729 71),Z4051,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2252,(R u57 Z2949 57)⟩,⟨⟨Z950,(R Z4115 u112 112),Z950,Z950⟩,(R u65 Z1673 65),(R u64 Z2438 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,Z4135,Z988,Z988⟩,Z1736,Z2586⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3942,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1229 57),(R Z1902 u69 69),Z2696⟩,⟨⟨Z555,Z4007,Z555,Z555⟩,Z1407,(R (R Z2164 u105 105) u122 122),Z2844⟩,⟨⟨Z847,Z4071,Z847,Z847⟩,Z1541,(R u125 Z2318 125),(R u64 Z3058 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1056 u69 69),Z4151,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z433,Z3958,Z433,Z433⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1951 70),Z2761⟩,⟨⟨Z596,Z4023,Z596,Z596⟩,Z1425,Z2214,Z2886⟩,⟨⟨Z889,Z4087,Z889,Z889⟩,Z1572,Z2362,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨Z190,Z3907,Z190,Z190⟩,⟨(R u7 Z1129 7),Z4167,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1815,Z2658⟩,⟨⟨Z469,Z3974,Z469,Z469⟩,Z1365,Z2016,Z2790⟩,⟨⟨(R u70 Z676 70),Z4039,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2233,(R u57 Z2916 57)⟩,⟨⟨Z926,Z4103,Z926,Z926⟩,Z1618,Z2396,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3923 u112 112),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1187,Z1847,Z2680⟩,⟨⟨Z510,Z3991,Z510,Z510⟩,Z1385,(R u57 Z2078 57),Z2817⟩,⟨⟨Z739,(R Z4055 u112 112),Z739,Z739⟩,Z1518,Z2259,(R u57 Z2953 57)⟩,⟨⟨Z954,Z4119,Z954,Z954⟩,Z1695,(R u57 Z2490 57),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4139,Z999,Z999⟩,Z1744,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3946,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1235 57),(R u6 Z1921 6),Z2700⟩,⟨⟨Z564,Z4011,Z564,Z564⟩,Z1411,(R Z2169 u122 122),Z2853⟩,⟨⟨Z858,Z4075,Z858,Z858⟩,Z1549,Z2331,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1086 70),Z4155,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1783,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z446,Z3962,Z446,Z446⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2766⟩,⟨⟨Z613,Z4027,Z613,Z613⟩,Z1430,(R Z2221 u123 123),Z2892⟩,⟨⟨Z896,Z4091,Z896,Z896⟩,Z1581,(R Z2377 u112 112),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3911,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R Z1825 u164 164),Z2662⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,(R Z1373 u123 123),Z2038,Z2794⟩,⟨⟨(R u7 Z703 7),Z4043,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1492,Z2237,(R u57 Z2921 57)⟩,⟨⟨Z933,Z4107,Z933,Z933⟩,Z1634,Z2421,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3927,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1198,Z1851,Z2684⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,Z1389,Z2117,Z2821⟩,⟨⟨Z768,Z4059,Z768,Z768⟩,Z1523,Z2269,(R u57 Z3000 57)⟩,⟨⟨(R Z972 u148 148),Z4123,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1705,(R u57 Z2499 57),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z1003,(R Z4143 u112 112),Z1003,Z1003⟩,Z1749,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z399 65),Z3950,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1291 u154 154),(R u70 Z1938 70),Z2730⟩,⟨⟨Z568,Z4015,Z568,Z568⟩,Z1415,(R Z2192 u171 171),Z2858⟩,⟨⟨Z873,Z4079,Z873,Z873⟩,Z1563,Z2336,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1099 70),Z4159,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1794,Z2650⟩,⟨⟨Z453,Z3966,Z453,Z453⟩,(R Z1344 u155 155),(R u71 Z1997 71),Z2781⟩,⟨⟨Z633,Z4031,Z633,Z633⟩,(R (R Z1451 u61 61) u157 157),Z2225,Z2904⟩,⟨⟨Z902,Z4095,Z902,Z902⟩,Z1586,Z2383,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3915,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),Z1830,Z2666⟩,⟨⟨Z490,Z3982,Z490,Z490⟩,Z1377,(R Z2059 u112 112),Z2801⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2241,(R u57 Z2928 57)⟩,⟨⟨Z942,Z4111,Z942,Z942⟩,(R Z1638 u128 128),(R Z2430 u112 112),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3931,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1207,Z1869,Z2688⟩,⟨⟨Z526,(R Z3999 u112 112),Z526,Z526⟩,Z1393,(R Z2140 u170 170),Z2834⟩,⟨⟨(R Z789 u112 112),Z4063,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1531,(R Z2274 u112 112),(R u57 Z3010 57)⟩,⟨⟨(R Z976 u148 148),Z4127,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1721,(R Z2562 u178 178),(R u64 Z3282 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z982,(R Z4132 u112 112),Z982,Z982⟩,Z1730,(R Z2567 u178 178)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3936,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1223 57),Z1890,Z2693⟩,⟨⟨(R Z552 u140 140),Z4004,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1404,Z2156,Z2840⟩,⟨⟨(R u65 Z830 65),Z4068,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1536,(R (R Z2300 u61 61) u173 173),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3425,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1035,Z4148,Z1035,Z1035⟩,Z1768,Z2627⟩,⟨⟨Z425,Z3955,Z425,Z425⟩,Z1307,(R u70 Z1947 70),Z2758⟩,⟨⟨Z579,Z4020,Z579,Z579⟩,Z1420,Z2201,Z2869⟩,⟨⟨Z882,Z4084,Z882,Z882⟩,Z1569,Z2346,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,⟨Z1110,Z4164,Z1110,Z1110⟩,Z1799,Z2655⟩,⟨⟨Z463,Z3971,Z463,Z463⟩,Z1353,(R u71 Z2004 71),Z2786⟩,⟨⟨(R u70 Z670 70),Z4036,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1482,Z2230,(R Z2910 u128 128)⟩,⟨⟨Z916,Z4100,Z916,Z916⟩,Z1614,Z2393,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3920,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1170,Z1839,Z2677⟩,⟨⟨Z504,Z3988,Z504,Z504⟩,Z1382,(R u57 Z2072 57),Z2807⟩,⟨⟨(R u71 Z730 71),Z4052,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2253,(R u57 Z2950 57)⟩,⟨⟨Z951,Z4116,Z951,Z951⟩,(R u65 Z1679 65),(R u64 Z2451 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z4136,Z990,Z990⟩,Z1741,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3943,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1231 57),(R Z1904 u69 69),Z2697⟩,⟨⟨Z556,Z4008,Z556,Z556⟩,Z1408,(R (R Z2166 u105 105) u122 122),Z2845⟩,⟨⟨Z849,Z4072,Z849,Z849⟩,Z1545,(R Z2324 u105 105),(R u64 Z3059 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,Z4152,Z1057,Z1057⟩,Z1777,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z434,Z3959,Z434,Z434⟩,(R (R Z1318 u89 89) u122 122),Z1952,Z2762⟩,⟨⟨Z599,(R Z4024 u112 112),Z599,Z599⟩,Z1426,(R (R Z2217 u105 105) u123 123),Z2888⟩,⟨⟨Z892,Z4088,Z892,Z892⟩,Z1573,Z2372,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3908,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),(R Z1820 u164 164),Z2659⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,(R (R Z1370 u89 89) u123 123),Z2022,Z2791⟩,⟨⟨(R u70 Z677 70),(R Z4040 u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2234,(R u57 Z2917 57)⟩,⟨⟨Z928,Z4104,Z928,Z928⟩,Z1619,Z2398,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3924 u112 112),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1191,Z1848,Z2681⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,Z1386,(R u57 Z2080 57),Z2818⟩,⟨⟨Z746,Z4056,Z746,Z746⟩,Z1519,Z2263,(R u57 Z2954 57)⟩,⟨⟨Z955,Z4120,Z955,Z955⟩,Z1696,(R u57 Z2493 57),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,(R Z4140 u112 112),Z1000,Z1000⟩,Z1745,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3947,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R u6 Z1923 6),Z2703⟩,⟨⟨Z565,Z4012,Z565,Z565⟩,Z1412,Z2170,Z2854⟩,⟨⟨Z860,Z4076,Z860,Z860⟩,Z1550,Z2332,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1089 70),Z4156,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,Z2647⟩,⟨⟨Z448,(R Z3963 u112 112),Z448,Z448⟩,Z1322,(R u71 Z1991 71),Z2770⟩,⟨⟨(R Z627 u69 69),Z4028,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1431,(R (R Z2222 u105 105) u123 123),Z2897⟩,⟨⟨Z897,Z4092,Z897,Z897⟩,Z1582,(R Z2378 u112 112),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3912,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),Z1826,Z2663⟩,⟨⟨Z480,Z3979,Z480,Z480⟩,(R (R Z1374 u89 89) u123 123),Z2040,Z2796⟩,⟨⟨(R u71 Z714 71),Z4044,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2238,(R u57 Z2922 57)⟩,⟨⟨Z935,Z4108,Z935,Z935⟩,(R Z1635 u128 128),Z2425,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3928,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,Z1852,Z2685⟩,⟨⟨Z521,Z3996,Z521,Z521⟩,Z1390,Z2132,Z2823⟩,⟨⟨Z771,Z4060,Z771,Z771⟩,Z1525,(R Z2270 u112 112),(R u57 Z3001 57)⟩,⟨⟨(R Z973 u148 148),(R Z4124 u112 112),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1707,(R u57 Z2503 57),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,(R Z4144 u112 112),Z1004,Z1004⟩,Z1751,(R Z2616 u179 179)⟩,⟨⟨(R u65 Z405 65),Z3951,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u154 154),(R u70 Z1940 70),(R Z2749 u113 113)⟩,⟨⟨Z569,Z4016,Z569,Z569⟩,Z1416,(R Z2193 u171 171),Z2859⟩,⟨⟨Z875,Z4080,Z875,Z875⟩,Z1564,Z2339,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1795,Z2651⟩,⟨⟨Z454,Z3967,Z454,Z454⟩,(R Z1345 u155 155),(R u71 Z1999 71),Z2782⟩,⟨⟨(R u70 Z661 70),Z4032,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1453 u61 61) u157 157),Z2226,(R Z2906 u128 128)⟩,⟨⟨Z903,Z4096,Z903,Z903⟩,Z1587,Z2384,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3916,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),Z1833,Z2667⟩,⟨⟨Z493,Z3983,Z493,Z493⟩,Z1378,(R Z2061 u112 112),Z2802⟩,⟨⟨(R u71 Z723 71),Z4048,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2242,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨⟨Z945,Z4112,Z945,Z945⟩,(R Z1639 u128 128),(R Z2431 u112 112),(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3932,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,Z1879,Z2689⟩,⟨⟨Z527,(R Z4000 u112 112),Z527,Z527⟩,Z1394,(R Z2141 u170 170),Z2835⟩,⟨⟨Z792,Z4064,Z792,Z792⟩,Z1532,(R Z2275 u112 112),(R u57 Z3011 57)⟩,⟨⟨(R Z977 u148 148),Z4128,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1722,(R Z2563 u178 178),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z4133,Z984,Z984⟩,Z1731,Z2579⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3937,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1225 57),(R Z1900 u69 69),Z2694⟩,⟨⟨(R Z553 u140 140),Z4005,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1405,Z2158,Z2841⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4069 u112 112),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1537,(R (R Z2301 u61 61) u173 173),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3500,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1053 u69 69),Z4149,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,Z2630⟩,⟨⟨Z428,Z3956,Z428,Z428⟩,Z1309,(R u70 Z1949 70),Z2759⟩,⟨⟨Z586,Z4021,Z586,Z586⟩,Z1421,Z2203,Z2875⟩,⟨⟨Z884,Z4085,Z884,Z884⟩,Z1570,Z2360,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z188,Z3905,Z188,Z188⟩,⟨(R u7 Z1120 7),Z4165,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,Z2656⟩,⟨⟨Z466,Z3972,Z466,Z466⟩,Z1354,Z2005,Z2787⟩,⟨⟨(R u70 Z673 70),Z4037,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,Z2231,(R Z2911 u128 128)⟩,⟨⟨Z924,Z4101,Z924,Z924⟩,Z1615,Z2394,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3921,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1176,Z1840,Z2678⟩,⟨⟨Z506,Z3989,Z506,Z506⟩,Z1383,(R u57 Z2074 57),Z2808⟩,⟨⟨(R u71 Z732 71),Z4053,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2257,(R u57 Z2951 57)⟩,⟨⟨Z952,Z4117,Z952,Z952⟩,(R (R Z1687 u105 105) u113 113),(R u64 Z2455 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z4137,Z992,Z992⟩,Z1742,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3944,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1232 57),Z1905,Z2698⟩,⟨⟨Z557,Z4009,Z557,Z557⟩,Z1409,(R (R Z2167 u105 105) u122 122),Z2849⟩,⟨⟨Z854,Z4073,Z854,Z854⟩,Z1546,Z2329,(R u64 Z3065 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1069 6),Z4153,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z437,Z3960,Z437,Z437⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),Z2764⟩,⟨⟨Z607,Z4025,Z607,Z607⟩,Z1427,(R (R Z2219 u105 105) u123 123),Z2889⟩,⟨⟨Z894,Z4089,Z894,Z894⟩,Z1578,Z2374,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3909,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),(R Z1823 u164 164),Z2660⟩,⟨⟨Z473,Z3976,Z473,Z473⟩,(R (R Z1371 u89 89) u123 123),Z2028,Z2792⟩,⟨⟨(R u70 Z679 70),Z4041,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2235,(R u57 Z2918 57)⟩,⟨⟨Z929,(R Z4105 u112 112),Z929,Z929⟩,Z1621,Z2399,(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3925,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,Z1849,Z2682⟩,⟨⟨Z513,Z3993,Z513,Z513⟩,Z1387,(R u57 Z2081 57),Z2819⟩,⟨⟨Z752,Z4057,Z752,Z752⟩,Z1520,Z2264,(R u57 Z2955 57)⟩,⟨⟨Z960,Z4121,Z960,Z960⟩,Z1701,(R u57 Z2496 57),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,(R Z4141 u112 112),Z1001,Z1001⟩,Z1746,Z2594⟩,⟨⟨(R Z391 u137 137),Z3948,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1289,(R u6 Z1924 6),Z2704⟩,⟨⟨Z566,Z4013,Z566,Z566⟩,Z1413,Z2185,Z2855⟩,⟨⟨Z863,Z4077,Z863,Z863⟩,Z1553,Z2333,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1095 70),Z4157,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1786,Z2648⟩,⟨⟨Z450,(R Z3964 u112 112),Z450,Z450⟩,Z1330,(R u71 Z1993 71),Z2771⟩,⟨⟨(R Z628 u69 69),Z4029,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1434,Z2223,Z2898⟩,⟨⟨Z898,Z4093,Z898,Z898⟩,Z1583,(R Z2379 u112 112),Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3913,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),Z1827,Z2664⟩,⟨⟨Z481,Z3980,Z481,Z481⟩,Z1375,Z2043,Z2797⟩,⟨⟨(R u71 Z717 71),Z4045,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,Z2239,(R u57 Z2926 57)⟩,⟨⟨Z937,Z4109,Z937,Z937⟩,(R Z1636 u128 128),Z2427,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3929,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,Z1860,Z2686⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,Z1391,(R Z2138 u170 170),Z2824⟩,⟨⟨Z777,Z4061,Z777,Z777⟩,Z1526,(R Z2271 u112 112),(R u57 Z3002 57)⟩,⟨⟨(R Z974 u148 148),Z4125,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1710,Z2541,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,(R Z4145 u112 112),Z1013,Z1013⟩,Z1752,(R Z2618 u179 179)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3952,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1293 u154 154),(R u70 Z1941 70),Z2753⟩,⟨⟨Z574,Z4017,Z574,Z574⟩,Z1417,(R Z2194 u171 171),Z2862⟩,⟨⟨Z876,Z4081,Z876,Z876⟩,Z1565,Z2340,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨Z161,Z3901,Z161,Z161⟩,⟨(R u70 Z1102 70),Z4161,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1796,Z2652⟩,⟨⟨Z457,Z3968,Z457,Z457⟩,(R Z1346 u155 155),(R u71 Z2000 71),Z2783⟩,⟨⟨(R u70 Z664 70),Z4033,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1454 u61 61) u157 157),Z2227,(R Z2907 u128 128)⟩,⟨⟨Z905,Z4097,Z905,Z905⟩,Z1601,Z2385,(R (R Z3183 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3917,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1156 71),Z1835,Z2674⟩,⟨⟨Z500,Z3984,Z500,Z500⟩,Z1379,(R Z2062 u112 112),Z2803⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,Z2243,(R u57 Z2947 57)⟩,⟨⟨Z947,Z4113,Z947,Z947⟩,Z1640,(R Z2432 u112 112),(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3933,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,Z1880,Z2690⟩,⟨⟨Z537,Z4001,Z537,Z537⟩,Z1395,(R Z2142 u170 170),Z2837⟩,⟨⟨(R u1 Z795 1),Z4065,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,Z2276,(R u57 Z3012 57)⟩,⟨⟨Z978,Z4129,Z978,Z978⟩,Z1724,(R Z2564 u178 178),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z4134,Z986,Z986⟩,Z1733,Z2583⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3938,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1226 57),(R Z1901 u69 69),Z2695⟩,⟨⟨Z554,Z4006,Z554,Z554⟩,Z1406,Z2161,Z2843⟩,⟨⟨Z845,Z4070,Z845,Z845⟩,Z1538,(R u125 Z2305 125),(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1054 u69 69),Z4150,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1774,Z2639⟩,⟨⟨Z431,Z3957,Z431,Z431⟩,Z1312,(R u70 Z1950 70),Z2760⟩,⟨⟨Z590,Z4022,Z590,Z590⟩,Z1422,Z2205,(R Z2882 u184 184)⟩,⟨⟨Z886,Z4086,Z886,Z886⟩,Z1571,Z2361,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨Z189,Z3906,Z189,Z189⟩,⟨(R u7 Z1127 7),Z4166,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1802,Z2657⟩,⟨⟨Z468,Z3973,Z468,Z468⟩,Z1356,Z2011,Z2788⟩,⟨⟨(R u70 Z674 70),Z4038,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2232,(R u57 Z2914 57)⟩,⟨⟨Z925,Z4102,Z925,Z925⟩,Z1616,Z2395,Z3211⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3922,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1181,Z1842,Z2679⟩,⟨⟨Z507,Z3990,Z507,Z507⟩,Z1384,(R u57 Z2076 57),Z2811⟩,⟨⟨Z735,Z4054,Z735,Z735⟩,Z1517,Z2258,(R u57 Z2952 57)⟩,⟨⟨Z953,Z4118,Z953,Z953⟩,Z1693,(R Z2457 u176 176),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z4138,Z998,Z998⟩,Z1743,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3945,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2699⟩,⟨⟨Z560,Z4010,Z560,Z560⟩,Z1410,(R (R Z2168 u105 105) u122 122),Z2850⟩,⟨⟨Z856,Z4074,Z856,Z856⟩,Z1547,Z2330,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1076 6),Z4154,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,(R Z2645 u123 123)⟩,⟨⟨Z440,Z3961,Z440,Z440⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),Z2765⟩,⟨⟨Z612,Z4026,Z612,Z612⟩,Z1428,(R (R Z2220 u105 105) u123 123),Z2891⟩,⟨⟨Z895,Z4090,Z895,Z895⟩,Z1579,(R Z2376 u112 112),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3910,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R Z1824 u164 164),Z2661⟩,⟨⟨Z474,Z3977,Z474,Z474⟩,(R (R Z1372 u89 89) u123 123),Z2035,Z2793⟩,⟨⟨Z686,Z4042,Z686,Z686⟩,Z1491,Z2236,(R u57 Z2920 57)⟩,⟨⟨Z931,Z4106,Z931,Z931⟩,Z1624,Z2419,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3926,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,Z1850,Z2683⟩,⟨⟨Z516,Z3994,Z516,Z516⟩,Z1388,(R u57 Z2083 57),Z2820⟩,⟨⟨Z758,Z4058,Z758,Z758⟩,Z1522,Z2265,(R u57 Z2956 57)⟩,⟨⟨Z963,Z4122,Z963,Z963⟩,Z1704,(R u57 Z2497 57),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,(R Z4142 u112 112),Z1002,Z1002⟩,Z1748,Z2604⟩,⟨⟨(R u65 Z396 65),Z3949,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1290 u154 154),(R u70 Z1935 70),(R u125 Z2728 125)⟩,⟨⟨Z567,Z4014,Z567,Z567⟩,Z1414,(R Z2191 u171 171),Z2856⟩,⟨⟨Z872,Z4078,Z872,Z872⟩,Z1561,Z2335,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3888,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1789,Z2649⟩,⟨⟨Z451,Z3965,Z451,Z451⟩,(R Z1343 u155 155),(R u71 Z1994 71),Z2780⟩,⟨⟨(R Z630 u69 69),Z4030,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1450 u61 61) u157 157),Z2224,Z2901⟩,⟨⟨Z900,(R Z4094 u112 112),Z900,Z900⟩,Z1584,Z2382,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3914,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),Z1828,Z2665⟩,⟨⟨Z484,Z3981,Z484,Z484⟩,Z1376,Z2049,Z2800⟩,⟨⟨(R u71 Z720 71),Z4046,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2240,(R u57 Z2927 57)⟩,⟨⟨Z939,Z4110,Z939,Z939⟩,(R Z1637 u128 128),(R Z2429 u112 112),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3930,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1204,Z1866,Z2687⟩,⟨⟨Z525,Z3998,Z525,Z525⟩,Z1392,(R Z2139 u170 170),Z2833⟩,⟨⟨(R Z787 u112 112),Z4062,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1528,(R Z2272 u112 112),(R u57 Z3003 57)⟩,⟨⟨(R Z975 u148 148),Z4126,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1720,Z2557,(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,(R Z4146 u112 112),Z1019,Z1019⟩,Z1754,(R Z2619 u179 179)⟩,⟨⟨Z421,Z3953,Z421,Z421⟩,(R Z1294 u154 154),(R u70 Z1944 70),Z2754⟩,⟨⟨Z577,Z4018,Z577,Z577⟩,Z1418,(R Z2195 u171 171),Z2863⟩,⟨⟨Z878,(R Z4082 u112 112),Z878,Z878⟩,Z1566,Z2341,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨Z163,Z3902,Z163,Z163⟩,⟨(R u70 Z1103 70),Z4162,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1797,Z2653⟩,⟨⟨Z459,Z3969,Z459,Z459⟩,(R Z1347 u155 155),(R u71 Z2002 71),Z2784⟩,⟨⟨(R u70 Z667 70),Z4034,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1475 u89 89),Z2228,Z2908⟩,⟨⟨Z907,Z4098,Z907,Z907⟩,(R u64 Z1607 64),Z2388,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3918,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,Z1836,Z2675⟩,⟨⟨Z501,Z3985,Z501,Z501⟩,Z1380,(R u57 Z2067 57),Z2804⟩,⟨⟨(R u71 Z727 71),Z4050,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2251,(R u57 Z2948 57)⟩,⟨⟨Z949,Z4114,Z949,Z949⟩,(R u65 Z1670 65),(R Z2433 u112 112),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3934,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,Z1881,Z2691⟩,⟨⟨(R Z550 u140 140),Z4002,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1402,(R Z2143 u170 170),Z2838⟩,⟨⟨(R u65 Z821 65),Z4066,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R (R Z2297 u61 61) u173 173),(R u57 Z3013 57)⟩,⟨⟨Z979,Z4130,Z979,Z979⟩,Z1725,(R Z2565 u178 178),(R u64 Z3290 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477955 ok2477955)
