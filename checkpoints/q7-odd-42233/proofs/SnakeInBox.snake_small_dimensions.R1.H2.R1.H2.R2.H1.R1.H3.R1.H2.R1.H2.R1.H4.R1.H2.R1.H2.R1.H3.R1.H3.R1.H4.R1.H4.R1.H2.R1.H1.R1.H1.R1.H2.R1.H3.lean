import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2223141 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389533793) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 12483436602) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 104466222612640) (lf 1144036915530023070)) (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 139650057355316) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 1044962122311188646)) (node (node (lf 84628054252200188107210760) (lf 3506533) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772698647) (lf 128658296356966) (lf 31339772698647) (lf 31339772698647)) (lf 1728595) (lf 59930565189677)) (node (node (lf 10805829789) (lf 14362386518) (lf 10805829789) (lf 10805829789)) (lf 105015911276699) (lf 119311441666201) (lf 811059))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 128104447402149) (lf 1187952) (lf 128104447402149) (lf 128104447402149)) (lf 14161633475) (lf 7181459491)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 12483035194) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314784459) (lf 62129454227497)) (node (node (lf 10404368998033204142098) (lf 3457393) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828762948696850582) (lf 14564352197) (lf 1067481769849749676)) (node (node (lf 12013854883) (lf 16912523388) (lf 12013854883) (lf 12013854883)) (lf 12685107357) (lf 104576584825607806998102042) (lf 8121147447))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 107598382910851810972958756)) (node (node (lf 10537312403) (lf 3375433) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 138551887888456) (lf 12550856883) (lf 12550856883)) (lf 14832771277) (lf 128108474212521)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 47834326425623) (lf 69826438324271)) (node (node (lf 125905692565667) (lf 12483354682) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 68725718605901) (lf 8389615707))) (node (node (node (lf 1286277) (lf 3178785) (lf 1286277) (lf 1286277)) (node (lf 11879686315) (lf 11275206696) (lf 11879686315) (lf 11879686315)) (lf 127008023060679) (lf 1892455)) (node (node (lf 87421443301523) (lf 3359067) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740181) (lf 136354072559706) (lf 101716973740181) (lf 101716973740181)) (lf 14966989007) (lf 131407546245323)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 16711622809) (lf 999917328870719638) (lf 7584194641)) (node (node (lf 88858040197222780681601030) (lf 1106032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 69825498701911) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 14362484822) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 6510338081)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 101715094446217) (lf 3424615) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (lf 6107586627) (lf 68727060930637)) (node (node (lf 1335331) (lf 1089632) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 16711884953) (lf 1859763))) (node (node (node (lf 1220741) (lf 3244301) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 15369789635)) (node (node (lf 12013707411) (lf 3178813) (lf 12013707411) (lf 12013707411)) (node (lf 11879686313) (lf 12483166266) (lf 11879686313) (lf 11879686313)) (lf 129207314768067) (lf 66528037642313)) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 14161584277) (lf 1957999)) (node (node (lf 1351717) (lf 1187847) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 121510733439179) (lf 7986798679))) (node (node (node (lf 7379382255801213173892) (lf 3277079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 138548666662936) (lf 129205167038635) (lf 129205167038635)) (lf 56630151028807) (lf 128108474425541)) (node (node (lf 12147957909) (lf 3490121) (lf 12147957909) (lf 12147957909)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 1117020815994978472)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (lf 16711622839) (lf 103367511405016791359471638) (lf 131407411994799)) (node (node (lf 125906229502117) (lf 14362402902) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 14832853149) (lf 8523833403))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 100067638165556) (lf 11879686309) (lf 11879686309)) (lf 7896134315035445444742) (lf 108202919607636519910162470)) (node (node (lf 118209782161559) (lf 3490139) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447589) (lf 15435874400) (lf 103916265447589) (lf 103916265447589)) (lf 16040714443) (lf 131407411962027)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 33539064422427) (lf 53332287348761) (lf 1007733)) (node (node (lf 100616656707747) (lf 16912539772) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 52232909938719) (lf 17114710206)))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 1187936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97322144410151951708749891) (lf 106389051217826615441096736)) (node (node (lf 270353) (lf 3522869) (lf 270353) (lf 270353)) (node (lf 16040452267) (lf 128655075131446) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 66528037642343)) (node (node (lf 7969822186296669536392) (lf 3359083) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93696104703966975552176150) (lf 139653681234026) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728707) (lf 130307900350669)) (node (node (lf 2886000675) (lf 15436128358) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 52233044189259) (lf 8121131109))) (node (node (node (lf 73735) (lf 3211535) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 15504007331)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 117661166649416) (lf 3959857203) (lf 3959857203)) (lf 1679437) (lf 136904835916005)) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 14832672917) (lf 62129856929839)) (node (node (lf 29140078370853) (lf 10201653272) (lf 29140078370853) (lf 29140078370853)) (lf 12685058205) (lf 999920078253867162) (lf 113643491687329514818043960))) (node (node (node (lf 630801) (lf 3473689) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 102265856147496) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 130307766132901)) (node (node (lf 30238247673875) (lf 3359055) (lf 30238247673875) (lf 30238247673875)) (node (lf 64324987297813) (lf 136353804124246) (lf 64324987297813) (lf 64324987297813)) (lf 5302214727) (lf 61030076604459)) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622761) (lf 119311441748167) (lf 140203773452463)) (node (node (lf 1368103) (lf 1106016) (lf 1368103) (lf 1368103)) (lf 12819325103) (lf 16980353181) (lf 2072701))) (node (node (node (lf 385041) (lf 3408169) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 119858847760436) (lf 15906218149) (lf 15906218149)) (lf 1646665) (lf 128108608643271)) (node (node (lf 7896026202252887867526) (lf 3473761) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846777897163571364) (lf 16912449632) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750412361) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665754) (lf 66526963769417) (lf 1007735)) (node (node (lf 127005875314855) (lf 10201735192) (lf 127005875314855) (lf 127005875314855)) (lf 12819341489) (lf 122610245099679) (lf 8523849849)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 15436226662) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235326147) (lf 7181492323)) (node (node (lf 1319057) (lf 3473719) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328519691929477186) (lf 66527500754985)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091735) (lf 138555109113976) (lf 105015777091735) (lf 105015777091735)) (lf 14430134419) (lf 139104127590605)) (node (node (lf 11476967587) (lf 1089648) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 104576584825608357357961290) (lf 7852564533))) (node (node (node (lf 1122439) (lf 3326223) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 117657945423896) (lf 58827831894059) (lf 58827831894059)) (lf 13758963909) (lf 1876069)) (node (node (lf 29138736029715) (lf 3162439) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405043) (lf 126457259802696) (lf 12282405043) (lf 12282405043)) (lf 13758980293) (lf 136904835915945)) (node (node (lf 2214830101) (lf 3449251) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 120960373522580) (lf 69826438324327)) (node (node (lf 95119098552483) (lf 12080701492) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 1810525) (lf 16711876792))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 11275075624) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 1062977070778040484)) (node (node (lf 47832447000599) (lf 3424599) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568007182266614972436) (lf 125358956118106) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 7449862223) (lf 109412288176133265261412394)) (node (node (lf 2080595991) (lf 1105925) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 999917878962176198) (lf 7584211053)) (node (node (lf 56628003282983) (lf 15436144742) (lf 56628003282983) (lf 56628003282983)) (lf 12819292319) (lf 53332690034767) (lf 16980476092))) (node (node (node (lf 9961593105864873607174) (lf 3522857) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485877768) (lf 128108608413863)) (node (node (lf 31338296188951) (lf 3375461) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163456660) (lf 15301738596) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912858317001) (lf 62129722712165)) (node (node (lf 53328528793625) (lf 12483338298) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648939) (lf 14564384969) (lf 1007715)) (node (node (lf 127005875364007) (lf 12080783412) (lf 127005875364007) (lf 127005875364007)) (lf 12819243169) (lf 140202699579551) (lf 8523817057))))) (node (node (node (node (node (lf 286725) (lf 8121098337) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 104466222547104) (lf 1144036915261587614)) (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 102266795671606) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 84628054252200188107194376) (lf 3539301) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 65424767508503) (lf 15435956326) (lf 65424767508503) (lf 65424767508503)) (lf 6107619411) (lf 68726792478797)) (node (node (lf 10805829785) (lf 14630469637) (lf 10805829785) (lf 10805829785)) (lf 105015911211163) (lf 136903762043033) (lf 679987))) (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 128104984289447) (lf 16643981329) (lf 128104984289447) (lf 128104984289447)) (lf 15235375299) (lf 106993846205060452603936802)) (node (node (lf 82814444134824463330082835) (lf 3391803) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126800) (lf 125356808634426) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 120410416439491) (lf 66527500738633)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 14564352149) (lf 1135037413930401964)) (node (node (lf 12013887651) (lf 17046683653) (lf 12013887651) (lf 12013887651)) (lf 16980091067) (lf 122610379350227) (lf 8523800679))) (node (node (node (lf 79791760533807327459983364) (lf 3162391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 128653061865496) (lf 129204361732267) (lf 129204361732267)) (lf 47833655337027) (lf 107598678058756990325784612)) (node (node (lf 12147925139) (lf 3408201) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 139651399532616) (lf 12282388643) (lf 12282388643)) (lf 15906513101) (lf 136904835670185)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 103367511432038939215151174) (lf 110621361578709332299202606)) (node (node (lf 125906229436579) (lf 13422362631) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148511) (lf 12839492374438441746460) (lf 8389615675))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 57731273252903)) (node (node (lf 100615582834835) (lf 3391835) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996995749) (lf 138553095848026) (lf 103915996995749) (lf 103915996995749)) (lf 16040730831) (lf 131407546245291)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 1777753) (lf 62129722499121)) (node (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866551) (lf 53332690001951) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 14630469649) (lf 57727649128487) (lf 57727649128487)) (lf 4765294659) (lf 6510321745)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 12214599734) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 119309428007061) (lf 3457383) (lf 119309428007061) (lf 119309428007061)) (node (lf 65424633159703) (lf 15704391786) (lf 65424633159703) (lf 65424633159703)) (lf 6107586579) (lf 68727060930605)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 136903761928345) (lf 1728691))) (node (node (node (lf 1351813) (lf 3260685) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 17046683665) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 15369789603)) (node (node (lf 10403111059) (lf 3244349) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 136351925076026) (lf 797232803100295312) (lf 797232803100295312)) (lf 981897982156300482) (lf 66528037642281)) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 14832836805) (lf 62129856929895)) (node (node (lf 29139809902627) (lf 1105937) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 122610245066955) (lf 7986798647))) (node (node (node (lf 7379454313395251101828) (lf 3375385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 56630687899719) (lf 128108474425509)) (node (node (lf 12147990677) (lf 3539273) (lf 12147990677) (lf 12147990677)) (node (lf 6863008549520194945170) (lf 126458199326806) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 12684861589) (lf 3441021) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 103367511432038939215052822) (lf 140203773485263)) (node (node (lf 6641602578041397330052) (lf 14630469639) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672799) (lf 139103053766861) (lf 8255266907))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 8486430125394151096454) (lf 108203214755541699262988326)) (node (node (lf 118209782145171) (lf 3178845) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 15704342624) (lf 103916265447573) (lf 103916265447573)) (lf 14966972615) (lf 131407411765419)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 32439015923739) (lf 66526426882121) (lf 958563)) (node (node (lf 127004935774371) (lf 17046683655) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 69825364418591) (lf 17114579134)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 89464347790445215167578120) (lf 15301640209) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13356277955) (lf 1859683)) (node (node (lf 401425) (lf 3359031) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 12214730806) (lf 12819226791) (lf 12819226791)) (lf 58829979639883) (lf 62129454243913)) (node (node (lf 7969822190145161576584) (lf 3391851) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93696104730989123407757334) (lf 16643981424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1728659) (lf 130307900350637)) (node (node (lf 3422871587) (lf 15704342533) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 51133398278219) (lf 8121131061))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13758931139) (lf 15772442819)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 119860189937736) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 128108608659657)) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136281) (lf 120960776290500) (lf 69826572574823)) (node (node (lf 55528357437477) (lf 11274616839) (lf 55528357437477) (lf 55528357437477)) (lf 16980091061) (lf 999920078253801626) (lf 136904835801273))) (node (node (node (lf 237573) (lf 3490073) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 109962437656616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217821732469624815622) (lf 128108474179749)) (node (node (lf 47830433718291) (lf 3408207) (lf 47830433718291) (lf 47830433718291)) (node (lf 93089501971846011145191444) (lf 138552827412566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449731147) (lf 109412288176133265261609034)) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 122610110881991) (lf 1076488969238724782)) (node (node (lf 30239321546787) (lf 15301640199) (lf 30239321546787) (lf 30239321546787)) (lf 12819325087) (lf 1135028616763637916) (lf 114852565098911132447113276))) (node (node (node (lf 647185) (lf 3424553) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 12080382004) (lf 15906349229) (lf 15906349229)) (lf 44535120453701) (lf 128108608643239)) (node (node (lf 7896026205551422750854) (lf 3490145) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163571348) (lf 17046683744) (lf 846777897163571348) (lf 846777897163571348)) (lf 62128917192783) (lf 1062978719843958954)) (node (node (lf 14966841503) (lf 12214255621) (lf 14966841503) (lf 14966841503)) (lf 94905178115550791936065562) (lf 53332287234073) (lf 974947)) (node (node (lf 100617059360931) (lf 11274616849) (lf 100617059360931) (lf 100617059360931)) (lf 12819341473) (lf 140202699612367) (lf 8523849841)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 15704342545) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 6913024067)) (node (node (lf 1450129) (lf 3506487) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 57731273269289)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107859607) (lf 139654620758136) (lf 101717107859607) (lf 101717107859607)) (lf 14698569923) (lf 139104127590573)) (node (node (lf 12013838499) (lf 16643981317) (lf 12013838499) (lf 12013838499)) (lf 11658900734477227884572) (lf 104576584825608357357961242) (lf 8523817079))) (node (node (node (lf 1237127) (lf 3358995) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 119856968712216) (lf 58827831861283) (lf 58827831861283)) (lf 15369576645) (lf 64328208785445)) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 128656283091016) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 128108608430249)) (node (node (lf 6241361941) (lf 3473785) (lf 6241361941) (lf 6241361941)) (lf 11511308765289750265880) (lf 120960776175764) (lf 61030076833871)) (node (node (lf 99517145063587) (lf 12214255623) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 53332555817037) (lf 136904768684216))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 125355600674856) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 1044961022799544484)) (node (node (lf 47832446984211) (lf 3473751) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568025198314593222676) (lf 126458467762266) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 100949364644900102929465414) (lf 109412288167125515646877738)) (node (node (lf 6375596059) (lf 1089543) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 999917878962176150) (lf 62129856946257)) (node (node (lf 56628540153895) (lf 15704342535) (lf 56628540153895) (lf 56628540153895)) (lf 17114325175) (lf 69825498701915) (lf 16980345020))) (node (node (node (lf 1302673) (lf 3162411) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 12080513076) (lf 4228259887) (lf 4228259887)) (lf 99135754527527676485861384) (lf 131407143297191)) (node (node (lf 48930482233367) (lf 3391845) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 136354743648356) (lf 1499191) (lf 1499191)) (lf 941365585509941392) (lf 68727060930667)) (node (node (lf 53328528777241) (lf 13422362629) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648923) (lf 16711885015) (lf 1007699)) (node (node (lf 6715398561535624495238) (lf 12214255633) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12685025441) (lf 1144036915530088654) (lf 8523751521))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 13422960712) (lf 26940786663461) (lf 26940786663461)) (lf 104465954111648) (lf 6510338141)) (node (node (lf 1695879) (lf 3244337) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 1071983720075411622)) (node (node (lf 101715094462613) (lf 3359079) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307680279) (lf 136354877866086) (lf 34638307680279) (lf 34638307680279)) (lf 5839151171) (lf 68726792478765)) (node (node (lf 10805813401) (lf 14630821978) (lf 10805813401) (lf 10805813401)) (lf 102816351084699) (lf 16711885001) (lf 111830139851395718072385586))) (node (node (node (lf 565253) (lf 3178765) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 16644186232) (lf 128105521160359) (lf 128105521160359)) (lf 8338874188302428700867) (lf 15504023779)) (node (node (lf 10134659219) (lf 3440955) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 126456320278586) (lf 11879702701) (lf 11879702701)) (lf 129206509461699) (lf 66527500738601)) (node (node (lf 102814874558611) (lf 3506545) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 14832787653) (lf 9298226494919463764140)) (node (node (lf 15235113123) (lf 17046741118) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 122610379350219) (lf 8523800663))) (node (node (node (lf 110512261243017) (lf 3211543) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 10201464856) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 107598678076773038304034852)) (node (node (lf 99516339658901) (lf 3424585) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 119861129461846) (lf 12282388627) (lf 12282388627)) (lf 14832738501) (lf 1049465172316979368)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 12416639145) (lf 103366625961301253300994070) (lf 140203773485287)) (node (node (lf 99517413531813) (lf 13422878792) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 14832853197) (lf 8523833451))) (node (node (node (lf 1679493) (lf 3522851) (lf 1679493) (lf 1679493)) (node (lf 12684992683) (lf 138549740404776) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 108203214782563847118798918)) (node (node (lf 100615985504407) (lf 3440987) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996995733) (lf 139652607492186) (lf 103915996995733) (lf 103915996995733)) (lf 13893198023) (lf 130307900334251)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 53332287348809) (lf 111225344864161882050265136)) (node (node (lf 88859811120682653817520134) (lf 16644104312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 140200551866543) (lf 52232909938767) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 14630920282) (lf 31339370061833) (lf 31339370061833)) (lf 5033730115) (lf 6510321697)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 125356540198966) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 57731273498697)) (node (node (lf 6789122479188201341064) (lf 3506535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93696104730989123407855654) (lf 136355146301546) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1761491) (lf 68726792429645)) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 1117012018962432152) (lf 15168323762))) (node (node (node (lf 1613957) (lf 3293453) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 17046839422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953832472922519257092) (lf 15772475619)) (node (node (lf 12013723795) (lf 3309885) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (lf 1053955576194228418) (lf 62129453998121)) (node (node (lf 120409073868947) (lf 3473779) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 14832836757) (lf 69826572574827)) (node (node (lf 55528088969251) (lf 1187975) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 122610245001371) (lf 7986667575))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 98967321215016) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 130307497681093)) (node (node (lf 6641530511650192507012) (lf 3260747) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 128657222615126) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 61030211084363)) (node (node (lf 14832345237) (lf 3539325) (lf 14832345237) (lf 14832345237)) (lf 136901614297257) (lf 103367511432038389123694614) (lf 140203773485231)) (node (node (lf 8412490009117514285188) (lf 14630838362) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732696719070832476190) (lf 139103053766813) (lf 8255266875))) (node (node (node (lf 918828892453732484) (lf 3260711) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 109963242962996) (lf 15906250925) (lf 15906250925)) (lf 8486466157489772093574) (lf 108203214782563847118569510)) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973625493) (lf 917600) (lf 101716973625493) (lf 101716973625493)) (lf 16040714439) (lf 1071986469458690250)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 67623924883483) (lf 48934106505241) (lf 958547)) (node (node (lf 100617059377319) (lf 17046757502) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 122610245099727) (lf 140203706269886)))) (node (node (node (node (lf 1335443) (lf 3326211) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 15302008932) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624713411) (lf 6913040483)) (node (node (lf 663569) (lf 3408183) (lf 663569) (lf 663569)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (lf 58829979607107) (lf 62129454243881)) (node (node (lf 7969822190145161560200) (lf 3441003) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107957927) (lf 16912449648) (lf 101717107957927) (lf 101717107957927)) (lf 14698602707) (lf 139104127639757)) (node (node (lf 87650737709102135901454371) (lf 15704563818) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504349) (lf 51133398212635) (lf 8389566565))) (node (node (node (lf 319495) (lf 3260687) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 15772442787)) (node (node (lf 7748434236364146507923) (lf 3490115) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 13422559304) (lf 3959873587) (lf 3959873587)) (lf 6241755211) (lf 128108608659625)) (node (node (lf 981886983952621714) (lf 3375481) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339638497305) (lf 120960776290452) (lf 62129856897103)) (node (node (lf 55528894308389) (lf 11275395112) (lf 55528894308389) (lf 55528894308389)) (lf 16980091053) (lf 990912328639266970) (lf 16712007896))) (node (node (node (lf 368645) (lf 3522841) (lf 368645) (lf 368645)) (node (lf 1053944579064430763) (lf 117659019165736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217821735768159698950) (lf 130307497435301)) (node (node (lf 30238650343447) (lf 3359063) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 139652339056726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6375989319) (lf 109412288176133265261609002)) (node (node (lf 2214846487) (lf 3441023) (lf 2214846487) (lf 2214846487)) (lf 16711622837) (lf 122610110881943) (lf 1144045712696787118)) (node (node (lf 56627600613411) (lf 15301927012) (lf 56627600613411) (lf 56627600613411)) (lf 17114325179) (lf 1826911) (lf 139104127525053))) (node (node (node (lf 647199) (lf 3457321) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754527527676485877828) (lf 131407277777095)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 828761849185206420) (lf 126459138850916) (lf 828761849185206420) (lf 828761849185206420)) (lf 62127843418185) (lf 1071985919098699946)) (node (node (lf 8191210140627843104918) (lf 12214902838) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 66526963769369) (lf 974931)) (node (node (lf 127005338427555) (lf 11275477032) (lf 127005338427555) (lf 127005338427555)) (lf 12819308721) (lf 140202699612319) (lf 8523849825)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 15704662122) (lf 101716168335525) (lf 101716168335525)) (lf 14161600707) (lf 6913024035)) (node (node (lf 1712273) (lf 3522871) (lf 1712273) (lf 1712273)) (node (lf 62125695688745) (lf 117660227125306) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 66528037642341)) (node (node (lf 50031738707987) (lf 3408241) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552530086) (lf 139654889193596) (lf 855785096552530086) (lf 855785096552530086)) (lf 14698569875) (lf 1135037413930598604)) (node (node (lf 15235063971) (lf 16644087928) (lf 15235063971) (lf 15235063971)) (lf 12685107381) (lf 104576584825608357357895706) (lf 8121147495))) (node (node (node (lf 1368199) (lf 3473683) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 10201333784) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15369609413) (lf 107598678076773038304280644)) (node (node (lf 10182836931262867980292) (lf 3227975) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 13422690376) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 136904835899593)) (node (node (lf 10805813403) (lf 3506553) (lf 10805813403) (lf 10805813403)) (lf 12416639157) (lf 1761367) (lf 61030076833839)) (node (node (lf 125905424130211) (lf 12214919222) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 68725987057755) (lf 8523849851))) (node (node (node (lf 1417361) (lf 3440927) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 1062975421309026468)) (node (node (lf 47832447049751) (lf 3490135) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447603) (lf 128657491050586) (lf 103916265447603) (lf 103916265447603)) (lf 14027448523) (lf 109412288176132714901618730)) (node (node (lf 4228112407) (lf 1106053) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 972895731106496662) (lf 7584211025)) (node (node (lf 56628540137507) (lf 15704580202) (lf 56628540137507) (lf 56628540137507)) (lf 17114325167) (lf 53332690034719) (lf 139104060407996))) (node (node (node (lf 1433745) (lf 3195179) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 1071984270166999238)) (node (node (lf 48932092846103) (lf 3424613) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772796967) (lf 138553766936676) (lf 31339772796967) (lf 31339772796967)) (lf 114912791199888) (lf 62129722712109)) (node (node (lf 10625473221738958618640) (lf 13422862408) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 14564384921) (lf 1007667)) (node (node (lf 8486285992611741450374) (lf 12215001142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 855787295642878112) (lf 1004422578034032798) (lf 8389599345))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 14362001425) (lf 22542605918217) (lf 22542605918217)) (lf 103366442483872) (lf 6510338129)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 119307817394325) (lf 3408231) (lf 119307817394325) (lf 119307817394325)) (node (lf 30239992635415) (lf 138553901154406) (lf 30239992635415) (lf 30239992635415)) (lf 5839151123) (lf 68727060930661)) (node (node (lf 725166411895472272) (lf 786437) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844221098) (lf 14564270233) (lf 1859795))) (node (node (node (lf 1122437) (lf 3195149) (lf 1122437) (lf 1122437)) (node (lf 128104984289445) (lf 16912449553) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 15772459235)) (node (node (lf 10403094675) (lf 3522875) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 128655343566906) (lf 11879702697) (lf 11879702697)) (lf 129207314800843) (lf 57731139051561)) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 14832787605) (lf 1135037413527748780)) (node (node (lf 8338730055520019054755) (lf 139271) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 122610379350171) (lf 8523800631))) (node (node (node (lf 6198790635083801870468) (lf 3227927) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204227498147) (lf 136349643374616) (lf 129204227498147) (lf 129204227498147)) (lf 47834058006599) (lf 130307766132963)) (node (node (lf 10537345173) (lf 3457353) (lf 10537345173) (lf 10537345173)) (node (lf 12550824099) (lf 14362083414) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 1117020816129196200)) (node (node (lf 12684894365) (lf 3391869) (lf 12684894365) (lf 12684894365)) (lf 12416639129) (lf 103367511432038939215151126) (lf 131407411994831)) (node (node (lf 125906229469349) (lf 14362001415) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 16980353243) (lf 8523833435))) (node (node (node (lf 1417373) (lf 3162407) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 108203214782563847118798886)) (node (node (lf 118208171548823) (lf 3473755) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 15301640288) (lf 99517816152213) (lf 99517816152213)) (lf 14966972619) (lf 130307900137643)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 66526963769431) (lf 974965)) (node (node (lf 88859811120685952352403462) (lf 16912449543) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866527) (lf 69825364451415) (lf 17114710238)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 786449) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033746499) (lf 6510223393)) (node (node (lf 139273) (lf 3506485) (lf 139273) (lf 139273)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (lf 50032947060803) (lf 57731273498665)) (node (node (lf 7969714099905612644488) (lf 3539303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104730989123407855638) (lf 138554169589866) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1794259) (lf 139104127639781)) (node (node (lf 6644080675) (lf 15435874309) (lf 6644080675) (lf 6644080675)) (lf 855786745484361882) (lf 1794139) (lf 8389599349))) (node (node (node (lf 1105927) (lf 3162383) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13490495683) (lf 15504007363)) (node (node (lf 14161207443) (lf 3277119) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 139650460008506) (lf 3691421747) (lf 3691421747)) (lf 1053962173398221003) (lf 66527500509225)) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 14564237461) (lf 62129856929871)) (node (node (lf 55528894275619) (lf 10200743943) (lf 55528894275619) (lf 55528894275619)) (lf 12685058221) (lf 999920078253867210) (lf 2039929))) (node (node (node (lf 368657) (lf 3424537) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 100066832859176) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 14362214486) (lf 33538930286629) (lf 33538930286629)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 14832607389) (lf 3359103) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 122610110882003) (lf 140203773452495)) (node (node (lf 8412526040113556504708) (lf 786439) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325111) (lf 16980353229) (lf 8255135803))) (node (node (node (lf 253969) (lf 3375401) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 117659824472116) (lf 12684992677) (lf 12684992677)) (lf 8486466157489704943750) (lf 131407277777123)) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 16643981408) (lf 103915996881045) (lf 103915996881045)) (lf 16040845519) (lf 1071986469458690218)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665770) (lf 66526426882073) (lf 958515)) (node (node (lf 127005338443943) (lf 10200743953) (lf 127005338443943) (lf 127005338443943)) (lf 12819341497) (lf 140202699612375) (lf 140203706269886)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 15435874321) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14161584323) (lf 7181475939)) (node (node (lf 1187977) (lf 3424567) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 138550679928886) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 66527500755017)) (node (node (lf 1269787) (lf 3457387) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 17046683760) (lf 101717107957911) (lf 101717107957911)) (lf 14430134467) (lf 139104127639725)) (node (node (lf 11208532131) (lf 917509) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 52232909840411) (lf 8389566517))) (node (node (node (lf 581639) (lf 3293455) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 109961363914776) (lf 58827831877675) (lf 58827831877675)) (lf 15369543875) (lf 8634112179769926238370)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 125357748158536) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 136904835915977)) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 118761350267028) (lf 62129856897071)) (node (node (lf 55528894341157) (lf 12080021511) (lf 55528894341157) (lf 55528894341157)) (lf 16980091037) (lf 999919527894007962) (lf 16712007864))) (node (node (node (lf 630789) (lf 3162395) (lf 630789) (lf 630789)) (node (lf 1053944579064422562) (lf 119858042454056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 113812943986883) (lf 1062977070778040516)) (node (node (lf 47830836387863) (lf 3408215) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 14630518874) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7449731143) (lf 109411845445267746617638954)) (node (node (lf 4228128799) (lf 57349) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 122609976533143) (lf 1144045712428351662)) (node (node (lf 30239724216359) (lf 15435874311) (lf 30239724216359) (lf 30239724216359)) (lf 12819292335) (lf 53332690034775) (lf 16980476124))) (node (node (node (lf 647215) (lf 3506473) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (lf 99135754527523827993837576) (lf 131407277777063)) (node (node (lf 13745439023113) (lf 3342691) (lf 13745439023113) (lf 13745439023113)) (node (lf 846776247694688404) (lf 128658162139236) (lf 846776247694688404) (lf 846776247694688404)) (lf 62128917192777) (lf 1941613)) (node (node (lf 1318945) (lf 12482723845) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 66526426767385) (lf 974899)) (node (node (lf 127005875298467) (lf 12080021521) (lf 127005875298467) (lf 127005875298467)) (lf 12819308705) (lf 140202699579599) (lf 8523817073)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 92919941079177) (lf 917521) (lf 92919941079177) (lf 92919941079177)) (lf 15235342531) (lf 7181459523)) (node (node (lf 1543675923) (lf 3227961) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 129206375243971) (lf 62129454227529)) (node (node (lf 10404224882845128286226) (lf 3441009) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552530070) (lf 14832836819) (lf 1135037413930598572)) (node (node (lf 11476983971) (lf 16912449541) (lf 11476983971) (lf 11476983971)) (lf 12685107373) (lf 104576584816600607743361050) (lf 8121147479))) (node (node (node (lf 1630343) (lf 3178773) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 125354526933016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412634141899923931268) (lf 107598678076773038304280612)) (node (node (lf 10268876947) (lf 3260743) (lf 10268876947) (lf 10268876947)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 10537361557) (lf 3539321) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 48934106488855) (lf 69826438324303)) (node (node (lf 99517413499043) (lf 12482723847) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 53332555816989) (lf 8389615723))) (node (node (node (lf 1679505) (lf 3522847) (lf 1679505) (lf 1679505)) (node (lf 7315365933) (lf 128654135607336) (lf 7315365933) (lf 7315365933)) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 84023517546408279781031942) (lf 3539287) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740197) (lf 14630649946) (lf 101716973740197) (lf 101716973740197)) (lf 14027448519) (lf 131407546245347)) (node (node (lf 86441664369572614550798358) (lf 139269) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16711622825) (lf 999917878962077846) (lf 7584210993)) (node (node (lf 56628540203047) (lf 917511) (lf 56628540203047) (lf 56628540203047)) (lf 17114325151) (lf 53332690001999) (lf 139104060407996))) (node (node (node (lf 1695889) (lf 3260715) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 128107668906183) (lf 1071984270166999206)) (node (node (lf 84628054252196339615170568) (lf 3457381) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930775) (lf 139653278580836) (lf 34638441930775) (lf 34638441930775)) (lf 114912791167120) (lf 68726792478821)) (node (node (lf 10625756950164884652048) (lf 14362001413) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911276715) (lf 136903762043081) (lf 811091)) (node (node (lf 8486322024707362447494) (lf 12482723857) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 104466222612656) (lf 1144036915530088606) (lf 8389599329))))))
set_option maxRecDepth 524288 in
private def p2223141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22241698ba1973e25ba267c025003e133a5cfc355173b15ec3dc4b918766101a43fc20b04fa01544af800312ae215c42c885b100e202c4098831108a21a443f8079047e2e445cb896e97370ae41a18320972f22044308b97053605dc02a805312be2e660bf82a306aa200420383b3133d2e5e5c9899a972b0ecc3ec4b939102218402a805312be05fc40182a29723074407d80f9019e00940118021003e0b4c44388891042206448288c3126e2e2c06c830b03b625fc4c78b8d13362e3c4bd84cf88ee133c23d4b8f88c21adc2bf86810f0e15725c6c7930f612e2e001800112ae037c0f387a9089e186439d8664847b015402980030002047c11e885b123221fa5c4c2b1072e0b525c3c2af0652076c16c866b110e2e164a889049707185431f4b7589762dd25c0c50d0af6156a5bcc4ed16f12dfe3a884ed01192df630b86f90da92dee4a8891096f30a5c04646e78e562ba21bec37d15d61efc57886e716ef0e8c3ed4b75897a1f5a373c37d15d61f1457987bf15e21f2c56b8a1113a226242e585cd00da0eac3738b750fd62d842d3824107152dd61f383e501191b9e37382c913a22624163801b0f160df457587cb15ae1f1457985f3094616dc1c087ea8dcf0df457587bf15e21f2c56b85cb142226242e6806d07562dd4373838696eb0df457587c507aa2bca5b9c74f0fcd2dc6315878c96df23ec5b6c949126d2dae06e80db167d2da6186866716cf22645a3c92312152cfe0ee81df165b2cb400346e784ce1f6224dc4e90fcd0df659f8af109360df43738249142226245a383ad00da12ec3eb4b4789360df43738b3f0fb22bc259fc37d093609341278249142227444c487bd0f822bcc56b84a9094e12845a3801b011a01b459f812d05920f9c0a78388967f0df424d824d049e28444e889890f7a1f045798ad709522d8400d86e5825a16c21bec49b049e27444c4837d0dca1e2c5a38ad70f8e2bcc59f83d507112d8e40d88fe969f03641874b4d83b60c3259fc98913a2126c12786e5168e2b5c59f87c715e60e0c3f44b3f9312274424d824f0dca2d1c56b87c115e20df45b246e5893609341248a1113a226243728b4d15e61ef43e38af115ae04ac0968127011a2cfc38b806d0dda172c27785ae969b1b9424d824d049228444e88989169e2bc43e08ad7025604b40938b61169a2cfc03685af09921bb25a7c37d0fb61b94508898902861c5c1be87d88dcb2d3c37285b715ae1f1c3f38af2969f126c1be86e50b6e2b5c3e08b6515e11b961be849b049a093c1248b4f15ae1f1c3e08af315e21b945b18b658dc61f62372c6e50fb12d8e3f48b5186fe1e325a7ca1113a226242da8b6115e61ef45788b4f0b9a01b21bec49b049a093c50889d113120df45a88af307462bc43e08ad7168e16dc5b0c5f50be602325aec62d0f192d6e32e86570d7e072a5acc6870f692d4624d837d049e092450889d113121ef43e38af115ae0eb40368b4f8b9616d45a3c51d0a36006a24dca1113122d1c5a787870f120e3424d8b5115e61ef43e38af115ae0eb41d585b516a7172c0364b5189362d1c5a78789071a0e3c3c38a1113a226241f383e5169a02343788b5f15e21f0456b85f30b6d126e5a38b4f0f120e341c78a1113a226245a88af307ce0f94046849b094e2d6a5a7cb47142227444c48b4f15e62d845a686f516a60e341c582c705922d6400d4b5393a228445a78af316c22d3437a86ef168e26245af8b5d15e21f0456b84a7011a0f945a9838e96c32d3c5798b47142227444c483e707160e3c3c582c70592006c5ae86f316be2bc43e08ad70bea16da5afc3ad0e2d2d7650889890952127c5adcad70f822bc41d683ab00d92d3e5a38a1113a226243de87c715e22b5c5a784a916a20e345a9c2c70592006a5a8c7bd15e20eb45a94b4f8de61c5c1d685cd071a1e2c2da4b47942227444c48b4f02822d1c095812d167e2d545a68af30f7a2d4c578871716a12d5637786f504e612f40364b47969e0504508898915ae2d543e08b46969f28444c48b4f025a049456b87c115e22d5e38b87d8969f26244e88b3f16ae0b1c1c0801b169e2b5c5ad87c702da1fac5794b4f942227444c4812b024e2d0425487170dea2bc43de8b4e96af26244e88b3f14220e1c0b58b570dde1bd425e8b5900362d6c09384a700da02341388293034d2d6e56b81310f82050c3ed8af096b328444e884a9094a2b5c04687c707ca2bca5abc16b142227444c48297011a1d2c2748af316a21ef43e38af115ae049c38b4b5595ae1f045788b51142226240a083ab00da12ec56b87c10fae2bc25a9ca1113121ef43e38af115ae0eac250806c96a328444e889890de61bc43198635003604b40948ad70f8e2d3e5798b4d8e9a1d2c0464b4b90622d2602c88279016209a5a3c71715e12d163958666968720140034b418c6612a43794b3f8c6618d400d4b3d800e0164402894110492cee4a888929673241433247178e2e1c540364b37894e17cc2d74b3585760e741c44b338f260b52593c789164d2cc62308558965f1ea43324b2d80f220244a18830965720c403c4b298832105437645198a2e146400d4b2783e21a02592c4370a6d2c8e06485368bbf113c2ef84f309b52c865908ac70ae22ac2590c5670ad62ad258fcb1f15f62c143448b12963f2c7c57a869115f12c7e345869d1605) (ReplayFast.packedGroup 6 0x33c011801f00ee03644b980571336079c10c8871103222241b6897705820d2419042d385a61dbc16d436d973625bc4b0802300420ac416982d907220e5c3cc899f13160d241b6808b080e1f6438d82aa83cf25cc0e8805312be00044ab827903ce177c03c88311016216408f87cf0241079e0e88973177a09e45cd896f00a6008c01080030002255c46687670eee1ea416c81e7110e21a4410880b1142216408f88bd06dd23360e88973177a09e45cd896f00a6257c00089570bbe01e4418880b10b2047c15888bd174e0dbc42dc8211141177e266836d92c225641a4832307b20f5c046405780ee03644b9820301f603e40bb89610046007c3cf8057043221d440d893b171a1ec44b787910f1e0ae44c5899f067a0ecc20082f1080e0f5c0e482aa80af09e403b80d901f603e40ac895f12ae2e940ac805706d913ce4d184998fee265a02bc79f12e607440678057104224d45dd405784f2056402b805500a6257c002800111a223544828ba90242215c42c885b100e202c40988611102211443488cd02fe0a8c5c587350932177a1b6c2790006255c0f384f310cd01de07d80f902b2033c000895712fe0db44b980df10862124403881310da22fc03b899b178315ec5dfc3490f712ef61df8349064522f614d817707220d24203407792fe0094011801f000a000c4ab88bd0f3a01da5c9c84712f522f64b981d10046007c45e81d91726086443a881b12762eee5c6896f0572170a488c43b091522f64bf80250046007c002800312ae01de4c781e7108e01dc13c897b08aa086445cc47708a621da1b6c97f0416074407d80f902b2033c4af8025003e00144ab83070612076c0eb898f12220db44cd8b8f12f622f43b487791776206446188b8977700940118021111223ec16c864312de262c2bd86b106aa1eea45ec29b12fe263c0bb805312be00940118021003e00140008957177a01e441888331016203c42c88bd023e115423b88c11186208440c88a111122eec1b74bbd853605dc0118021099e23044618821103222844448bbd06de0b4c4bb896f073a0d542034bbd853605dc011802117770e44203835512de0b643cc898b176b15ec5d5c6b10f690db6067815901f203ec0eb830b03b624444c7897f108e25ec5d584cf06da231c3b4881b12761ec2229c81d11910db60eb830b01f603e40ac80530002133c463881b12762e343d8896f17261e443c788071316267c1d988570242114c4c9823d8e1e1f62105c1d104fa082c1b681db047a21f634a899686d716143da423d82b208f41b4836b01f2008c010801f043221c440c888905a621f44b748eb87b6268a43ec9730572179606785c3867a0c821b6c20b02b209f411e836d06d20dac0e880fb01f2033c02a805312be000c0008957176a25cc0f3886710d221ac43688071016203c40988eb10b221f44198849024208fc03c80df092617942e18687177318344cd8bb786921eda306c6ab132d170e281805700a6008c010801f043221bc43888751042206440d88e1111224ec2cc82d312de2e6c4cd879f0f6218343c785c2976b263c0e880fb01f2033c06c897f12222ec44cd8bb3971e25ec35689968c1318244c34bb18d0e1a94357898b12f618942308680922325fc4c7895f004a008c00f800512ae086443b881d1192211c4bd88b9899e11dc03c8455106621fe49988bc908f11845cb420b82b209f411e836d06d20dac0e880fb01f2033c02a805312be00940118021003e000c0008957041621fc09088b912e6211c4bf850312221ea45d3882111aa249c5d480791062202c43e823f0c321e145d5899b173625bc16987991112262c40c88c3175a2ebe4bd844b08ed2eb62c286bd0f692eae4af895717492ea63d485030bca113c2a14ba7853605dc0118021110e24d4169896f1736266c3d8878f133e2e8e19e8b909223140c4b9827d03a201544af80230042000c4ab898f03ce219c434886b100e202c407887d106608fc03c84930bca2e4c4cd8b9b12de0b4c4438889111a208440c881b11aa244449388c311fe2e8c01280230d6e2e643b387730c86262c312843b0cfe195c39486f70da52e662a184410d02184c31287850f32262a423c97304fa0744067805512be008c01080030002255c29e80df108621144238849100e202c407881310fa20cc436823f00f2079c24986190e762e4c4cd8b9b12de0b4c4438889111a208440c881b11c2241446188ff17322e8e267897a97330094011857f172e110433287670eea190c4c5843b0a1a2e8c29985b90b3122e60298159000209f411e836b06d20db443f81210416074407d80f9019e257c4ab80d90616076c5cc899b16da25bc45c8ba580f213cc4174b978a1a15e42ae48b984fa01540018453047e21ec279c8071725114e06c81db0616082c0e880fb01f2124c5cb88071172114c4bd84cf1182231c410881b11c224ec3d8876d17461664306898688a7124c4bf898f000a255c238846108a62e8c5d284f3104224d43d8879113161894359868089e7234426d898709e6265a5d2c72f132d2e8e2ec898696db008c01082d3171a2db44444b9992fe263c14d823d06d20dac0bb805500a6257c01280230042007c0028957171e25ec5d18079105e20cc403880f10c2220445e845508ee230c40c888905a62e644b74ba38046008426788c31032)) (q (ReplayFast.packedGroup 6 0x224c482830d0f0219ac220857b0c1f14342ae460d8afe1ed2304c6b9060d177e0118021055e0b641868b3b110d0c1e1ac87b684fb0f5459a412191f6199c02bc819120d00164bf800301f603e40ac80cf00a600044ab805712e6037c42188451092201c405881310c2216445f811f000a263c09087910f26262c4b786250a1a079615c878c8243008c010812112d607943cd89a307b605fc4b7827d0eee0b6213ec023003e222440c8871042a1abc5c9417f85720cf418f412183e2014c4af817f068a1fe403bc8eb064500160128023003e00144ab879d04fa25ac03b869910420854090890510ee1dac333866b103a135c464845108f6183c4c3427d80a6257c13e82ad056225bc19f831f02fe0f6c3fc89a284fb014c4af817f068a1fe44d183db063e0ae44b78bb116d9015e02b896b0f4201dc4108893061a1dbc0f2c60d0243008c00f82150f62177c43a40778046007c437860d0429015e029895f0002015c15a811f174e215a02bc7a1061a224c410893500ae01dc4c7801d12b207ac28c81ef09e625844ac81210bee17e4046412192c225642b084670cf602341ef87ec80af015c5d980779762015e0bb8961003a2e343d8896f0f221e3c4c5899f038e0ecc1a8840705f20aa406587d90e3201b2001c0fb01f20564067805700ee036413e81210efa1dec3b887690d0e25cc4b581d100a6008c01080030002255c183896f05b2221c41088d50c12150c220866303ca263c4348681101618b442c89930f9a047a185c34506450486067815901f203ec02b807701b209f4343897312d604844cd834d0f6d0486067805700ee03644b9896b02420ab40e88bb88243033c0ac80f901f6015c03b80d904fa1e7c343897312d607440ac80cf00a6257c0118021000600044ab830712de1e4c16c8887104223544938bb103ca263c4338869100e202c43088590242140c5cc85d702fd09f64b9896b03a205dc08b896112b2008c010830b13360d345cd8321064625bc156878b05820b6c1df8977101e0b4c444881911862ea44c7827d0f921f343e789a31326260c1f48b61095216da5d4c2db004a007c35c8b270882116c435c47712f5203e4b0801d07220e5c4cf87d90fb6101c26482a90ba201b213ec05312be008c01080030002255c16988871042228446a836f04fa0784434886b1016203c42c883302422ea403c430b92e625ac0e8879f06160ab45dcc34506410c2e0118021060e0c2c4b74891903e224203bc07712fe015c4b58bb913362eee3438830977307445d88bb3931e2ecc4c5869d132d2ece34386250d0211844bd86a9132d2ec6348899690db0ed4036407780ae25ac0e880fb01f20564067805312be000c000895700ee25cc06f8843108a2124403880b1026218442c886d023e0794183896f05622db44cd834d064605fc5c5c3db13462dbe3fd899696db008c010879d06171e4c5c689371292222416c430785720cfc190407792fe015c4b580fb01f20564067830706160c2403b899b16730d7c5ce48cd88821572418c35f0f6d17c61ac87ba847f2d8c446407792fe25ac0e880250046008400f80770ed21de43d88b6d126e24ec4c588191036222446382d912de08fc36084cf92f623344cb423f8a1a071c07a896112b200741a8822f045601241538579172e10ec22e8bb1011a156c299865f07660ec42f884c90ba501de07a897f12d60744029895f00460084000895700ee25dc08f8859101620c411f8bb31716263c3d881df177224dc49d80791316206440d8889118e0b64267896f12f60d441ce8bb0847f257c4ab823f167201e40ef898e80ef25fc4b581d112c225640118021003a01dc5b78bb3131e2e2c3d88935126e208440c88a111120dbc16c839112de0d445dc898b038e2ec4024822e977318545b64bb192b200740e382f10f120afc15e865b0862006a5c5c96112b200743c887930f1e2e2c4c5896f133e01240e3835117612ece4b08959004a007c00e8847009225ec5c587b11276206c463847708821a04309862516da262a5c5c7910f26262c4b781c706a208ba5b7c96b00a6257c4ab823f1672263c0ef8b6e9673009400f86b5108e262c4bd89970f221ec449d881b118e233623d84f7130d08fe466898f171608fc3b5897b0892133c460899710421cd459c407792fe014c4af895704fa0da403b8b6f80f22e9c4174b6d804a008c3c8864316de1ec203bc96b16da25bc1a880771042230449a84cf0f6225ec3c8878f1316267c0e386c1176310ec1d9865b0f120bc2468c5ef0ac108fe3608b8b0f22262a03bcb6d12de09f4029895f176208fc403886102fe23443d88937103223ec03b899317661ffc4cf4bb380460ecc3ec86f70e1e2e0c4c548d191a201dc4c94bb180a6257c001895703c6219c5d3c80710c205fc5d2c803132d2e2e01280230f6224dc49d8819103623ec46384cf12f61b044c586150c8523463c8878f1316267c43dc70f172908fe02a800310f601dc11f48cd8d6a211c4c5897b0f22133c3d888c70bbf248c49d40778e7618644828665088211245cb897a80af015c343807701b22ee44b942db92b2007416282c30035082e499886a80ef015c34381d112fe01dc4cd820b176e25ca105c1d100ee266c06781db1766263a0f3c57b0f6901de34c8bb1131d015e105820303a203ec07c817702b2) (ReplayFast.packedGroup 6 0x2efc5b0828712e50156209846a80a7014c02a8bc281f70ecc3ed40df903e21e202ac97f01fa158c0118021176225bc5df8973055e01541848b8f10e2206444482d317420e443cb8799133e21a44c540558ac6033c07e80fb06062ea45de4003927221ca000c00302b2033c00080d912e6014c107899b179e045c010801f0206213440c888909e625bc3b88bc912ee0e4402a80df0fe2268a109c3db02fd083e00080d912e6000c02980cf041e0c9c5b789a307b6084c4338323104225bc48283350f6e25ac35c88590f52263a4abc6150cc922fe4cf87f5130d216634381d103e21b0c35f898f12f6262c22587638c2a19aa109c3271182084c4b7833512d6191618087b6842723e4460886f004a008c00f8b9b060a07443db8687060225ac1098859131e1adc358897b1316265c23d87630c8319043b5864490b3009400f8585175d0c063438025003e23ac3618baf131d083e0118021003e040c428881b10ea231c180896f17920e445b789a306920f6c1ff83230536074410787b6908b0f3c5b6480b83e219fa180c0250046007c5cd834303a21edc3438b61042a25644bd40df85820f8c1c440538ad2261a002cbc710e100060018159019e014c000895706020bec06f88451016216408f88bf000a2f445e7c339179d2f46010801f0206213440c88890ee22f3e4b784f382fe0f6c2794bcd8bee2dca3b8c02300421e4c3b84bcb88c219f2002c005117d2f260118021003e040c1698499109922fe4cd88bf06012f161938b9c90af0a4c04643678af60c161a187b8860325fc001815912e60c0417f8309060a1d6c0128021003e0d9c0818851103621d446381e70d0e2d842674367804600842b18bb112de2e3c438881911120b64169879706ce015602a80530002047c42b880711520e6a5c7c563171e1ed45b0c023003e1a1c3618b6097630d543dc4ba18046008416c87b906aa25ba5c3c02300422e5c3da87b90882118434386c30d7a0d544c7896b131625bc3cc8615170d12664a488888603000c0678021003e0c0c24c83011752040c428881b118e1d6c143897b03ce261c012801f0d0e11ec27b899696df2dbc4c342878afe0a1c3da494f804a008c0108b810baa1ee43da835506be1a1c4b7896b132e076c4c786b113161e6416c8887111a208440d894f11fe1f8c3ac86448607033c0118021003e1d9c3bb87ab06061e844c7899b1762040c426881911120b645d04bb18ac614342ae898708c22ec224cc003022e2f1424c832706662e744cd4bc7929223ea24cc021003e040c425882111260c3415782b512de25dc5e3899b093209f44d14bc78af62ef25e2c56301fa2ef45e1c00513352ef6011801f0f721ed41aa835f0d0e25bc4b582af042a0c3459d886e977723d44294bb98876196a5d9c4390a652ea6002899b0ac62ea25d8c57312f52ea63da8287171f25ec2b98986850f07445c78286974f250442b4287931e1b0c0ed896a81f31b0c2f840058aea261a001c0cf01f2000c00280d9050d2e964d187c912ed2e2e16083a307110a1e4b98177130e2e2c1434b99804a008c00f87b70f721a1c2c2821512f625ac23b844b11d6263a2efc3490f6e25841d982b917360bc4203822104d20aaa143c9730046008400f85df13360d24433831f064625bc1568287133e1e5c16c8889103221c420287b70536083e111820e850f258420084050f6e0ed4143822305552e4e1d9833d0801083e107896a96db0b0418f4b61842a25aa4acc47712d6112c0f8898e90d710f4036486785720d0c18f4861911a085416dc81b10e9007625385b6800b25fc08b80cf000a0efc16d886b133621f44d1801d12ee0f14430401d92c2007459a896f0f321e5c4c5899f0746219a43ec96112b200745cf896f0f321e5c4c5899f10d22e042bd850d076e0ed42fb87b50aba01b435e86b108d6173c219853290d70b6c3c887930f1e262c4b7899f076621a64b0801d10cf1f6c3ec85cf0ba2212638d806c85b700141df897f01f603e406780250046008400f875b109225cc1a4817f063e25bc156878b05b60b644448819118615ec3dd855d0d0e110422c886a9093000c07c83051092263c0118021003e23ac4b58b9f10d121260118021003e2ce44b58b9f12de0b64444881910e221f23adc99b0bbf2e944c341f99292251a002c97f000603e406780051336177c3b3876f0eb6263c433830d12e60d240fc896f0f3221224c1c6250d6219f2433c893104221bc475896b0046007c43348eb8d7220c23adc5df0ede1dac3b38005133625fc00180fb01f21d6c43048bf978225fa3adc023003e0c34449882110de1d6c4b5887d90fa08523adc30d1132206c4858893104223e446080250046007c5dd866706be1edc36186bf12f6262c4cb847b0eb619022efc97f000a266c00180f9019e177c430cbc112e514662bd87ba83f325844ac801d173605fc0fc81f707b2146404684670af615723b8c2b105b1177e0118021003e177c3b987770f56263c3b8896b10c221a64b782d9111220644388867842a204e34381e68ee31ae42bd835f0f75177e2ef896f167225ac3b8898f10260c343c0886186aa218434387b690c30094011801f042a21c440c88fb0c8621264c5857b10871ac43dd48138046007c449882110de0854343880f86aa1eda3b8c87d0046007c10a886f1042))) (q (q (ReplayFast.packedGroup 6 0x16a61038a250352026c04c80970b5227e40da89f506be08cc35c840514321e8c3d58a2d07b627f22d4c35517f60c4e04d80990f5a1e945cc42078ac604e440c8907126e06a450e809b01322ebc10389f506261e6c3d08a2d13fa0d142d443138f22185c189832717421ec2189c09b0132025c114823303a21a1c3d88407076627e41968ba513fa28b40f88a1905d71ce433342078f22026c04c81b50d4a27e41d982070f620c9c20342078766026c04c87a113fa0cf42034139943a185c47d8929128e2f844fa81b513f22f3c51287910d4a2ffc3cf8bf702720e44175833d07660e744fe8a2914021efc37f8bf30c7a1f4c2808c0482732f844fa8bf7036a27e409c835313e104e65e78a250f22158c5ff879f17c227d43528bf7064e1ec449e881d10a624d44108893036a27e40d689290352287430b89a912c22ff417b82ad05722fbc4fe85050a0e036418880070626081c4028101100e04e441f4c03885618f25fecbe113ea06d44fc8bf717fe2f3c51287910ac61e7c35283270f6224d44108893127a207442980b7062603645fe4313864e1e7c2b1809b013203fc103833d13fa0c4c1df840297ff06a45f089f5036a2f3c5fb8a0913ea2894352879113f2287430b856300fe017c2868a1118061ffc51483b30fb614ac2e3852d095e2ffa602c5b9084e14e2601c3270f621e845fe4bff944a27d449a8821120a2ffc600c3b305ed2ffe4d689650f120af415f82b9003627f421287a10882119450c81db0cd52ff619e89fc97ef2f3c5128baf17c227d40da89f903522fda5f4c2bd057e006a5e7cbe113ea06d44fc88fb03522fa41aa8bce97f715ec5044bcf8b0a28143538bcf0f2a28a45fbcbf50a5a2fdc5fcc3b305e12fde17287da97eb0ecc17c4bf1912625444254bcf943a185c5e74bef85722fc43d689fc97d328845f089f5142215ec504863b036a27e449481a9143a185c31c805f00ba1c845f48bef13fa1eb45f8835510020bc451483a914022fce3e682b50f092fc615682bb0f0a1f345004bef94220d0c15c82f50a5a2fb63eb8beb900228a25f4ca111412140c5068be7900228a45f2c5c70fad2f860d4809b012e2f8450c8bd3144a1ae41af823297c71e4430b86f90d3a18f25e7cbcf0c7920264a1880896972d2c03c483f907e02f25f0c63900fe01f402f805d0cc22884390875317c22f445124be1944201fc03d857b142220044a78a290fce1f5c5efc5c70bf92f760ac8474974b026c04c832d17492f6e05d82d697b31e743d84bd7979e18fa5eacbd314492096412805897a728845e8c80314212f3e37c8a2097930f542014bc394222ef6514880114412ebe51487ff14212d0e4038b429753112c2a14ba58b5227f25d0c69d14412e664fe8a2d0b530f6c20244218f1a10844ac85a90fad2e3e11b823b0b36166408c811d092a124459e4b878a1e16c25b7c0ad01d92db60f8823090db0edc4364b61898612fc32b4b53868a0c724accb75095522f63f387eb07be2de243cc879117a294c3508ab6917b1ab434f8a5a90b321644da8a6114a60234349874f14b9216645e86ad0d36278442c8b02917b271455e808d0d2a1d3c55c487990f22be2457c8af0e321c6c45e494f94421fec51648d98d0e00ac016897d0d361a9c4c8898d117f189432d48bd8b9a01b445cc3b70fb522be3eb87d9076a1732450c3350082040a43ec57b15a921e655e86a714c117362e68b5290eb0f6c3f5487387660bca434c45f0cf9219e3c3853690b31d3c04648518afa183a41cc2a90465207e49188c6902f09bc036477d86b61eda3b8c3270f6d00064cd800112ce1d6e1b086458b121ee22efc95111f113ce49c88d8899f254446a447786b61ee21b6c5830f710c0e5c288f8860320d448c88ae85a7074433642878896199207ec6270f190006000875a80ef0aec1ce82f080a701e440b88388003014c06780fd01b225cc000828712de01dc19382d280ef25cc143896f0efa1da4011802105b2222440c887111860d244228b9912ee07443e48076850f219c1a1884507b62e92000c0fd00a60004193828712de0b4e19a896b004a008c3db830111d61a1c35f88c3131e262c40c86150f3223ec3214287819e03f406c897300020c9c07a898710ce0f6c4d183d907ae0ae44b087f5133e0ecc2ef82f3028a061a0bfc39706e1056648289511181000600f802100a6033c07e80d912e600040ac8349050e040c0bf896f130e0d243db868702ee21144bb8025003e0b4c3b3876b0f32262c2c286bf0d6225ec4cb898f09ee112c23d88c11186208440c8905111219ac0e8836c85a70d24422897705621edc34380230042007c16c88871112208440c88a110e2230c5cc864503a225ac1918219077e22f41b8417f81fa03644b980cf00a605641a4801f00420a1c081817702fe0f6c1eb89a30bbe22fa143c025003e214440d88c70f6e1a1c2c284ce82b32efc4b940fd80a6033c4bf8159178a15ec3be87691742223440d80fc82b325fc5e28158841f0c9c3dc415992fe15ec4bf8053019e2efc4b9820f13461e9c0ac8309177e25cc0128023003e14345c3855d0f721ed44bd844106be1a1c4b588b90429083e5d8896f177e25cc15780fd1036223443e8ba082b32ec44b78bbf12e60abc3d3894f177903f63da86870a1a15742208025003e21d4463847712f6) (ReplayFast.packedGroup 6 0x31343d387ad15a9313654387a51531312e54187ad1539312658487a51595311e0fb8324988b01a403387209887143c2e387db18832e1c2d7827302822dd40364c3f82de05cc5c04c3d81b215b42a44c3b8ba2173c0364c3987b2039418f4c37805a196a494c9290f0930d630c8b6890af00f442b4c33805200b429b4c3185620abc5414c2f8a1a15ec29a4c2d87d617e43f54c2b836a30945fe4c2982de1582210c01700321082613c6150c2e2c025f9c1410b6926a63d68bf3135220124a0c005042920be4a0882e984b08fc16a4c23882a12b2181c665060618f2610c7851352150a60fc029005a14e260ec2b105a9306e1f1832498171ea46054c198bbe150a60bc2af169d3056344863c98272ebc3c64be992ca26b45f449118b0a24425d0c2c10f19201e4038a2891fb24e447e41398272171c5e1484f9272213a464cba11191231649c88c4920b15e4482489d91662272608c0b1025d23ee31281e48273284409c88fa9817150c33285df968e236a210c2cb0f1904e66088c0b027210841898a2d0f6a1a1c3f387b90fd628546098a1911fe25841af89fd13f227d43d585de9827017402f87450e420fbc3ec4c1180b6017c2e94c0b80b6017c60585d2981f1ca437649118d7a027404b89109817302c2108a110fce253a490c923124130362b2844b09ee11d2605c139084201f403f8bd3144a302c6068bab0ead30363ec87b907de1faa605c07d00fe1c3c5d5875297eb01f403f86270c4a1d4a5f7c50d0ab12f3e31281c70d6a196a5d1c6f912152e465d2830e92c3026c04c83551721242e30b863e86130c2433648c7861e2dac1864833906601e2429c333067227f45d189f88273283402d805f1422174c29689611422147c21089f117a628942bd8a090a06175c09c894e85c71ecc20241398af628242c28a050ac61f9c3f58729144213dc5e788530f6e04e450c87a90896150c46d8923118e242c23c8665008218544fa86bf142904e63db805d00be1d14358866f142a1c843c681390fb21e644fc82e317e9214e1df857b1412158c47f83d513fa280440282b511ba2e844294bcf8b0a281434986ad143223ac4fa49618b1223ea479c8f511e524162868b3090a71eb4193836110a60c3a47fc09b01320f6c466c349080910865e1842100fe01ec5ef488d85760e2240cc0c90229108621088191119224e06f8218911b28a451687f51421206603f807b0b8e1802210c05f00b617bc2e98421103227f45108a111782222240cc7670f421eac5128a190af620643da86b913e91086510805b00be17bc2e98a11181a1084444c80314492086395881d8c321992210c50d00fe26b402d89650af61ee43da842113ea0d8c36186bf06b20d3435c881d0aba01542358537002e033240ec07b135a017c4b280ed002e029421f8536884315ec3da86870f720c9c5108a110a1a016c4b288191432108450a86bd176228144fc84f706920d844fe89f103b60abc2b98041103a08540d48889104223046084889943201fc4d6889318160c443098619019e28742ae870f00aa197240ec86f10ee208440e889311920c4423c80cf1199108650c82030f6a1a1c3dc8a210c721b142108bb113f206d444487e90bbf1854193834907de27f43ec81db055e1bdc60585df17f922264fc8327013602643f28349080627f41c882af05a9206e1c886f70fb110863438c0f111a206c47f88871042241430a809d012e06d45fe86430dee1be42138a1d090610842208960903315ec3da86870f720c9c5108a110a1a016c4b28bef0d62281450a84f706922ec41b089fd13f227c40da82af0ae601045e788891032230c608c47b08f2109c22085370aba02940664bcf8136026402f805d12ca0b5416c8391016e1f6420185370e421f9421f841516ba00645e74c05816e3012606ca21142214345e98a250af61ee43da8c0d142a1e64607cbb113f1303634383270ede1dac35886bd0d7e286450289f509ee2ec44fc834906c227f44f881db0ae601046058821109621bc460821508f20b4422080ff019e1572605c893120a0c3433383bf18131ca43f44c0781860bda428c0e910a13016213853697ff2e643c64bfd8f3206d45c14bfb8bbe224a374c6e9071d2fde2c1847697df027404b84610d6e15fc2444be783b6199a02bc1db0f0a199c02b8928912f24e444b4be192aa242649c890897af18b43764ba3813602645d14bcf8f1201f402e87e90dea0dfc1284baf80ba25940cd81ca974b23745d0c8f5113523ee47d8a249733005400b86369353235c4a4892882731a1c09c48fb90062882402c7ad100923562678934900b03642a344238f5a036441088d50a8d108603f807d00ba1fa43f387d90fae108c1ba82510346069421086ec884701fc02f86f10dde169421184aa827304e44a3431391f6284209ccbc30272287430b8bd700ba18e402f87210fae288447c882111aa1ecc2b185890b8e27c45068503062620124b0c7290cc9251e4a78a1091f71fec5104805942214f403f807b17ce28342fe85d710ea151c06c89fc8b5318dc3c642078d3e288209cc207144a04e41af835513ea06d44fc4139943a06a430b81391032241c1038a250b5220144fa81b513f2026c04c840707662f0a429c0d913e120fe510880790022842402c09b012e08a411981d10d0e1ae45108b451431)) (q (ReplayFast.packedGroup 6 0x9c40e544fb96c213ea4acc70f12b230ec3eb42eb83b60baa66ec50b0a12046c59649598e36189c3ec826f04ca197437786f3086e13a44ac4cdb8042008c16c4cd9914a23945c7836e99af112c6054cd5878a0c3a669c4ed08d1334655d897d140a3302667c511086e1092666c6250cad21064ce8a2519822c32408c8111081332e2c48cc9869e1ee2663c11d1679331627b847899871adc3da4cc1996a17442e78717197f21b43ec4a0d941a004c007801111c132f644e830c99770ac44694cb986c21ee265bc8b316f62e3c36a4cb58fae1f6c1db871699670b0c0fe4cb196ea109426384c50fad20560be881510c532be53885d714dd32b62818546995732ac198833714d132ae526832d149d32a66548cab15ae179c5634cab8bb617845624ca995e62b542eb8ae4994f0ad4186424384861bc2652c5f70bf2004a270c4e109d61222651c0cb07620bca650c167030d327e21e865c993b0a4414a81a69937022c2738c998dea25741284c978f861efc5534c9589d6139c2124c93810202142fe4c91807e00ec2ae4c8f89c211ba646c56d1009322e275846c99131f043df8adc85d718643d182ea990f2bac2de8adc990b05b40974c838c2e18f2634cc6916161bfc57c4c37805630da640c4f7008211e263fc02b00520bd263ec6350bff0af43c645fb8bfe02242fd4c7b810a02043014c798f861ef45574c778a2218cc3c64c7582e203ba639cba5062127764ee8c730ae215dc51e4c73956a15d451b49dd95de291c2b98abe890710e424149d593ba2752638c17101e531be317867c8dcf1b9c5754c6d8d421aac57d4c6b85e60be415e81cc8073025c01c4c698df61c1c57b4c678012002c1654c6595ce16f456c4c639476036454449dd93ba2b1c2b78a3c985700640d184ab0de92e2e3198635003527b629b814d0a6527a615f85130f192796075831e93c31f043e18a9e93bb159c2ba8a3893b324bc2b389389383105421989c0936b005415f89b493ab2bbc5688569148d27465398a6f0ace29f24e6c02b00520be24e4c03f007a1a124e2c8d30cd615062a0831093831bb44ae872692b706644ad49bd836a2dfa4dcc68914b926d606189b185ea0bcc13781cc935b10fc29949ab8b0a268635b87ba933312a421249858b0a258e35e87ba92bb1bb413386f492b7098c0e549518d1e30aa00dc999003524e64c08938926725d44994931934224c2497c989125d24b64ce892c925726944954929932a24a2493c97d124d24664b8891891ef25a447b48f5932223d2476c98d11d923a64b688e891c725e447148e1930a23824a4c3cf171502364b2808c91bb259446e48b192c622c2017c95b005d00e60138038808f009c0234049804e0122021c08f0062010a046c95d0119004e009808c80230044046400f801e023200dc9e1003524e64e4801a926726f400d493193d2006a497c9d1003524b64f2801a925727b400d492993ba006a493c9c5003524664dc801a91ef26c400d48f593b2006a476c9d5003523a64da801a91c7270400d48e1939a006a46ec9ad003522c64d5801a8107020c00d40818102006a01fc03f003500f601e801a805f00bc00d4085810a006a01dc03b0035001e458800680f323b403c4829923220a240ac9191029204648c8810901b24cc406489f9266227a41ec9391079234e4a48928916b252447148a39292228a41dc9511075028e4a880a2916725444704195916606520afc8b302bd229e45988a690ab22cc42a441191ea1042432c8f511d1217e47a88dc8f0b24c43c2485d925e1e1241ec92b0f0920ee4938784906f24b43c2462391ee188a26dc8d309b5104645a8410832b21940ca415f90be057a41ac85d02bd028e41d80a2905720f40514079906e01e2414c83500f101664148058902b20ac02c4007902a001a408c811000d20364068006918f1eac4634b8f8f9a2e3a180c73306011c7e3d4871e98571e6461543038c2a0c0a5b5c03316d52cfe01a8b3e816702c405948bd807e22f261ec7ad1879311e35f883098730b0c6234bfd868e30e25c4c68f17f92dfe3cb8b8896df00fc5bf42a381260a8a0bec09102f902f601080bc8543024c15041e3806a078a0f0c03503c1114601b845088ab00dc22a442d804a10b2021c01f008501de1aa807680ab00fc02a44ff80762dba237c09d09fd11b601f846e88d300fc234446b807e11b2025c03f08d500e601c804a89fb027427e44fb813a13ea066c02901990aae04d82aa808f00e40234049807201220c3c099030d2de601f8b7881db00ec07640ef807603ba078c03b01e107fe01e81fe83f700f40fd40f3807603ca100c03d040107f601e81fc887f00b421f41cf8056073a0e6c02b0399072e01581ca82c302640b04c238972308a630c6bf0f75044e022811298bf129c2d74c5d894e1bca491c4670d09245e491891698b7059c3f54c59808a0452445c9391115244e4a4891298af04f4200482f905e01e262ac26704a52076225881c98a70a0c140830c827704ec16b482d80b223b44164883855e1eb406c832b06222e942a548099012001a413c2a100b2209c4414943816e0b5a45bc943116d0f361d187d886031cd439b807906020f32628c24f070d05860b0813d030d1c7e38f866497ff1afc3db471f8efe152238ec71d00d61c7a059c0b317fd313e0f8831c989b) (ReplayFast.packedGroup 6 0x262202bc72b0c32015a6cfc28b05553676006800b0012185c30a89290e8a26426cdc35d194136661bc82509b1f12144934d8b82e605b41c54d8582de04326c0c3630f710b4e6c282d298cf1fa42fc85f707ba023261bc7f30035307e2258619165d2f7e3d68b4e939b003400580090d0e1ac435c898d0036353447442d385a60c5618a89a491b3121c696848a862b2624006800b0012362a169c315064e260416982c112ea1eb460f8009001600346c789311b3226246cd82ad0f161e242e38c330b0a162447085630f6625f447b8503186e0364402898d11be2274188830f03a20efc3f4872909de11a434088f5089618543468c0a862b260416982c112ea1eb460f8009001600346c78931057624644c48d9b055a1edc3dc86870ac60c5447a85c70b0a1624470897d11ee140c2258ba90656036444188df03b622744b6830f17fe0efc4c687e90c2a1ca460543158012002c0068d8f12621ee43db86871302307c16982c112ea0aec48c89891b360ab435886b9131a006c47483290f32158c3d6800d001600242e3858911c223dc28180d9100a235c46f8bc7113a2e8c1878929077e0b763a287e885a70024005800d1b1e24c46cc878b139a1fa427782d30e8a1d4404681711866161423482dd062a1edc33b8322862b1e2418a87b30d010b763c4806300ca0b746c087d90f6630dc39042d38012002c0068d8f126227343f48729130236644c48d9b055a1e2c47a87a917be17d40b888e10a0630cc2c285630b1225f447b8ba911be2274169897518ce360406c832706b20c440ed88e885a7158c4be8ba911b62d1c22587a911b21edc191868705a523664be844b0ac61e24006800b00120d343d988e9186e23644c6861518152f7e00680090016307c6c789311b3227343f484ef17bd2736004800b001a363c4e689309b3717542f089a51b331fac4e6c3d507b6319c16e89cc9b2f0f543f54d958e0e006a6c9c6c30f7536464988d8f9312003400580091b1b200400d49cd86aa27326c5c7fb0035362630c8c0a9b0f139c2da4c1f8f16307a16ecc6705ba36026c2c78b0af630ca6c1c965001a002c00487ad01b20c3c44d885f100a140c5f988e09b03319c1d989cc97531ea45d44b2f8e562cba485c1b7121535fe389871100d935f60ed861b0622036c4064d7b81920bca392c06900ce1c926bcc7a90a9235de2ef866a9aeb1ea4225869b008219ac6b9c15908f134c6225856d008230f469884789ae3107426f846c9adf11342278b2c9adb0ee41dd806c902f1f643eb8659029e205a6b5cbf30b8e1f6c3eb83ab075a131c0364d69882611b26b3c38904ca0e3a180c2af0d1218545c481db11f22e1459d866706220c340ae830082431eac0ed812098ab22341c6828f18a935960e386589ac72f1c48e4d4d8f32185c6a68ba2885b12cc216437d86fa1f3c5504d619a9a18f26afca110022003c4974d5d86860c726adc8bd0ab109fe187827f0621356628284430a9121ae29a8537029e21aa5a2c619168932663c48c989aaf0044009803a9aab06a45bf488f8aba13ac02a45778aee15b45684021812a023c23d8a02803f1a7452d40018042007c0008cdb111e259a6a9c10110aa237a135c26b0555354623e8413087d353e3508ba3836a2e8a6a6cb63106d352e018803513a606d410a48498e3221226a4ccf9036a284a411c03700661522021c8230085351e30c88d28c4721b43ed4007800e188a205c5730815351621d86569a871ac432c4d4183b6329a0eac61d03aa199a69fc4151a7b12e421f48678b0a1af421d88670cb534ee69884749a67110c6994d398a1a15e42994d378afa14d213dc27b042d258e2c589629a6b12e42da4d338a0a150a698c4cf1181114645d84509343162c4d04b318afe2cc2697c33517b633cc5a44d2d89be13f2695c5851a1920a641485ae9a531474162878c90c716fc4314d27961a185c57d4d258586348e31a878c90c704642cd44b58b3612d42d0482982da16d20bec17d1052218a690c13f014e033268fc13f0a71102e0208479081611ea662c037006233144e1413b856204ea68ec70f0fb904ee1ca813a9a37110423c4bdb85620e545ed43c987920f1c5954d1989e2111c23c4cd5856a335268bc9f9001e004c00889189a2b10ec45f4d13802223a2688c0111259343e21d865e911f223c5dd80fe9a1b10ec29941ab983a33cc0d58b3c9a1710dc2994d09968e20da683c4d70a85310e2e387d70fb6143c6218c409a0b185c53c4d0394f21cb453d4d0187221f6a2e6c7db0fb21c6c2e64cff95da1cb45754cfd833e094267dc83b11f218fa664c583199133e60478093043133de2bf8cc299eb2be43968af686db0d841b64cf3872606c460e4cf18b16330a677c167080533b6009800f00791b7636a84b70db933ae020847a99d311942c64ce5836a1902621c3b710da2dd426385b519ca14e2620c7db18821f5a5f9c5c70fb61f5c139850f183e310c5f9870f0e3201b40a0814b0b6a14e4673c4e718452fce2e387db0fae09cc2878c1f18862fcc0a5806d16ea16d4672c0a719092fce139850f0b8e307c29a85390b0a131c21f806d082a2fca36dc23f05b11156285880c86d31b6c1b4859c8817102c22a4c05942e275c5a54643978e12643218c0505b1338e286857d01d2156a670c61f0a12234a66fc65b0cae)))) (q (q (q (ReplayFast.packedGroup 6 0x27665b489d897e31f5c2e788dd17e12da6004878b16d12fc60048cbe972309946cc4b698af6324259ec25704e927363838b828c47098c128410780120ecc04181070c460d44155826d0fb1188e00481070766020c46e80fb0fb2188c13684c9055601b4390814d038e0be24c0c4c90fb1041e1d987db00120ecc4c0840711ba27345ab801b01021f6442484c90e4209c417c8187020e24bc5d889d9900624b24c0c9810035273600d83b3134a101c4c0c355130126961d981490fb526760a28402932b05240c34991828604c24c0c981125926363168684931324b400d8981900624ba311c00911ba1c5c1dd85d10fb5135617982f706b20732185c54909aa151a046c1b3035a2cf2013c00911ba1ff43118930801b002401e803b055a0abc15889331836238a005c3db06150026006800b001236944c48027001a002c004801b06921fec04689a492fb05a407742d380961582046c02705a60f6c43a808d02e20c7a046c02705a60f6c43a831d0fd20a5404649798a06175c2a3408d89de02324bac5af09de1bb24b8c5f30fdd25b614981fc8b5716ac2554969841622124b2c3a905ed24663df8d4691c319c43c64663849a0f941c7455f82c603ca1fbc0ff17e20c421e5c1db0896220a18ac1fb0d09047e050811e80cb1e9c1e580d5061d00b62878538804f009c18a402b83a231ca014c89d0621009e0138009001a002c6c84027805a1fa40328009005a319c6388975005225c44ce800b001a36d448c832b12d2259463f896d11d60c9c013802b07ba08041fc8228805325d4016806518ce26043d6800918e21754006800b1b6a24641578663125a157c28087e9077e276401488f701b22e4440240298052009c47087db0a3e04441fb810e91c300a401383f307de0432331c00b001200346da8919055e319c4c085d50fd20efc1ea89890cc61d6c4b446638ad2360a2afc97500ca00b42af83bf0fd1157e0058009001a36d448c87930f420abc2ea82d30f1a1fa430983d507ba0f7c4bc808d0bee13ac2f9898111c227643e785030f0a234c610889d126e0c345c681d10d0e198c341899080cb00b43f3406181ba151a016c97500c2019401640639006006a016c00d001600246d283df010e003400580090fd617542fc817102ce26244c0896511ee15a440288db11be2d1c44e80d90f5a1ca4013800d00160024015855f12320abc195831103a200b44b688eb188e0d7c11788f5131a1a1c3618d9d0cca112c4be402d80160024006855f12320abc031802d0056076c4c88745003626541298b69139a22fc4c68c338d4235324b2c029004e219e1b0810c8abf0b4c014802b1b4d019603080650a7f0f7c3f54065801a002c00485f50bf236aa030c97500c2022c14883dd0e9a1d4414582950a7e01940068009001623d400d8975132a18646c785010052003400580090056311c47481db1866219c3ad85630af625f447b8989130213dc6ba4065932a2da46ad800d0012002c47a87ab00360b4c4b28063004e01940158da10f0e1fac2af87230c8e36dc6da822d123223a434a80570f2626740f38bf30bf9157e5b48d5b001a002400588f500360b4c4b2802d0056197c2af899d1b5e24c46db8c3317e615ec2fe455f801a002c00487fd126236d42af89189b430034004800b11ea26545b48d5b00361ca4031802d00ca00ac6d687ab0c320b4c016800d001600240158db50f1a196c48c86870abe267462388e903b631fc333890f113a14343ad83111302036447b455f8d0e1eac30c89710f26015c469896d126e1b043d88db312f914fe4ba80610e9a2654006800900161d4447a801b00ca0a543948063131a18dc390853f0abe36a46c7cda11259157e0308751001a1d34045800b0c6e157a5b4c2d3001a002c00487bf0f9a24c46db88e28abf157c287850d0bf9157e169878c8a7f0b4c280878c80c325d4031800b011a13bc27684e909c61d3c3a5820104a6368c030800d0016002400d88f50abe265439482d300c601946ad8db10e4636dc6da897912321f3429f455f805a009c006800b00121a1c3498d8e8a7f0034004800b11ea18643f587ab0e5200340058009077e2da44b68c47125a25c43c9878511a622744838937061e19943d880cf0a7e158c2af893896d31eac0ed8c7f16d136de1ea83a3070d36d61698029005630026d9c571131125c61698327065a25c263fc2d3064e0ca44b8cc7f12e136c63d58619005a009c006800b001200ac32f86871b5e24c43ec83a307661fac4bc8919077e0fc41f7822911d2076c194866716ce329a6d7c6870f560b4c014800d0016002401587bf0ffa267462388e900ae1e5c4b88da786aa0bd26adc00d0016002415a8da707aa238a030c0610012356a6d6c7230cb936ae47085031301368e046874b132a002c3a78201001a002447a801b09d213b4277872912ea018c0308065131a1c846d1899d1b52356e3f58d5b07aa04ba6d4c00d001600243f583d512f20ad43e68da90f2a1e644988b9512e136a637c86890f561864013802b00ae20f44698d6112da247c483883106be1994361822912fa0a6c23987649b47003400580091b45369e169800d0016002415a82af11c625c41ce83869ab714044b2800d001600242db88e10a0624e46ad85610afa03b2169c00b001a00241698da5925a368e00d8da19006) (ReplayFast.packedGroup 6 0x1f9c486890f12121fa42ea8453113a247c1df83db181611e43b289fd0f060824106830c977b01ec50a8a210ca204e45f64ba38ff62842514c07b142a1c3c5e149f993f22882500c015019927e609c8bd11b1e28924d6c3a317912346064835705e9214e0d081fa8a83150440248078052243a2d5c3db05b90c4e1ed831c80f72f5403d875b13e108b619481b519ca089611f8c1c840f06640e6409b8b0e14d204cc51511a1025e04d809900ba016c6d7840680f701ec3ca8799145227e409c80fa80f728445de809716c624ec1038a19142201ec51285750d16214c5ec407b862628b409c87d70fb62e8c1c886f7012e240c4488207143201f403d807f07660e8c47f8d17140230c460e8951035227d41af85aa812f025c510409d87aa1fa204bc807040e2864344813917a228943eb80fb0dee081c50c861501ea0c4c516807d00f601fc68b879917122e0c31e89f5035216ac04b834d0139025e31c809b012e016c02f822d18fe1b0c6e789ad019902764fe8427040e286430a883f013a025c03e807f03a20804112801903421ed43c685630af61404504846d01b212146bc844b140916ae04d80970f6e1ee42d58228974701f403d807f11fe0ecc4fe832b1a2d25061a187b690c30abc188420797aa081c6618a04840f2f4c5128a21040e37441898a2d11fe27f46e988eb13ea010443088eb13ea0c4c516809b013201f403d807f05ba101450e83551a2e1e640da8941174521861898a2d144228441ea8a0117d60c4c5168bd3144a23fc4fe8dd3040e374409c807d00f601fc4b088eb1a2e27d43cc8041036a21846ec4dd19ba228141038a11144222245108a111ba2281427b81d1107e0c4c5168ddd0d0a110433f8dd513fa374c2b9813900fa01ec03f86b913ea010423c88c30932376c40082dd14520f544b08a011a2e1e646ec4ddb944218e402e805f1bb537761898a2d0c7204e402e805f0e8a28846edc72117db2fb45084dd9836a26f460e8d011451375e1ed8b529bab28445108889062623fc5164dd3865e0ccc4fa88eb144937465e98cc31449373e29d85350a2210fa6e6c75b176203324d6c0170a2626b26e5c0170199330e2c28cc29b9318543334d5d857235720e7c2330462065c0e74dc78836012a4e0c43713811c7e225871e99670c7c65983229b8b1ac43db4d078a361e3226cc4d91a0d1b9628e86e49b8712a42d74dc18d2618646c8441f883e11b237fc6ff0c7d36fe3c48345063d36f62b58cd69b7704b42da4bf5883210fa5e4c09b01322f22172c7ab05c920fe5fa8627142a20fc5148bd3144a04e43eb862d14321b7c31a86f70fb60e4404d809700fa01ec02e807f128e1fa44b088ff07460fbc68b81cf13fa0804618822913ea36e6194895097eb251c02e805f107e28a45e98a2502721f5c39086470f6e2fd46dac7db07de1fa26d9c6931b2136c620c8bdc969f234c44a8b4e9b5f10141ea83bc9b5b235c40240af815e02b43c64dab819214d26b4c4891ad2122a6d4c6b50e4d369e1db87169b4b1be436945418f5a1e0c2a04d3d965234f24b6c32112da0c7a6d1c24f0de5368615d82f1074f0e941d3806c9b3b0af431582f505e2196432d814b098e09cc0364d99858e0b2449945f18d7217c26c8c56d19ad363e286857b0a65361e264814f00d9115628484549b070eac3ec4d7f91a624dc5c64d718e2e0eec3ed4c0383de19fa386c7950e1a300a6b6ca8b1ad720045494d5b979a355c6a085f90a7d355e3a88d4d87ba1fa265bc7cb196d35064fe8011001e004c4994641857e18b415e89c905720aec64c84bd082a106c34281fb179e1c9a012c02500461902695c50f1b0e2e1a47bc9f10022004c00788f699db1e2c18e832102de03ba660c48b1ae2121a65fc14b019932d63958a78992732443d6830d061e076c06c8a4099232b2c54e87ab1a8116ae0e886bf142a1ae450c86150f661a1c09c809b013201f403d805d00b601fc02f87270e421f6c2d587290dc21b7c4b088ff074610144fc89fd0402280461887e50f321eac00a81a10cce04bc3c689070b66140450687cf11a516ae02e805f0d7e1c8435c807d00fe1f9c3f483db040200640d08635033e1bd42d5878c98ff026c04b822d0f6608a2004c0091ad531ee0048d6c98e300246ab484980122122633c0091afd2d5e0048b569887002466048178012205a435c00910d531060048c408b9b00242e64c3b801233b260dc00918852fc60048cb492b300244ac40838012020a5afc00918f5020600480808077002401d40858012021201ec00900792d6e0048c90807f002401f49c9801227225aac009187522be00488ae90db00244364b2f80122d6a036c00900d927660048b548e2f002438b498980122d7a180c14f02860e2a172c3290601009e597802713b22fc43c589890b0a16245ee87db0a72052c1724bdd898e10fa597c009004e27645f8878b11ba14cc263843f18e21c5c60d87da804f31fc00489d90f16009c4968d2b124e2da449c8bf10e1e24a400d88dd10921e2401e803f0ac624bc27b8c670a72109c327868111ea1a4c30c844b17ba2cba63fc00917e223744248c7193b21e2c29a8c6782961f6a013c9d917e21c64013801a983709cc3c58721188a10e429985390b0e0b9617280cc93b3002400d892f0b8e276464987fb1256041c43a8d970595)) (q (ReplayFast.packedGroup 6 0xebc0364e0b985e363c0a58e09898e01b2703c50f170e16bc09384a100d91df63c386f512ba222223bc77d08ee162c3624e058af62fba5a9c6c30b0a0d343dd480b8f9a1f2c54f400b83e20f6c0058b5301ca1e245938b331015380e508823f137909961328254837b06f432d4cd38cfe334c3404e01838619726ffc5fd0fdd327e3c581bf07720bda1d0c3a107720eec64f43a18f160bdc1d085271bfb21243ee4dfb959e200c56343a18f16032c17b439f87420e7c03644178d66105a6fcc3ad075601b26fbc7db0fae0eb44244df589222d2a64fc78700da212464f4da787562d526d0c3cf063936763ca879714e9026e05f809a80b7016c6d34d8780b6361a652c05b1b4131ee02d8d9c8013016c0044c6780b631ea424c05b1091310e02d8c6696af016c5ab4c4180b6310a40bc05b102d21ae02d886a9837016c62045cd80b617325f9c05b17e52fc602d8c1a96f3016c5f8495980b62562008c05b0021003e02d800e8027016c0094b6f80b632925aac05b16a9216602d8858915f016c45748bd80b622f2436c05b10d92cce02d8b6e808f016c023404980b601224ecc05b16f101b602d806c9323016c4ec471780b61c5a4c4c05b1311097e1c6838702d626420dbc68b0f2606dc5c1825f166537ce02d85c90b8a01b26f8c5030bae2ea26f7c50d0afa14da6f6c0c9028e05246bd878b0a691bfe30b86fe9bd7016c63d87d91bd309c417b4d1180b6004c6884de78f2e02e416b4de580b637942fc85f7001d379602d85f90bee0044652892c9bc71fa450e83249bc3016c5aa87229bbf1e1c6eec4c7099214e26edc7ab170a2cec6b787810621376654581db15d137563d5882116ce0c3a1d3c05b074d344e139827105f1167e02d80131a25026627485150b6e02642d781430b3d374e6e987fd0ffe2bb26e9caef10022c4a6e8c0a501d931be3c4868118de373e14a81fa9a7734ec2a44dc7963a1fec5784dc18aca2ea26dec5c50b6936d658a87bd162d35c602d8d71172a174438b4d4d8e9a3532128c6f30dda0a441284db180b60044007801311c536be37686f10c6a369614782509ae3016c6b887d69b47016c21d8d0d0cae196c4f684c904e201b26baca8114f61fec5394d6f83b61a6c33545df889615b43d489470bbe152a6a7c4e5083612aa68cc6b90cfd33f6075832497db005c077459f82d22fb227ac6b30cfd117622e855886670ccc534415b89ea10ac23a411f8b3e16640ad811e99cb200c53d4ce1900629ca070c0e10101333e5408cb58fe629ea64dca73100229ea63fc8d312a61f8a638c80114e530ee1a4831c985703646bc4c1f94d60ad45344c17897612b260acaa91546294455289ff150626fc1724c13954606d45284c058b6e16bc0a1812e97db02ac0974a2580b61fac51287e697d7016c0078c7097d3185460a4bd594f632d453b4bd38f962f466848820979305c450e4bc387d22e8a5dec5f7175f1d2c3f34ba38e9a1fa25c8c2970ea528b602d80110026003c4984a2990022be2512c16f16f128860228232943b0a5404bc05b012d28665838a1595d2200458149ad90022ba2172c70705c9015e34a8056931b0cac4d6490b8d122632380c701121528463cc8d4e93cb0b144f2464380b604fc036422d8f32190a02bc7ab00ad02363cc822c8047008c0464a09806e35ba502c6971b7927f63958dc093f315b46ba417d812205f24e0c419138127d63c48c2a93e3263c60249cd8c2e36924d6c7ad182d26363ca89cc92171e6448548638f9e218a4bec5651a3125863e58ce0929f13bc64d49478d26307a488c6351b4523fe3a2898c885b103421648dd8c52333a444c28d19f921a62728dc68c9b19346d8462383462e420ccc1990c45215e24384df091520fe02d8011001e004c47a455190022a2a20bc86904190c4e055897c841b016c00780130022272209cc05b10ad025e0088c3a80f70d3c4b1405b97a6289403d8a1500b62444502407f887614e203ec33d0625017e1e28ca680bb0b1c3c6405b928e2f54106883f00b6005c00c84170f1a23fc09c805d00be01f4514872301f626b4165407d8272222202dcbd500f6285462389f511fe27f409c820d00fa016c3ad89f10aa223743c58853175e01fc32787d7012e1ecc29a80a91b9901fe508857308e201ec50a883f00fe079c32c8a0908d228a43408a21143a286427b81db0c3235d246ec20d17aa20fc46e87b50a421e3246ec20d00f6285409c864f11131f5c5e1455180f628541aa8bb117d21edc297865305e9153e286878c841b28445108889142220fc03d8a15041a195c02e805f14521c8c32d88dd0272282403e807f0aa21d4c4b0894f107e1f9c3da87db0f6e153c1748c1292c301ec6238a148aa32374504820d12c223ac41f807b142a196c66f8baf032e1a043c685510f69258602e805f107e01ec50a820d0cae28a44b0872291bb0834238853d13f228645ea805d00be20fc03d8a150cae28a439181390fb6196c46e85330a7216243c680a905ce32fa46ec83f00fe144c288846911ba065c34049f98cc2083403d8a15142220fc03e805d00fe017c32b8a2914421c8c3a98803129e289409c8db50f6d08365e98a250d0e27e4504807b142a288435f89f50d6228645d18a2d08961ea450884f70aca20fc03e807f177a197437b8a29143a1d4c3958619183e) (ReplayFast.packedGroup 6 0x1f744988b5f0b5e129c6d74b5f8a3a317c0074b378fae3af41068ea50a1e3b0c59b8017001e34ac2778e7d1d1a34f259bcebd027a08347528b370a1e3b1c240842f1d6e2d7a763cd3f0b6a04bc034806717ea094259bcebd041a3a942878b37145a04f41068ea51d7a143c59b80131d8b003c6d7cd8d1abd34f669e8daf087d3b0e28785af0b6234fc73e8e8c9d7b04f41068ea50a1e022c14b8243165234f4041848108fa14d473e80a5170e2e5c1ee86029d3f1e4c3c88a749893312458d4daf80d636ba121c297048636ba106c7d7186e08326ddc6e51d7a16ba681c00f09ce301e28e8dba841b1f5c10646c7875e0afc60345b385f239f42da43158f363a7c58d420d841a39fa181cd0315010836181850f087610f472485b31cfa0f741ed83030ca6192409e83150f1a17cc3f280b1041a0b2c1d782f91c9e0d543634c91950e324452a4e9995da2ba45758a8b1d622962729c3af05ed17b637d8acc8b67022461185b2862b1e342d885af01623af2181c13d0a1e3a9474c8e49025a0ddc3ee8ebd0b5e0f441e783d50bda1fc421386870c062d7c27784eb085e106418a83028bdb17b47294ec18e721f8a75fc57b16b53af6611841501093a663eb8e989d730ae417a4d9d9b3a3ae275dcc1314d53ae657e879914fd3ade2f68013001e2d6a74cce991cfd3a6e20984689d33143c724816b1cfa3a642f983dd0026003c74d812e9d6b2adc5468af715ea2b247538a3e9d3339240b58e7d0a1e16bc25c84151d310c5635c83149d67003c00d4c3787aa39fa495cc3712553ac60ed8b449d5f1fe45764ea1962e2bcc4018b1a9d3b3a743e487c5154d3a7655787cd162139763cd8e5d16353a5e3cd8b050f462c6a73ec0a71cf939763d28ad0992f325c55687cd161d04f609e8e5d1d4a3a5a747ce9315321eac584413d9cba3a940088289051e0a5c74e862b0ca61bbc7508c231c923a3c0a0813d0fba39643d984069d5b2b045878b0715a62c545248ea7152d3aae5818a61157a2a4c52283cb159d3a9e06c85de8f1f3a9c3c7879714f93aa62a984689d4f2c643c98a7e9d4b05cc0b58b869d470c643dc4ea18a1e005429a8e7d1c9139de6348e7715f91bfe3ca86fe9d3f1e6c3d38a949d3b3a7431a8e949d3b021c2878019002a39240978e7d1d3701a474cce8d087d3a5e1e880109cef2c3c37c8b1497c32f841754e659cca39da74ac297051e1bba73bce7716393a4e3d187a7151d3a3e74785b382e605ac2d94e8f802a004409c812f051e16d43c581a69cdb0fac1f480109cbb39b472e84810112143c00a8d2b0a6a39f609f812e9cbb3974747843d1cfa39fa748cb21157e2b442b28aee9d1f02247368019002a10fc034812f1a55397628785f31cb93a3624085349d170ac40bf408d872e0232744ca7714de29e44a38a6c9d0f1a14742c1a10f193a0e30c86669c3f1e6c70f8ad09bb3376452c4e818a2a156273fce691b8d39f643687dc9cf70cf41784e1f8f361ea458247f18fe2387a73cc78f0f222bf273bc7bd0f8a2c3a3f8c7f11893312458c47f18fe21fe45784e6786a635ea70fce1f163531263fa8aee8607371c7338c69162e2c0c5858af9159e39bc62487390f2a0c0a73acb1d15a617845784e5f9cbe2b22739cb17159e17845764e718c621e326c4cacf162e2c0c5858e6f0e723622737cb0308962af2736c3d51cd739a43eb8dc698931e8c6244dc79b8e2c52613cc2715ee186457a4e699cce2c5c3fa8aec9ccf1fcc4008af29ccb1ef43df8b109cc72b442f08aee9cc31f5c72c4e5f8bc22b9a72ec49b0b5d396e72d87ad0f562b2a72dca870f522a3a72ccdd3162a2c644018af09caf1e6c54a87ad15a1395659f830c9ca7388c0098c37145912de25b81aa9b87146c6e14e5187820f0c5954e4f838e0d4417c4e238022388a5e8c61917a1393615383d70809392e1ff8403068e061a4b2c2bb12c92f663c88bd88a83235c44a85409c93143c6958c230b69383603683af1c19391e26283ae9c8b140c2eb85670a85390e3c682bd057e00fa3d0c1c505f11e6e3d0879b152639064018a8a9c7f03246f74e3d8d0a1a0c31286c89c77189435a867e998f0464663479f8bf217dc04b479b8f3e1e6c6fd44178c4a105a491c2c50586009a3cec6250d66368a3cdc79d12461e6a6f1ca49162a320457846ab94b21aac576492390ea17dc2fc892301d60b1400783e91bc5248e4918e3987b61fa2491c8750bee17e43a88b6f1246006c4018d5e8f3b1e745748803160538de3eb8e358fb60edc4244e3381d20d1c191445d8af21172718c187080938be02482289c5b0fa41f580129c5714dc4f680cc83db07b41914b278d76116c59340e587d603941914e2588ca00fa710ce211c49387623383d907ae387243fc87f00b138a61e783889c3303ac70c4e27891a1662712c17309de0a5c711c00f002624aa710c4ef02e60a5c0084e1d8022387270fcb1d0ffe2bca627c2b9067e313a70ec46508ce003c01f492383ee18c4008874f1245386e009800f002224e21d8c2b9067e0ec2031c00f0022018a70cc6310c5e00ea70bc269055538560e182f48f371e6c5798803162d384e2648e1308060ffc0a4836100da099c0b0838a9c271324136806d06020a141554e1186be0ffc20082a9029201b2707c3df0fd1383606282f2876307c419043af8762))) (q (q (ReplayFast.packedGroup 6 0x58413a4285870e0a141ff42418ca610d41cf824100d916b662b8c84854b26746e64275854e100a120c24104e9092e28d8829054a39e4009419d81361f5c0ce87eb1cfd06760468e610fae143c04d85ad19ce301c4148e6b0be61fa450e8d8d058e39c4008888304960e1c3c6839f033a10e46cc45ad813602342d68e7f0cc636364978d8d12613666362875b054e0d7c7174d0381061ac43a987e892230e1437944758f52109c34386490d7e1af407e8ba111d2249c6cc84f70aca112c0ed847511822e14267866b0efe37022d6c9110b5a093a628c2c718a1093e163824e8cc717d4164812d0cc6340a769c4eb09de1a12768c2af152628445274ecf962e299c54c8057855e015a75ac15904852d7e5af8a64982b2c543968b1c849f093c1c74ba39d6a2be2441c6490f1902365f2808c8fcb2f7c11688948cdf3adc4b642478f2e326a097ca4d17ce29a2059c52f0609023673f8e8d013602cc04686b10d6e34fc21f8069098a143c496878d0cde1fa2059cbf31d19023604d8e8d084e1a1c28782470166120423e86c30fca1ee43ad832706aa0d243f58c1f0baa023457e8af1160e29945698a7f152e04bc524408d983e02342a0cc1514d502362a0808d160515060468af914c22bb45678a7b15262914097c615036a076c2b48883045a1502046c80115ce29645398a8b0e0e0232059c50f1a7e10fc61b80691b7a17d42f98c85025e2e8c0594c1185720d0c75c878d033a26c2123ce8d0a1e026c32486530d7e1af421e878d0eb61fac3f485d50bea17bc2f98ecf18222efc7688df30b4a091c7568ea79d5620045748801156a2b1c5458a3d1d4e2baa766ca9b154a3b345544c118a561ecc608892d18ae16d2755cabd15da2b3c53d85651d55091e73c8247001e0b2a768c50f0a6a3174054897105961d340084ecf97620d541d7852f05f13b3654e8a3515063a9c5534c118f661fac3f489710bea17cc3a68e63001e0044165492d8f1616d44148c108d8f1b1c72982bd125926d61a38ca110e9248e491878c8adf26d42bb856f1561398e04b8beb064525d6275804a815702ac01d492588a62492253ce6316350a96253897484eb0a9413a4ecb85720cfc1784ec9943a0c8a611c5b10b6a17cc6114ec7959620145204ec5959a20145214ebf8c3606aa62fc7c318bd315e0a08c569a7b2a145d48a8e83e71e2c0f98324933b052c4ce4971984634f44b84ebd856a2a5275bc0a500752f8e5f18aea9d1b2f9472c4e8186a20bd273cc6ed05221bca19cc32d067228ca3abc0870ead38860e282f09b870a9c1ff4daf8ea21fa269ec4e918452d465a88e490a6a17d473e4d3595f61e6453e4d1d88060ffc1a9899498bf0e5c1b942478c6a091c3794c5d8b5e31742da4c1f9862307a62ec16d1cf926d651c856b146d157e08a89b50abe044261bcd3f087e13142d74b5f836a29fa097c00f025d2d462d78ec30112308a09ec13d0e661cb4580413d96061ce4585409b813604f42e38c36967b2a341968a74966f09243794b298f1a0b241638b5a8fcb17bc740437785760dda1c0c16f17d50dfe54886fb152504f604d83ed06fe04f43248e9501361f9459b850f0b9214ac6f9878d07b62ec41ef838116511f962d287e50dd92cde25c809a96530b2c608801d001d0fd63c68c7d057e02021f7cb130ff62bba1bfc09b0b8e39fc04d8df30b8e14ac09e837f02e6194c2f98e590f720f741f783f500222cf2495c2bd057e2d6a24dc14d029e0bda1bfc09b06fe0fb21f0c08907c10dfe04d85c9027a143c324837f0f1a30442db849b18451b9654e80d91469090e5878ac115a62c1c4a38b14841b0ebc727413d8136083409e81730b4a090c3728b2909de004a372c20d013604f42d2824302e637cc1c085c71cfe171c0b985f30dc91ef66af8d8d145904f604d85c7027a39fa1c0c247002218d462e413d8136083409e842f0b8e0f7c1ee87e70e960e02372cec5145912e62e38e58827b131469f843f0a1e17242db80170279083604d820d07db171c73f43e181160fb2106c09b0b8e08340b985f307ba0eb60098381801e28b40088dae841b143c04d8381002e105410643818a1e0dfc04d85c70b92131421f83750702396435b87e709d216dc059812e874f2bc42b38ad2870739e457d879516310e061bf8c23001e083610685b686ff02240b58c230b6d0dd614b87e6841b050c09ec16b025d026e09e820d166e026c3248e9506ea10dc2878ea507060e0468180850fe21ac43ab837f0ddd0e0e28783810fca2d4437743818a1e2e1c1c080fc86eb34741d583ad06ea01b425c86f286ff0dfc07e4377874e0bda04dcb370a1e026c3ee83ab075a0ddc69a806c813734f47528b370dca026c681850f041a04f43438383090210bc04286031a062d6a1c1cea51a06175428783bf1a7e317c2da872909de38841c18013145a1ef437989270fe2184c316883f0f461f8c4aa8909050e3afc70d409b8dca3a942878b37041a04f4045829707ca0f845af8c5f1a7e120423e809b0a6a37445cb86028dcb3a9459b820d027a370c3728b87010602141bb87dd145a24ac69ec3d5166d317e37686f10f0e0e0c2da4b5f852e2ca40414b378fae2cdc21b813d1d4a08343248e9516be253c00789311d4a083459b86491d2a04f421b8b5f129e3b125afc50f1d2a2e1c5af812f0282) (ReplayFast.packedGroup 6 0x1a54529486990d2071c119822f054e0802434c1c318f514565658acf14aa1a544cc42d38a2a15fc169816b02de21a42db47e595e23b64579460784de01b22e6c3630f7500b660d8bf3005912b654e8a51153628d422584f7008235ca23fc0170a3a12b42db412f8b9a3ba4633402d9432306c343812f0d7a1afc73f847f005a2b045328ad315e2112c2b2875b1dea3ad46f1402d805a3bcc60f8c1b025e1af473f86bf0fca325c64d86071836143c23f86870fd61f9c1df8b9109d216dc08b817f153a2a0c54d844b1b6105fe72d817f114a24244008e988c0f11fc60d8acf14c22af45768a9316161d6c0ed86191d56291430389f88fcb04bc73f8c850fc9266672d809b16ce3242463c329066a28ca3f2ceb310021fac3f388bd07ba0f7c3a589991abd15066848286825f306c0978b811c0a289473f412f9836143c0168687118e16143618e7f025e2ab458a8afd14ca2b4c53f8b5f0c2a1ea41588875152e0ca477a822d161e241c758412f8cc600b460d88c70d8639fc2c28d9d0fca1c1c77985410f863bfc60f861518361a1c3ad87b90fd61f9c19383bf1cd61ca42dc812f072e25443e98a4f145e252c44b898c825f396c60f8a4d14d204bc5b38c928fcb1854287868715522b3c5308a7b036a0ac443a875b0f721fac5498a45064e0efc3f248c7805a367460d86871cfe3a945568a7f05623bcc54b8ad315822bf451389e7133e3bd43ad87eb0fce39dc5c8824314920efc266832b118d3a963318f03183639fc0168ef31cb63bec3438f009cd73a9473548c78c2a241c4878bc7113a18f421488c69b631d6c6d887eb146a2a9c1df80d91bab0cac6ea4f0190021fac3f3875b15162ad453983bf0e523c0451e4f03983639fc0168687159e2be455e8a7b10ea2a4c3d4875b0fd61f9c52283bf0e523c064c68b670339152e2f1854a88ff145423f4eff94de29546dc8a869dfb20046ec4efb90022b1a3abc0890ead30de2648726805b30dc6428e7f005a306c1aa8df3186e306c0e485c51df917fe31585fe986f306c77d86c306b239fc61b8eff005b00b43f54eff9df6306c1ac85c51be6071477ec7b9075e14b417c4c378a1e30da497c801125d30de69f8c37011a16bc21987270a62344a77dcc1b0d8a19be2c28bb08c9704f43958b108c8f192c323866e9d6722f43f587e713320f7c1ee874b00223aca6b9cd730cc911fe3f580990fce11fc5de829705a53be651285589def3adc4d84ef58fd61f9c3a58e7c9b631fac3f383dd07be1d2c6d84ef390ea39fa778c0b71d713bbe3f08e7e8abf03241ad85890abd3bb642f885c9dd7005c0764c1b9cb2143c2e38c1a81331f9c04c87ea9dd31c642e587d69dcf0ca453e409981322e42772c0d9065e0c42771c3dd07be23d20e0c71b03821972256c4e909593b865668bdf14853b7e5648acf139a3b76565872b159d3b6e04480870ea5026627680989b2b003c0088d9511d93b0e1a881bb05f139f61ee83df145939ae7618e6a84f71f0c13d402d970e00b40b58e7c9cd72e1c73e802c9b730ad41cb8db89b9b1f3473549c5926a2cec49d8b47126e1e6c19881db056a271250bca171b9a280a440c5a711010fa61f487e888ff17bc0b7816b0b6e11fc434424b8c6612a412549998a362662757cea108320fba746c5c70a1e1f6c3eb83a918ce131c25e8e4798ba00b265dc32d152524ae3e48cba8ad7143c75780c90ad63a346f945818b0238fc723842f12553b663f98aec9c8f38fc7578e471ccd3b5e0a2814705e53b5656787f315a53abe2c38daa9d1b344c0464cef82e633ba735c2b1107539860098d5e9c5f0d440e282289c53143c2994e0d953a0ac45374e0795420ac45394dcd812a023c503844b08f1366e63387da9b3337cc703459f801e167a6c6cc670fb9266631989989a2300dc01a866a840f098c1034d03836a1bfa2b5c5870ad5038e071803a8cdf0ae432e82f50c5218ac3374b23818a0be238fc61b0cc915ae2878b2288ff158423f855a861315ac22583090e3d09ee1cb82b106dd07660ec827a8bd717ac3f14c858c9e0232611c9130da52f961608e2896a337cc5c34a299582112c569493986a6383247ac00f1a2121a6434856085a7004c5f582d2911b14cc29c80c90b1922066b38df2854720bc44082a28e731ce460542eb94b22bac1758a8a851f22341c6828f04a5026e52a8acb159a2a1c0ed8e82811b023404d87eb024d1fde3cd8b050f562a522d9ce830cda112c55d419d8c2a0a1a093cbe51cfd02367468127098a026c2e3819d011a17bc73f419d8d621adc21f85b31cfd02360938df30b9214ac74685a7098a026c3fb87b9033a1d6c1af8ca10d8a10bc0468475073e098420147f787da049a2d1cb150f2a2be223ac39f071506760938df30be6026c74685a70b4617543588883086e02340ce82c9125e006c49c88f508ea340a2d9c5f30bea36bc00945ad855221b42018d9b07fd10663fb8eae833b0b1c122838e824f067428d84150fae16bc0ce84150832092c730851b002e026c0938e7f0b66308c5a887b30b5916ce2fa851b1846005c6428069082a006432988830b660d242d645b385960d541d785b284eb0d54178424189de1d52093c19d082a398428d809b0b6a20a40938e7f0be6004c1208daf04e9198e5148ae6886b0aec3c64275885e10cc3ad86c5073e)) (q (ReplayFast.packedGroup 6 0x162450d44ad8c4e368a251c01700320b2c63b42e38a1e0b8a23fc0bf0a6d0b8e62e8534854b1e5456440f98b0a03e20bfcd3f0c9a1bd204cc5891b0100260048d5e811b143c2e38e8d0fb6002465f8538805b16146c9401d803a00b42f98b72805b00746ab85cb0a7e0eb200ec5cb0a7e1d6c287801d0c26023404585f31b2e21d43f587e7013200b41df87290e9613a440787b70f6a325c2db8c1f064e0d7c2b18585022e145442c817f160e29945608a970bea29220bfcc1f054a2c0c552817f14ed0a9660f8c9b054a29845228abd0bea2a4a152ce5b02fe12b4550408d854a00743c485cb0a7e1d6c00783dd1a9a370c3f587e9173217542f78a1d05162eb461d8ead011a203c753408d9d5a02340618ea6854b14fc28782a50be6365c23f42a585c600742e5853f0eb638c425183dd1b861fac3f480470baa17bc394828b083e1694041862b0bbe161425f82a50119177e36285de8b4b00743ad853f05c638c425183dd0fd617bc20f87e905161ca42ea8dc30b96143c3148cbd0b4a177e4078ba28947004425145cb8b962fc2251c0130ea6350431b87e9188e0f5465982b511c50b8e00e8c410c6a18cc5c5892f1261007629f850f0f1a007400a82c705c600442f9847f8fce13a460242e38a7e0074171850f0f1a0b1c5f9819b057a0b0c00a875b07ba1fac3f48dc30baa17bc394828b08fe02343da85851746196432d8f0f12e214ac496447f933a0332171cd4d175e004200ec50f0f1a14fc25180b1003a0b8c2f98d2b0fce171423f42e38a1e14fc251878d016200741648bf3015234a44f480170eb6003c2d883dd0baa17bc3f48dc30e520a2c04687b50b0a2e8c66f852b1c91023628782e3190a1c7404642e38a7214dc4ca82e2803b353400785f30039128e29f850f0bbe17cc04284a31b2e30122efc53f0eb638c42ef8c411a9a004c3de4f3f90023982764c5f508961dfc61e4c818ad21a546404e318a7e21d41ed83490bde1fa463a8ec88bbf14fc3ad8e3106be1ee42bd85851b86004c47b883f0ea6350470d8927003624a43f380d90baa177a6e1c35f07ba370c15387eb080a051c6504e318a1e1e34156853f0eb632cc1ee80830fd61fa42ea85ef0e520a2c65e846b0b4a203c16585cb174610dc66f4ba39d5a3aac4cc8c27174639dc7188f3d90022962718c9ad1ada2f9c64d8907178e2e222d2c50f0d8a237464285a50a7214cc4ce87b31c6132f63ad842f0b0a2ec47154cb38b3e004c47b883f0ea6350400d89291bce1fa43d581db065e243c1df8cbc900f0f6c1a48cb28beb112c3d481db065e03644038d6e8a7f17d429f4c038e92300a79dc4691e493ce654d8aa90d5a2942653caa9194e2a4a79bc35b1341130626084fc980f2dd46034f0d810e02041648f0d071d3cd653a8ac9151a263451f4f33957a1cb455d4cf599ea2bfa798ca5514222b32797c24507192766792813913b219fa796c03d007e1a02795c8eb0fa93ca655a87fb15793c9e22d8c6e99ff33fc5794f258d02287433e44e589d2139433e4f238cfe13b43404f2187521f6a78fc6190da93c7600c8cde9e37244c46b4dc386be370a78cc6c50f692d2e32d82710cad286e1b18c609327264c4ed8a1b16953c5e4c589d314262d2a3eac7d516ed0176315805c85d72ba452c869b05d5348e1638d22897f122424384bf09f921a635f835910d126664cc8b0314ba1ab455c4c17869a2ffa2d8c5b7182e16c278aca8d15221be45494f1387fe3c460a381868b970f541d18b770b96384670887d49e1f01a40338722975f17cc5d74f0d9ace094a38fc7a9089a1c7a640c44b19013c2e01b8033006a35e2683c6331a0d3c263e187c916393c1e1f78b1a9e0b22541884f0381b231ca752cea515513c061568c3b183d3bfe36187b69deb0ad477688049de70a543f441ed869607b26c9c35f1b253ba65d2898c9db32c3c5858ec790022baa611c6f718453ad656387fb159d3ace5548eb195423aa63fd8aae9d4b2a84745c80115593a1e5638e6b95a639564008ace9c9b292c4028a98924f003c0098011124d391600b8019059538be26184fc83e700441618e6d03e61e32714c505089a308219dc33b05ad35f630e8d7c86131a5c18446478c92191a3eac7d507990676346819c9bcf1a546f34dbd98f636f267ec2c519f9385645789588b9b1b0c2c585cc9c271ea418780dd01b6395266cc7cb19b135f63d68d7c8a831ea42a049c58d322712184c7ad06112f4e30c8bd28137396c04d46478c4a191a151c093054516ce3d485b2850b0f44142428f85760a3a705c6311d0d1f563ea8e129bd701ac6f54ddb83b6376a698c69b1a61315615d8c549b2b004c6ca481d8f5220720cec7a903392f9e3d58be69bcf1eac75842878f520a1a0adc69f02b535be3d58d6e98df006463742b38566379a2c0c50d0b0137c61548e2e8c9719843254c5f8562317a6f1c7c31d1537863cd8e449b7b09cc70544f58c4a13d25ecc3451c991a2e3458bd89b6313246f04d878aca37c26b9c50f1b7933563d38cd4971b1e6c5c647b18f361ec20e0c62b0381357e2e38e288adf1ebc2b74d0989d63aa2648c2bd1c2931ee1398d8694430d745104c1b8e7a077c7414a199d8e2a3a4fcc5830f750b4e16b8dcd110d026601687b50fce02643f58bbd0e9a0b4a4ccc9990d361a4c5304999957a) (q (ReplayFast.packedGroup 6 0xcc01a886113751386281854089ab0f543ea44bf80c6203a24dc5e70e710eb6313870f06131f5c32b84c5102d0b965aa8527193d0a3e263853284bf140c2cd423d81961c5a108c5330a6a131c321414387521f6c0a185c70421050e1d487d90fb613240a182bb002a08f45ab806d18aa029c6f5423d80ce053426a421187521f643ed82bb04be099c5aa41d989c212fa0a1c2bb07521f643ed823d10921c6c0a1849b03860a3a083ccd3083a1a02031c355172a0ecc07d806307662e541aa8477012f21243288b2280c7018c20087eb02923282031c3df07ba2654203826d0555010e1dc87d8807f2adc37c8aba805f1f2c6a3401b926a2cec3cd81db066224ec5a386990cce1e04188830d02ba186c33681d5099e0b6c18480d901b628245a1804303b1004e35a86250d01004638b87dc801f398400688f50026018a006c0130022003c00d8f0f0022003c0098beb012e041c68b89330022003c009801b001a0eb400e803f11ee17f44ac87530fcd00360098011001e00344748211106100360098011001e23b43cc801b007e20fc344800d11ee386c3d481db065200ba108c8f71c3600fc41f87a90022003c009801b17d6025c34381071a2e00347978d410be6249c36186bd0b3e23b40ed83290f3200be0da802f126208445e384991712206c16a421190e2241c108875f1b9100be0098011001e23b401f883f003622c40178d9505c917ce008800f0026006c1d6803f107e23dc70d844b0d0e007450685030022003c009801b0be6310449487530e5618643f385d51815041e008800f0026041a1d6cf3f145900fe0098011001e187c7118c191e821ae42cf803f1a2e041e08383ac9e83306430f8e230022004c007880f1a2e00fc47588e89833187c71180130022003c5f5809712673cbc499461f8022004c007861f00352d6e3d48c190cd90ef60da822c807f0abc47b8e1b0f5a004c008800f007e0ef4476801b012e007447f8a0d1252140c5ad4f2f86920c8e1ed832291ef004c007801111ed3b260ed8329055e03647648f25974a218247bc57b11ed17ce2f989270ac6004c008800f11ee386c2b28e6096b71f2c61948f78a1a2d6a172cdb905c917ce2f980130022003c5f5803f172e386c73085690eb623da787ce230c3f1fec73045f38022003c009801b0be623d2282c5050c3e234a783c5371dab13146174ead8aae05c47924d8185720af427f8e251b01373e6e786809d4f0d346304ea189261cec3694e8f8a2210dc29c8c7b0cb9393e00e8ade944b282c00e8a2a93eb17842eb8a99003a2a222ffc50d13d217fc3c6843516b610dc51289f49c931fec54c4c81992e320271dc0670ba538c66528a3e9c5308e41b74dff958e2b4c2de8ac49bdb21540804de992aa225c66a4dc398c62b126c0c1710ab125d6286855d0ab205c44ba4d2980aa37423e3c7c50f8e2b7265fc2c71e5d32f6710806c911f15ec286888e996715ec286802d03ce1ee404c86bf0d720d641a680a51966223e4478b80996715ec286897500ab02240b880551c0925d66e880ed0a6a005c2e7843e814b143429b8e2b014a005c5c089750ab9329606c87ad0ad225e223fc5890a2611fa64dca9916123a3c0ed8860992f23042678d86990b07240364449832e334a222c44508922cb207bc2af11f2240c59d80df1122218410a80f705b131b622a8832890b05c42fe443188b610c42424c5d8f121e2c212460387be1002100c35d008a0804118445788b2115c2fec5fd003a180a61dc0c9022130160c28c58968b2c4c5828b4516192fc60f782a704612ebe56f8aed12f22b3a5d1c3af0f4201b25ccced515a92e2e4398e5896d700746ff4969802e03ca12ec35519450456065835b0b1237b408a41e385760bcc65280cb04e201b20c5c18b04f209740f18969054127d63c58d0a8347007454f40ad803a1bd40d18c991b4a022c0438dfe807715642ae85f70bf202b401d8beb0e9a27d2512c627188619740e481c304a212ec0364419803a3c1c00e815788323a820aac15702aa0c3a50dc3b30192393a4d8c26d04e6100a497c3e30fd524a6009800f002224a239bc92f159d16c609585b08d531cdc354499d833e07ea100ca21032e08023f7c63113611aa60ef8dc88d47007c58987ef15f1007e636801f14c519363268b1315f21a8c55e464d8d52193455f46a98d3a1aa22f1cae90d222bb2030c5e300c125c65b38de68f9b1f3430b8c2088d311a434243bd8d621894792414787fe10141cf83af04e6051c1de48e3856a238a497c7ad152524b630b89a891c71eb461048598c2e373240ecaeb15ce29cc5088a588fdf1a94530433998f637a20dec6c103790cce19c833314611efe359862516951ef676d816b0fdd044e1ae81128ef318943c646d9962a29ec1cb8aa88daf1b5c36c473d961e185c57e454b88b61092283c61b1c51067634682b50c321efc22583970fa6252c47e84f3121220f440e866b0a0a141c39d8b6b0a961a3437f819d035e1cf439d8b2c8973212403687dd04de196200ec4b9003a2fc472c44b9803a12e400e8b771cb11b5e3bc86d68d531aa455b464d8d3e2bea2f9c8031cc117be312843700ba1e341648f2c8bbf07bc71d43a59702289470242cb81520b2a1bbc2bb06ee0e94131838c8b970b1c73845b78d721eda2d2c2c31ce114fe1618b7089d3) (ReplayFast.packedGroup 6 0xffc0b28994980f2c445408b1715fe30cc5334bf38c5e18c40404127803a049a3e3c00917e502363e3801d1cca3a74004c5c700121f6c2c48df9180e02321b1c3630b6d1f1e40587c707c2322264ecacd14861d247704c899912327458743e196ee0f341ea84c907c132be6fb8b550e36360a3e3c7c716221f2c5724293852607fa651cadf0f962c2a64ec7cb15c5015e5458a5915d6015c576479f8e961d3400742418f3e0902516c2b9057e38945164c95892637d2642cc4116161fec5754c75946a15cc5504c73909e040242ec79905622172631c44b1aee2ea20fec31f063a31d400a81fc92eb15642ae897502e2374429b4c558f061dfc2818ab314ae28ec54485f515b530ee5438503151130b656a850315c90a8e38082a2925b140c4964c29878a2f7a60cca91154e297c4f48a42816b02d40404b319a0a29d2405c80b154e1f3c56e4461878a3b02110c57f0d6e118459884ef0441300e5308a590ff6299c5fdcd57179a2fec1fa4bfd8fd62fee1ef800e97270ae418f8b9302c608f25f5c87517fa2e4645887e896cb29644018a608327187446981930cd52c8e29387dc945b373c33e4a0d88ca390a1f3c3bb07cd28265de8bc3185a003a4fcca6f195e178400e8a8093d303641978805174a33524e4c3610f6d25665c887e702e617f2499c0d918e63292498c62b039524a615e82bf01011bf63b587690dfa08dc36a4927818a0d0417948f783a2190247ac6b1101d23b61ed88e98fd61fa476d88b189de17f241cc6bf060d1d5664282f08e932e946524747828a1c96200840705120aaa164c2c901011aa600c863119a512b62c284ac8ccf17bc66f40bd8202040c04f80bc8c833c8c3408cd31d363c722bbc16502c60c922b7c329055e2e245fd8b4c8a3b150c2a485d718c5146e2c4835b187513962b187b489832b5c25ecadf10022b8a257c7ab0d5111a62608d68884b2d946c543e7988a1f621f2cbcd07ea0f9c1f2800e87eb2f343f58daf0bf2003a1f8cad70ff62b7a1f0c39f1c2103060608080847b3b5c0c3422b87be0f7400742298a2614440408787037b10ec0de41f58c6207d464e867e844315747568558843715bc5688a470ada2afa106c20d148e086c28985110a1a02042bb81c3157e1acc68a421b8ac6086a106c20d0d662772106c563041a086e3ce89dc810718943bc89e90105083628985110a1a02042b781c31a2907be525872d1485078e00781fb1da5066613881cc8107360404141818c5a1d1433388fe82ff18b425e8d4f03310096012898a828f19f41108684810b0f4c007403d9c4a1a1401e813881071e2c15e8e250ab9016e28e851b010100f60b98c28804f0d44013803d098e12f4264814700b60ecc17881bb010218bc288854b084a14cc7128083101e2232041c351076635ec041405b804e00f426384c9028e2f3c1a8805b010a07ac0dd863111a2069c38e86e31a3219fc35d804904520fc416e87f0828f030c2898538810b009c01e84c7179e02042888b5d0e39016e013803d098e132425e835105e60bc46bd80c30376020431785110a96109402d85331c4a020e35c858c81030204041405b901e009c288803d098e0d446bd84bd0c5e152c264853305e6030c17881bb084a38942c6403d86a2328c1d78cbc804f0d443c482bd057e009c796817f007a016c21b84c70e4a2e8c06482e70301016e01e802702fe2f3c38e403d804e05fc15f82bd0f123cb43c58351007a2f3c62280850e422e8c13880c900b5021626480fa80b71c841548233045601240f7845b0a9619f42728755003a12ba01ec351086e131c6228721174609c40648180804f0d4435a8027098e00f402d8c45174614c407d405b847a016a01ec6bb0d6a131c21f871d1b52270402d8677019201246f840278d6a1aec15f82bd0f161e24013806b097a132429c80c905ce012407d871d007a31741fa8083810a020c007403d8d6a1c741a886790cea08a41538640804f1ad435c86bb057e0ae415d82bd06a20ebc01e871d188a1c840138ba3055203240248df10cf219dc62e814703c6106425741e387c20ffa0a3c78b0f1200742578c950fcd00f61d786bb057e0af41a8805b0196032438b806d00920aa46f881ef0cf200f462e84a5001e101c0b2814682ff016c17382bd0f16032c38b80c9018618b41a88f2d030205fc03682a90466012422d854b03331b8433e4181898e10bc0368049107105fe3168c030f1601ac25e8641084a152c33d8049045d016e31684690302300c02d8ddd02fd06063c585130a223a040dd8f2c82ff0d44689820d0e4d016e23483511a2618b4387871700b61c545aa887305f23b0c0f1878b057e009c0cc8539085e104c0bf86810e8e086c50e818102a205ac1fe4469988211a435a83511a2618b461b87271162131c3a38539001e27a43c585111d0206ec04044698d6a1aec1a88d130c5a022c3a481ef11d230dc39384c70a721444286846891d3344c316871516aa21cc3c586851aa214e2458c6b506a2344c3168c370e4e19042638e810a7206ec2898511139120fe29d85390a1a1632091c1230b69206e1cf83d3080517ae1b089f887930f242f58b2a8e732bf43508a648d33033c782466791121bd2321c01d0c861bbc3768da500d6353a321c01d0e221c4c6a78da50de9187e2fc85f7001d17ce6f98e468b3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126a230c7c508c117ce28785f28e9b05b43de45078f52141a3a3c9291ded145e6238e58821f145c08740e58e8a0392370c2b5185115be3d5856e8d5f186475046518f562d32327c7ab1d9101863d680608c0f04a4786460380b636ea289c2bd0c0d0afe28782be8a0b0ae449344af8d1212ba26cc7ab18351176286845c895b1d145eb44a58a22342a0abc7af02ad0b1659380c28263144416240c3858604c2040c0c3010104960928080825304a404040eb81d6020205fc0bf010104b60968080816302c404040a981520202162c5130101029e053808082630b140404017802e04c209ac0170269005600a813087d7005409a40ed802a03b2077c01501dd0f8e5718af10bae2b4a07ec2c701f901ee623807a8797200456f430d8a421ed20fec75b148901ee03d830c83e72b2c34a8a54821f2dbc2ac40f19a9a02b45de85f9001902b66a687e70fd61d2c1ef800c80f7310c313810f00f6153c286857b05860b144f6843716d101ee08786270796162403d878b0a26144404080ad176e1ecc07887e70fd233b407781f309ce0f8c3be40ad8e9a1d2c7368bb70f6607f43f5407b821e01ec389862717421e3469282c5010202b43a586e108d62372056c0ad0fd2129471643cb977e043a078c3eb0fd101ee03d86bd0b0a10ec0238cc1095902be05780f0821f141426c8c430e1e2eb4301803913320f2c3f587e90baa1ca43a588b1090a059c32786511d563bec01c869718aa043a34bc8011569043e08789ad08963bf45ad4651818e219a087c5630aca15b451e80c7021d193e5838ae3152e29945788ad31582112c0ed85030aca2d6a1e5cc430c06396c5d6850509b21c4c3878627077e1d6c1ea8d4d07be003c3a587e70baa139c75580ad0dea1e3411a8501079629fc5838a9714ca2b4c5248ec915810f2e60f8bad0dee27841e5856305fa1ee43da83270c9e19445398a310ad229ba328c79704f60e5c45288a71116253416b87d3016e16e429d43cb9df6194446b88a30d2e31c413d8aa5146a29441e58a828d2f29b413d8a9a8ca3396c50c8d3d0a8e2ea406c8a368c430d5439246078386069a28ec4f30a39180e2bd850d03ce193c4f645058e220ebc1aa87131886203c35f86510e8e0be227dcb1d155a2a5c5698a6513d2292200dc4070036100226cc01d061b1c3c73f42fd98ea2a6a164cf0918f22ab2163c2c705910a26264840107fe0524136806c830314f42eb8e4f1ce50396316895d0301002e2c3800a812f260407d401b8512385a005c00b14c203943ad801b16260cc455e86af0ace1e6c50f89df132e39640ab8c41003a2c2c6518adf0a06175c17e89351676133c6f0897900c234cc220844701b6025c2108a7b055e20ec3108617101a202457c8833195e075c5548e510619108606480fb06a62e546898b54812f1d6c58987910f262be453d835307662e5404b84fa85fb2e343d88a7b0f2203ec5ca8af9025f1744424401b96260cc455e86af0ace1e6c50f89df132e2c0c73781db00362e343d8868b14f61dac3b68e5915f2318c09785d715bd006e198879b127624d400d8b471676133c6ed8d6f01ba1dfc3c08d7d09b2314c41940e5957a1d6c54980e516062c4c72c8157188221d400e83db16161fa42ea8adf0c321ca42818a0481cb2a4c1a3853d0eb62c4c72c815710ea0f6c3f4874f0bfa060c3018405076a367a005c75b05fa0d7455e8b130ace39640ab8c41003a355c5858ca30b9229ec3c9800b15260cb415780e5171a1a1c3268625195e13ec45e8d090a22108227dc6250cfa1a043a78a1d09f6060c301886d16ea1c6421e85cf099503965498adf0a06159c29e879b143e277c4cb8937126a234c2828b3b099e184c31086171bc22ebc57c8441088e036c35a8caf0d02202455481d11ca2329a005c35d01ca002a2e4c02717290bf655e875b1626159c3cd8b031cde1a5c72c8157188200745858adf0c32140c2eb8de118c6235c42f893d05fa1e443c985c915f10bf60e8801d15be1e6c01787b1055a0bf46eb8a928b93286c53d455f83ce2b3a28dcb030f562af444b84f310c2361c067888f159d11fe0678860857f031c2e48534822b2c543e08e4f1b6903ce064835b0b1200e408a88190a36058c23f8bf701e6157c15f843d1af6181c17a447f8a360d6c2c4881902c611fc71f80f28cf334fc4e08bdd0dd9162e157861506521a3c1de45578b1632e218dc31b075626245aa87d686371f6c2e88b5681cb0f6c3f486770e9e03947314317855e06d467d40cd93ca155a01ecb170f4e2a4c3d28acf0f462c0c3cd8b130af614345e586b119fa00f46718e050cf20c5c6ae8e2b1aa201a426280cd0a690c5e58b87a5159e1e6c589803d0f4e2a4c5c0857b1d4500f658b87a316062f2c67e8bf30f362c4c3d28acf0a1a15ec3d38a93007a3b4c233855d06361ee201ecb170f4e2a4c3d28acf0a1a1e8c5818bcb19fa1e6c589803d0aae15ec2ae8c39062e1ee261ccb170f4a2b3c3d18b03179633f42868bf30f19155e7128557187100f65f9850d02e6003c14b85a5007933f63cd8b130f462c0c3d28acf0a1a15ec3d38a9301d6157433c8e1d19f927660b989d897972c5c3d28acf0f36079c58942a5854a2b4a4faca8b13ea2a1a110c221179534660b384009a2f007473f4d15803a34163e38e7e945b0af45164cbd880e) (ReplayFast.packedGroup 6 0xd542bd8acf0bae140c3de8a9307330f6c1098a1d0fda0da60b88bed0e8d06ce2de84f10bb2124c26b8479118607e445a891306d21f4a03ccaed0b7a287c4cb89df0e52027401587e10e86246c03c864b11f2251437f870d0fa606cc1cc882c8c971ca404e802b02362bb42ee85bd10b622cc2cd859d0a061b445678c5f129519262818c8c8a372004532419d8c962c2208ac9ab027a270408a8a928233192429b411596061eac0fe866f157a04f458b8aed0ae625dc00e8adf0b7a2c2c30c8a1f132e277c394809d0056046453086bf06be39dc57c81150f722f542bd819d1db90466394813d162e027401582b516062c2c30c8abd03fa25dc0ed832f0bea2b3c4df86d90e061c14367857b0e5204f458b809d00562bb400e8adf16062c2c39d875b143e265c4ef8bb117aa029428d88a504f6317c7288119169126fe3cb894b8af62ec453d46d9957a1ca409e8b17013a00ac15a8b0b160618640fe85f5159e0cbc0ed8aed12ee007456f85bd0eb602342bd8bb117aa1b6405287d30a36252a337c7290d6e1af4361813d12ee39dc4df8af9162e29845818a19152602740158db90cde29ea50cc9bf0d6e04f44e0ca19162d26fe35b89ab92ee20043734977960e2c543958b0e8b4b169460848c78d623332456c4f70d5a1fec6758a4a91571aec5b6401b8766006c178486b8af61ac435e80a483930eec0e4886b0a6e0bcc21b892887770bd41dd82f889fb10ec35e85850916121c26f84fc8fbf03fc08080bb02f2325232ac2c70ef10eee3c48e8f12510bbe17783b996aa0ee445542ef87420bbc42480cb077614e432a843713590bbe46388ad1262197417787de926318ac4e048c7874214e4456c43d1b1922ae2e88b551092072445582f70f1224a421b865c91572d540e485d1109214c432e81c1138122a65b386508b833744775843f0a6d06ae2e081aa8dcb03646a98804802f005c163438191fa20f476882af15210a5e14b83808ccb1eb45a745e9918e28c41978a68891f140c2f480d70a8d0e6e2628bf4850319ac1408664869f15ec1a7834301490bf62be8bee834702fc088416982562cd209cc1390d0503161a983af018a3614200411f87ae0f6400740ab815605a400a40ab815605a400b40b38456187c3f5402b8eb628d40598a6b1262068c75287d10f8e31045548cc311d62a7c4058aa715363ce45288041066a00ac5518ebb0f32284447c89031166037c44882150432074414f811f177e2a842bd87fb155e21d41ed8f2f090a13bc3f4411f94d60cd44bb89ff137e2a0c60f81d305aa0b6405d80b9073622a445688ab174e2d0c4168455091e047a015c75b146a02cc53581a31d4a23ac52883350f8e2a7c66186b10c4a2edc0f38aa11506307c6258a9d0c821b940158ca48167068c05982fd06c70d8c304cf3701e50bf61aa8a3501662a0c0d189ab05fa1ee42bd86e5034626ac54d85b714a201040598a83065e1ee42bd8a9d15422aa4759801d153e329446f88551002040407f8aad02ee02dc1d9801b05f102ce58e80b303460d0c6658b1d05720bcc75c8b270af62874304826f039a10f41d74b2786863ae415c82f304de26ac2f88843039a006450e8ed5087d2c7666581a3060a15ec58e8a1d0262169429c4a1d86860ae40fb8a1c963b0d0c5548aa1057214b41798eb904de2d5474545a585721694552c78d0c5e020250ec31d1736286e0b780ee940b31f4040493192622aa24b8c5891b9524c65508ea9154216e40d1801d153e16f455687d70fb60e446de8a9d0a06175c6618a9b0aca24c42c48a3501f623ac62083b714d6294479c8aa710920cd46098041154628443cc88f91206133c06f8891100a085416a8a8303a20f6c78049319542007454f85bd155a16e43eb87db1b7a068c3da86b914a22eac551801d153e2a742818bb1177e31045358c1f1896202c6198aa68397065c0e548939126240a346c9290f19068e3468aa5140a29444b8834915422614554875b146a2f040d18a9a8cbf03ac44744fd887638bc27e8d450cbe01ac49849718d1a25c41aa898515361d6c51a8aa9140a29445528aa1143615ec0d1ca9d1d5232040d14a1b976225c65548eb10eb61a345d68a9b140a29445418a6b06522aa455281db0f5628d43278a9d0af6029444780f1019e2a9c4b88860940b0d7c5ff868c938318a4040468d954a2a8c75989c1140a2d4c54d868d069a2a8400e8a9f0c2a02643dc8a350af62a7428185d71b2228663948e38940b2704759801d153e1d6c1af802d15521ee42bd8aa1153a175c7668c411d1527065528a511d66007454f89c10b1215ec2c28aa1146a2a7454d8c81155127064e08bbf150527063da89c11541279621380a493832a9452881db0f562a8c3478eb315521b144008aad1882155c25f8aa7146a29ac75d8a110f3203da4a6c6bf0cb1202e4a6880a85932ab4164801d13c126b649482f693030f6c1a283fe87430e840e18130929b007474e49278c5e18c475b48a7804e359244bc2b5101a20244198e511c51222e2bd85fc822b007456f811503fa0d6435f87b90b462bb42b1857b159e0604149c5030f7907fe1498ef303fd19ce33981f710cf04c43c648198c2a1df23e2caf109ee2c520cec79503390f263d283c8862f1e6418b403b803a00ea07bc32f01ed1ef63d68ef48efb1ea4631449b8c32)) (q (ReplayFast.packedGroup 6 0x313461682af180d0e0643c82a3033a198409e817d159a1cbc367436999fe2b1c00e870c84330b340208879027a2004587875f0da106ce40081b283df14342bd8c2f073614da09cc7b50fce1fa47078bcd0aa604e20cec13d00f21ca40ce87e70fd2108c10c813d03de1cac03c819d0e521fa41df80650f6e1b9c00e880f176e0d7c381421980ca27220f7c0650f6e0d8403c813d033a019439487b70dce290400e8adb064e1fa41df87e7101e02745db83dd06be2a3c60f861f14ba2b2c3a48c92827b019403c8b170e52203c3f483bf003a29ec3a383db0e7501e603287e1027a01e40fe803d024e2c543e3882d03de2a4c10c82a3159e03642f385030a8e237c44e87b7101e0c9c1818cd5131a2aa41df8f2a854701940f3421980f207f43f0806519fe15a42af41ef80ca2eda093c7e11cd104563178631010101e639683690e5a01945db8a910fc204f44078303055e1ed42b187b706c20c9c47587c7105a079c67f8ca9159a327428183bf0faa3062032c1150fc21d6c03281ef03f9019608a807900ca1cb46424065822a04f403280790eb61f1c41686b71e661f843588cf50d721a1c0468b0b007a298430b804119fe176c2b982190af614345df8bb112ea2a4c18184410f320c5c15783810d9a234c47285991186049a10cc115027a1adc79987e100f21ac43e3882d00ca1ae45308cff0ae6010467a8b0b0c2e1cfc3a0803d13be1d6c3438acf0f060d2400d83030f3206d419a885b005624ac6e6887111ae23e410c848f0545216e1e78f2a8f072b3c08a813d0d6e3ccc3f080790f8e20b403286b914c233fc2b985db152627a455481431e560c0c1df873a87cf15b44f44065822a1f8403283e71615019608a80790f8e20b428187830efe140409e86b71e661f843588cf50d721a1c39687410e7e277c4cb8a1f03fa298456780410af6216c18181b5066a08b44388895042a2efc549806503a631b242dc11500f21f1c4168503173e2b3a416cadf0e5a2b721f3c7fb19fd04561f3882d10b62b2c03c83d9151e045457487290fd20efc4498bd5115a237c44e898d10fd22b63e38adb194a21fe3ad8a4090b720b41f383d900f21ca408a87e9077e1f9c2ea87c711262f5439d885b0dce1cac44d8acd1522217c43f489380c60d6407d8b950132188243fc7c715ba140c6e08ca51576155c521485b822a0f643958a91105a2b3439487e9077e26343ad8a428e7707f456f8aed0e762b3a416c729022a1d1e3f487e708470f7430f43e78e5204543f382830d6e1ac435c83d900f21ca408a87e9077e1f9c3e38687011a0f9c38284230e8707f456f8aed159e29ec39dca931dd23292382cabd15662aec5298ab7156200fc5428a6d0a061c121f3c0f307cd108e3ad84228e1b2b5c52c8aeb15ce2a2c53985030df21c1630b87ad062d108e3438079022a1ca470787e70baa0f6433086b90d621adc2fe84cd0d9e1f1c1f3817d103a2b5c51e8a8b11f2140c2b6842282fb1ca43f483bf0f8e1c0c0be8ad9147e2a343a48f348e0729e452f8add15220ca41578c9c82fb1ca43f483bf0f8e023430b817d149a295c5178a4f0ccb1e64281832b055e19920bec7291c1e1f9c2fe87c7011a02742f4873109ee159426687290fd20efc3f385d50056307c36c8799036a284447c890112062244459845311e6037c16a8cc507220e543ed85b90c221d7c10c8041147605f4281811b0b351b665388a3114d219be6528ba517bd18865aa8c7b0cdd0f9e1f383b319421f6c3ec862106aa19ba367ca0712fe2ac45668a5515922b1c543875b14720cbc1f0802b0c7629bc34bc0fb172a0ecc1aa8b550cdf09b465e463b8ae613dc3cc8a111202240c229889119d6102c679869687b31ca471c8114824f182c23c4115822a2c4458b819d0d6233d435b8ac30d7201e43438ccb14962c5c53380f500820d2400d8a81142206d419a890301be1d7c10c401b85722e4c00d83d9047904565888b17033a1ac467a86170df21adc56186b914ce01e43e38ae50d0e023454c875f19fe04543ad8ca915aa30b46268a4b0aca0c5c020832f194a0c0c46d814305b6207c01588ad043218ec3de4115958613dc533850d0af62e7c5408a111202114c1b68a4b12ea01042b98d1a80f3045403c86b10e3a049a03cc0791db10da67638b0e80f3045435886b90cde1a1c394807915c62bf458a873d14ca2b0460a809d15e21f14015875b149201042b9875f0d9e2b4c1f185030da20da454b832f194a26a446d82db103e086431d8cea8da3299453f8b5f14220cd444946cf8eb62994286857b17622efc53f8b5f183e17a4116887104311a5e5ed842b10fd192e3ad8a4915e2299457e88fd09e6284453f8bb10af62b4c1b484f1994a2a5a03cc1150d7201e41cccf3d14c101e608a86b100f2185c33140798cde01e434b8abc80f339fc08a86b11cee023403c81fd1002084e3ad8a3c80f31ca435886b90d0e01e4109880115ad0da61aa839884271ac404e802b06d2084c26bc7950cc50da62b18573176206ce57381b314e5084e04e802b0d621ae44008ae70fce06cc5398213158e0a0e6ab861e84270d542ea80f50a7a140c3de8a8b042628741b441b3866a380a03cc0410e520274015866115f2168c56f8aed0ae606cc03c82390506135c53d8d0304f6216c47c44d795da03d404e802b1762) (ReplayFast.packedGroup 6 0x63c6ff8c650c2e01942de850315da234c40e87a911d62ba20c7c57b185e1cb43dc414f818214e209dc7d11cd204640788dff0eb6001c24c87c30f2e0ac433180650b7a140c09d80a1942a1854050413b91d616ac52c872f1379049e3f387e9077e05cc13d85fd046a139c3784007800e04663e88d16800f001c032c3cb15ad001e3e18065023212643cb82b1024e16f42bd85850b12273c4c38a8b158e28f455a85030f5a0cac4698b7f0c2606a40038ae90c32193c6438a5900f62532003c5030f2e1f0c15887ad11a612641958b7f031e06a430983970566036403285850af6158c31c87031146198435888bf086e334c0e888611136217c185848f1ab2225c0034127893207e43e183970f2e1f4c37b814f024e371435882d6824f0194734812702320aac09d42d78cb20c9c6aa42ab8efe07e41cb87c30f2e1f4c38188b5059a285430c861d0c360aac585875b0b0a03c457681ab03023aaa155c7c30e161c244008ec7139e261c0568cc70baa166a0d5cefb159d04ee0a7812703f20e5c3e187970fa61bdc0328e690232126415882cd0b121cbc5bf81a90cb21af409d80f1015a396c2ea88d31d56140c77d414f83f20e5c3e187970fa6019408c82b10c261894313813b86fe28543d588d30a0615ec2f68ace824f1f4428b4119824e035c03282b102321e5c1a48bff1b8a28544008ad70af60f6c56385030f52246457580ad178604de3f488070e96121208cc0650ac61c0c45a849903f21f0c1cb879705620d245ff8aed03fa265c4ef8adf1b8a29842de8b03066a1f4c5ed82b30af62b3c28181810b32141c25b40a18f52234a032cbbf024e1cfc06b8bab0f6a285424c83970f2e0ac43dc832705ae02dc5bf81a919b61af41b0801d0e06228c0fc87c3059a046403287d30b7204ec61785351cb614043c5813111a624640ff81a70c36321c11a80ad06e617540508eab1002273c56b81ab14b104663c3811880cb1bdc093873f01ae2eac3da8a1509320e5c3cb82b10f720c9c16b80b716fe06a435e868706c2007445187d10cba10f41b785d30292053c09b8067055603c4447806506fe033c3a081db1bb21d1e4008a608e8328543d5886111322d1c74c8e8310022c2a155c499072e1e5c15882d719b6049c06b801d0e06228c3e182ab077e378c39d80a10eb2200438489cf15ae2ba455a8ac714b23afc27042ab88060aac6cf808b010e2daa1b7c7c3072e0ac41668c2f0a6a14043c5813103fe069c11a836f077e1fac2ea8eab10021d845458a5915d228f455a8d31158d1cfe1af8c608e5f0b342f48a4f065628ba396c32712851c0e50f86d19002283a367c7ff141d1b362178dcb0a6d199600e80d70831180e02d860319ce16d2307c905108e05c407645af905217f42d7412387420ee40648538816b016c0a7814b024612a405a460d817e14da2f3cd750f2e371a2e0c26f029601b22c5c0c30f19157e35e860c8aa70b1c3c6451b85723c9c49441c981920722211c50d0af638142ae81710b81035e06b8c411cfd07ce2c58906832305ac00a405780ae2ba204dc1f30135035e73f8af316222c5c0ce87c701ae2c2430c81910a36299c0168cb315862b546168ca90d26108a28dcb11161218643e38af3162e067434a836d15aa30b465485571586108e225856518150da635e843b0a3204246f7419181ae2c240ce8b170f8e2c4430c8a4b06d2299c211887d17620642211c19d162e1f1c588861914960da40238a6715ca2bcc6408503158616142118bb11501108e2c28b11011a0b3427e8aff0f322efc7674369805a32cc5618ad5185a32a46d9419194962a0419a8b0915aa21f40f3850d177e2a646f38907121e162c44e8aff19362eb443580cf111d035e3e38ae515e628ac4d189eb16222c5c0ce808d06d21a1c35c86b70d62299c5618aff09ee1be43ad8a4b0ae601042118915123e2df44e68765092a124c14d829d053e05945408335142206d448089031776114c06f87df08f2085406784410322034c56a887d0c1d034e06b80d3165905961aa83b307fe101c0b289a5030d108e3ad8a4b14ce2bcc58b88fd09e6284454083551762006c43e8ca515310da63e3808d176e2724475880f1986079c3da8a991496299c5408ad5185a32a46268563055e393460388df0c4a227432081d106d10c0e220854c85471f9c4ec87e8836716143ce843b0262065c45f419d833a330c03c417d95921e64537413d958e2a2c56b8ae714e6199451e4079833a23ac032819d13920a8c09e80790e5205f431289830cfe11040e881b3064e0d241aa83030c4a1ca433f898306aa0e6c74d84eb11790e6e32d819719bd0e0627587e686072b0c67f8a4b14ce2b5454c8c4d060613dc2b986ad0082036443088c908f106ce032819d139237140bec1b3027a01e4032817d149628f44078bb707022004524417d836604f403c806502fa299c52c880f176e0e0428d41b390f20a8c03c8065011a2b0c00e880f176e1c120bec879054604f403c8065036605f44078a8086d32b5454c8c4d1dc908663c486310c5e02043f7417d8e52023400e809d101e2edc01587b514de2cc45388a7314d227e42b1817d0a0636743de41b3827a01e40328729059a086457f8ae715ee02745db8381005606cc57e421980ca2edc1668879054604f403c808d06d208643e383811532))) (q (q (ReplayFast.packedGroup 6 0x6ec4f382210a9a235c46d88b5168e1d8c335866d13a6184c30c872913b601ec13a427b93d61ccc4ef42758f82273c37685bd1c4d08862eb89ce837706b44f181391396140c0398035006600dc11089db0c3206ea110c1ad13c604e44e5850300e600d40198037075a274c30a81bb89ca35e20d6c9cf031f200c4ef4139803a27ac09c89e30ff2273a09dc7fb13bd04e600e89eb0f8e277c3f989e680e7277c4e78037006a1a1c3d4818f13a61d8c486885f08a604ec4db861500e6278c0198139035a3c2c2a685690bae26bc4e5835b0ad506b628189cb003a1fec4f5418f80e6278c34387a9006a00dc35e89df1386273c2b2813911822e14267866b0efe208a09dc07313c61a1c3d48035006e274c3b1890d121e114c06f89df020e1b0c4e781399386159466241078d0e19844d986c51a960cd42ab89ae80e704e408389b70f261ebc20c89cb0a061a1c3d48035006200cc01b88231af201cc46d8615066e207c5a389d3136619b436089df13861d7423c4107820e04e62b389ce820f1ebc20c89cb0a061a1c01a8033006e35e430c861513b6274c43d89e70ffa277a070c62b0c521832039c7b111aa208a038c05714e501be4f087cf15c501464fc8a72809f060c0708112809b1ae4002c62d0e8a19f41c082a28007287c00180051455000e00189f3031e288c3818a2706be041c3db804d112627da026c00313e6063c5118703144e0d7c3db86c300de01c40278073009a01445ff8f1707c227fc3dc85630d0e1f1c5058cb30f9e01bc038804f00e60134028810713e218545038a170f52140c229885c820f063c511800311d627ca081c787020d03ce1dc8539087a10dc63389ac817b08a43ce409584523432049c9310cb5024646881bb0261023e1608da080fb0ae41d98e7a8007000c50f4021857201f2001c003027500163fd8a0e8007283c50f80030ff62892001c005140601bc038804f00e60134028800313e2287c1018021011e27bc6408b9f140d023e2c4830501e500864fb808f13de0cd4010408f800a280c047856506da281a047c005140601bc038804f00e60134028800313e2287c34a836d140e325c50b4021800a280c0378071009e01cc0268051000627c450f8695011e02444f785731902281c2bd80a50042223c46580cf1bd900160378071009e01cc0268051000627c43818a27143e1a5410180931456155c25f89ef13ee0cd45d68c41000a264a049ca0f0ff6287a010c02113ca285a001ca1f0276000c4fb827502721e2c3c4804f00e60144038804d00de09ec4c98093012a040c4f781ad143e067400286b1017a281c1108a0f14060a5c2b98cf9035222fc32c84270dee00844928764817b1ac4049808f012202545d580bd176e158c3b289fb123e036463941ad8406040c0238003143e1ab43508a0309fa284a081c27b06c233c45018a1f033a1ab400189f704ea04e43c4804f00e60144038804d00de09ec4c982030126023c00288430d620a5c2c188f7042d000e09c82030572000c0c786091445040621b81228007287c09d8a1f000627ba05ec6f70df21bec5098a270d620c22001c27b033a04e44948409059a09d4027807300a201c4026806f1326269c049808f0122257c04a8355101e2ec46e286870ac63c5c37c80030eca06b448f884f0206040405e809f102109d609c82ab13ee0ae44fd8275065e27ba13ac139055627dc15c827514460c9c10189a101e50aae09c827514460c9c027807300a201c4026806f04f6264c3db8dc51e2e287c0ce86f9055509d619b833113ee0ae44fd4139861609ec027805100de01c4039804d04ea3c5c09c81a90566000c3508a1e8007013c039805100e2013403789930126025467c8003123e287c0ce86f90ec90ace027807300a201c4026806f04f6264c13a8f17027206a41018093012a0c9c3b88687143e067437c82ab0eca27dc48f88fd0dfe289c32289ef065e006c4fd4275827206a413d82751406063c5118a1f033a1ab414b8cf9064e371214bc6b10c4a024c04a88770006114c48f87650dee2eac32b856306fd09d60c78cc3144504e609c830a800b01cc038806f00a201340278f171a9200145084139809e01cc0288071009a01bc13d8993143e04e437b86f9142618946a1413984f6067450f827513ee0aac5078703144e287c3e38a0b0ff628ac6ab82b3140e0fd409c861f179a14341ef829716661582159c5030bae0aca155c04f00e60144038804d00de09ec4c98093012a1a1c358876505563c5a159c08f01221edc3da8bb7064e0d842b189fb0dca27ba155cd63142109d61558a23143e1b4451383b304e90aae1558397016e0acc047809107960ecc178835313de040c5dd893d096e284c06583b91bf912de3c886a50f610f2e1938bf885670acc50743978d9e300451342b38ae215d42b38a03056627ba1bfc42700410dce62b80aa86df1fcc06b413b8276288a185c18f14450b5e3fd80d68567160450342ab8d9e289a13dca1f0da2310451341f9885e14da0c7ca1f0277200c507412786be1ee2050c9e313362cb2003cdd3000e04640c7880115f2019400381f9072e1f0c3cb813b0fa631a437b8e6911460ac407881ab024e140c3a280a0831f001c0fc83970f861e5c09d87d315ce1c1c576413b8232001c24c8bc70f860e5c3cb87d105620b342dc813b190e) (ReplayFast.packedGroup 6 0x15d63c680390ad704c40df855f96aa03ea24ecb551b3503163c6850d0a2204c401c8525018a065c66983398872366a062c529180200e61c1862506721234453849d0f160aec49482b90a3628b421b80391696196c2f982e70a72132406285d2893b1e34098849d0a52070c21e8e528673196432b81c3086e04c4346426f8b9e17444248816821b0ce45aa401f803e09bc08683099092174471a426f8abe007c08683d30d0e2c4c18486870c4a1f5c3ec8b0516aa1a4c1378d0f157d157e00f810d05de007c623855e86eb17f400783750fd5157e0868687003e2eb40f387b513321894320839b087a14ac1b4c86d0fb5070629d853716aa0704098430786d213f200fc68707a6007c69a830706d621e2183c30715f200b455b869311d62bd2183c6870f3229ec34f836b14d9007e08683d3060e2c4c58f85c9003d15362a686a113711536530868f16050c1e3438b590b0a0c1c43c410d8d0e04341c18d9d060e0e0c6ce83550d0e1eec2c2887889a304c428681f702050eee23288dc821b043472c41c781920d5c0e383ba89431284098410d988e04343cb868716b2161440784d08a8b2ad434d8ae889a3293453686ad14f5043634383d316321ed41e98b19021a2c1c2c28ac10d262c52086c3d31632043457e84d10b0a2b0434f85a289a336742f887390b4504361e98b19021a12a61e98c47163112860f586a8821b29945d5858515821ab458a40c580ce01a429c85370292163449c8353018a24a44b4810c893b1e1c09881c30cb50f4e1e9807687fb1e1c700813087a70f4c17783fd0f2629ca237c7d70fb2173c43643fd87a60bbc3c98ce487db1db43b584d309a2302a1e9c79115ce200c57c43898f22200c5734261847208ec0184253887234e20d2c6350de505ce63d828882d304b4301407f845201fa095c46f0e3a132a05ac12b003a02d41f68b8682172c3453c832d152102d60b983d302d202d400c812b0a1e059c0d288290c06127429c853304a60e7c23a806704c2372c08583fc834b059c1e9812b1be6171423a8261103505ce1e980b50256143c25488291ae637cc1248474816b04ac16380b516a20f4c6b340b5834a0b1c287817302e2220405a8828834b0b1c09580890a1e16c40b9838f0c0e06943c640b582560e246b384a1049e02d403642538032021c2878df304a620a46c5849d073d141e02e80fd0c0d016e02d812d0b69129e5778ad1094e175c00e8ae089cb16842ce83310b7e016222accab14c63b9c54a444594de140c53844098b9e2d54436871b0fb10aae155827a80531a6c0144407850a09ea05cc0b914c900a622581db01b215b41978c3d1af2237c3c0802881732b4c5608a490c9e29fa050c05901720aca001c0030141034e0018814806300c400180d287eb000c31d43eb8062000c44b43d9800600c464a43c9800600c41e443cb8062000c22243ad8006384a1cbc003104d0e0600180311ca10dfe0188003198d0d360188003196d0cc60188454804700c400180228643000c697430b80622022164c00300623362160c03100063372159c03110190aae0188b42854700c40018b2a852f00c40018832850b000c018882e80a700c4001805280b3000c02c427b8006209213ac03100062e3a116c003167d08865348c1f186507e654987fb151506ee0b583ea835b0c8450d831c831f05b4458413b9d7a2aaa083c7b70f7215fc362406f80de0b22055c0ab0ab9010e1d98725006a010a03bc7af1cb101ce3d787b1003e298425b8af8806f0d4c3d78587019200cc5c54035880e09b4392403392521e2c06481f88063273c018818f13c500c601889d70066330c4e14033939e00cc09d89ea8067277c2388035138e00c44eb8033006e00744e589cf0a0608842b2854511b6207c66286ad11d626ca01ac03113ae23ac4d9857b176226dc2868035178226ea01ac0730062275c67b89c313a61a9c3ad89af066a352c4378b3b10e206d401a8033055e0c443b9822c80e700c45da89d6806300d401b8073138e06b401887730f461eac4f589bb1992273c4d780770abe305c4e189b30ae61a6c08387b713be33144608b8501e20f643344107835a00c43d58349137501de0d68073138e00c43d589bb0eee1dcc4e9810713661a3c03b8327068626dc0da8d4b10e215ec286822c820f06b40188073138e1eac4dd834d173900c603989c7035a204c03989c7035a198401a80370062184c30c861513b6274c03d81bb0cda1ca413d87e90fce3a5430f4031835a01cc4e38d11121e037c0dd803104ea26cc0838d4b066a17ac4d7427580623444487889d035a01dc193834d0b3d01de03989c7173a06b2018c073138e06b44db803106b22e72018c1ad136e34444878073138e26cc0188367137500c603989c7035a2fdc4d7889d01be00d40188033065e0c4410a82b5035201da0ddc90f113a037c03989c7035a00d40188033037626dc41c89b304ea08540d4836713760c4415a807780ee00aa13ac073138e2f140d641bb921e22740d68073138e2e7419383490b3d06b60d689e282730e7415d8d97050a187a039c1bb00e6274c34489de80e704e44e585030f5200cc01b82750442153446f889d037601cc14b89b30d2a277a14bc7b7064e305c183859f136d09d60dd89e30d22277a0ddc1391396140c3d48661006a00cc01b81ad13c6)) (q (ReplayFast.packedGroup 6 0xe433980d301fe0c9418e8081010e15dc00880ef0f0e04c40d382ed05d206fc29d87dd02a23822077c78d124e14d2040c0ef17da04c4040853481ff020c17782b901fe0c640b7821901de219a07fc2b901fe00e2069c2b906260ec40698324826b171c171413387a62ec45238039019e036454a82b901ff19cc2e140d382d606ec099813500d2034a065c50f0b8e357c5d08b5d0c6218bc0b440a38752099c1228b23010218bc5d0401185de081c15c80a305ee032c008806d04ce2c8c5ae878d0c62095a008c06b0b9e004412a40a39ae20992041cbb107a60e0c0d98a47041a020c3c581310386028c0d88e5281470f4c2868ad10a1e2b841c18131038606243c580390d662afc35a8a630082189405b80cb0a520ff437b8c43161a125424980a3152a19cc28982350bca03fc19382f1063a0e741eb826481ff1db43b587670ed203fc426884b1226133c36a85490e52110471e40a387a61dbc3b68767065e036407f83f71096075c2678805091e165c051800281070f4c5d8803907061acc55f86b514c606cc5238041041a1db447d8083152a2b4419780d9039202dc07f884b099e129c40241c98a6a14dc26284370ca61b1a0d9cbb107060d4c0d041b1887a14ec26483fc834303240e48c91026102c606b82a50eda00ac058879514922b0473a856d09f502c651f8a5b151a2adc72f83e680f3169450e8130807300e440780790162037e578879714e502c601c81e700f2367431280df0362143c3c6801d007202c406b81a109521e5c65a41a1836618941cd843702f6068442941b195c61e5c53840b180f2367431286811e46037c01c848d016212a43cb8a710a1e16bc5d68df31d362d2a058c62501610686268858a82f7022c0438f3a81bf01e46ce8625007212340d081b301be07dc0bd84a10bde196c10e8dc482f700e403c8d9d0c4a0e6c18685ee81bf01e406f88010399037e03c8d9d0c4a00e40d082790736109c1738a7f039a037c4e48a4881bf01e401c81b315821f144cf81d10c4a007c2468335008215cc67588cb10aa037c10a821703520b440d8829d0cb222840bc817b07b22c3c389888904121bd213ccc471b39068603c81a104f20b9e5328797149909e628b8d9c84131d1473f41f78c4a14342bd83bb1651073658a879714f5068610180791b3a00e431281e701632eb432040798072007c3b787670ed202c40d081cd030a065c0fb81e702fa1ed43db8cc30ac60c9c23786f70f8e23ac620807903ea053c38285d70436074c13788d711b6237c2798bc71242207c44e802505be13dc3b287fb04120a7c06b847908f6135420784b300560dfc13c83c302aa03740af42df94f61e6457c427989ee08ca137c1f5030a03146528799146108ce00f876d11ca247c431876504f20a7c119879912de0f6453c423393160f6457b421b94b61e6452641f7939200e20faca710f322b620e6c80f007106060c08ace83432edc01c419795ce1e645394185951a1e64534414f8ede1d9c0a7879914e224cc518414f94ea28fc06280d91e49031656c8e31151902c60588039018a14ac3da40c5816210f431288b90971030606c8f25194902c601c86250cae2d2c32d871916aa363c0588625026214440cb8cc319a502c629c85c10fb500e61e980391a6a18943c7848d016214343bc83bb018210f443684090fb5030632b8b4b0cb621245aa819b029d02c61e980391a6a18943c780b1018210dc062892281830f4c01c878f1a6a18940c240b19a6a18943c780b1030a10ec21e84370a5214c466984b91d0a0302058c78f1a6a189405880c5030b195c5a5884916aa22e2062c43d0a4a0da2058ca951a6a189453e878f0f1a031405881a103362ee466940c5995e3912058c6250f1a02c40e68539087a21b40e680c50fba21240c28150839b189413740c5894e2b44312876d0ece291c4ea832b01b2201446f889d10c20744669843b0f7e2d543ed4039807203143c48631038b18bc040815a83330664069c08118ce034c17b41999bbe2e520adc2ef180221cc1a880d39bd60732062c03907a603140fa815b01a62b4451681c50939034e01c80c503ea056c15e82ef01a63634013819881a700e406282b903ea14f40ad82e705be24a42e88ba30a3631bc220841301a507d6494878b091a173c21985390a6631742a580c919d1056e0628929007207d434084410826116c23280d387a62b4455f82bb15561e2c1778afb1336007c3b687670ed22bbc253888d1d22150c2dc85c716aa235c46d84f315c2096445a881f11de218c2cd811b162613dc0ad84790c22034c2e4804114c507d601c8c6703ee0be406283d30eda0d4c1a881f483ef032c03680c505c20324494878b00720f4c246876d03ea009c1548d8d046614c42a5804883eb291c15c8a9505762aac531851b145a214c10d8ad1094e355c4f48b1a818b00e43c68575018a319c17b852701f503162ba80c507a61e342868ad10a1e2b8409880390ede1d9c2e781f503a207ac0fb8a63152a147429d80c9148e036419783111136217c6528aee8a3b148c60041f580d61e34098857503ea0314286850f0a220f4c01c82ef15f6069c6698b950e2a147412a852312c914762e7853b01922c4c34084410cfe1ca411a806b15a21db43b387690e2a130c586825509162df41d48047122a3b2c57789d50a39) (q (ReplayFast.packedGroup 6 0x574008801f091a1db43b58a49160e076c05c8bb10ac615ec2c28a2918562b4a05ccb0705f63674313807b175a1bb437980b912b61434078865d0f1a1d5c27f888e82d7057401280030022007c3b7876b0ece06740b58a49160e0cbc0ed8be7121e227418880cf01b22b4c2bd81e7176236745d6888f10d505ae3b7879702d220043f98ec701ae2ba451e8a73065e2ec4095857b077e23a20b4c76f0ed6168c0e681fd16062eb45d88abd0af617d40d5415f95ea1e54583415d80060d84322800282ab055405f8629165d05562c4835b034100966208024825722a46f340dd9566175c55a40258022000c0aa815d0256133405888e9077e1f1c0ce801f0eda1dac3b4846f0eb60f8406583db0dee00ac16f803503ea05f40cb8185092a12442eb826f11ae237c5e388b51226227401288630dfa1b5479a827b047208ec3cc828506fe28c406e817902bd057600181550162004465981e7074a1b1430f855708de0f746de8c450fd23284145840282b7369c3eb41558006035c058846f01960b7c3fd819681971d6c065414f83fa2af42b98d88826b04cc2bd850d014a079c441888f00aa13fa099ccb309fa0c1c0234117822e10dc1a7412b92b223a208bc50d069e14fc32f40b1861211ba001c0030f1e11bc1e980031a6a0c243c7400381620e0c5ca800306a203fe07d84210c41000e0588383000603ec019c2e50261000e1e98a6301622bec1c1803315c20044582899b0ede1d9c3b480030f120ecc7338b13148e03fc5aa8117163611bc420862104ce1254249872b064e0cf46db8a951556076c6f38907121e228c489889d16fa1944188823b07860d9406883ea822f0f4c1f740ff816203ec1c140ef8bee1172001c1e501620e0c2af83d3152a298c058838300662b840088b0501de2c4c07f8907121e244c44e81db07a61dbc3b3876901f611bc086884108421bdc68982bb092a124c3958a471e3e0c9c55582390ca20c4411d815d01a2000a07fc3d300222c140ed801f091a1dac3b380fe81df0f4c0088b0514c62a540ed80ee81ff2f9c5a2872912b903be058838307a603245238aef00662b84008801f0ece03ec620846f0c422d14170890d0a9e217c6528ad081a7143469b40b185de3962051c06b1c7500ce01983d3003a3122048c76d0ed6335a019c3d3115e3a3469a401181220f4c00880331a6a38dc3c7409180660f4c008878f081234d201ccab70f3229b201aca790f322bda019c01100721ac46ce86b90d6e1d6c0488035177e00cc0be850d11c225d2019cd9d032e0b7c0408032806b024401c86b10022065c16f86b90d6e1ecc01a8673063a0f6c16b409180721ac40088d9d188211bc622875b032e1ae435b87890f1602443d980351246372c31085390fb610cc43640919b3a1d6c6208bbf012239143c58bdd188a14dc50080a880673674620819d0f8e086c16f801f0ed214f401984f70e0902466ce82df01030f8416b4035832e3674620819d0eb61f1c10d82df003e1da43d9857b02fa1c1427b8033079a0e8c5bb87d5006a0fe465e40339b3a1f1c3ad826f09e6237c44e85e9030a053c0fa85d718821dbc3b3802b08de1bdc119811b01ba0f0c0aa8834802300e424680110066020435886b70f661ae42bd807901220aec05186970161032e0b280fb04da2d52051c9290f661ac435c82190af6355c42980a30d0a383c3f384631115028e49486750e9e31741ba843307be0ebc68c87ea812315ec03c82190f1a219c12e85210a3e148c07d82f305ea0ebc1ce82070162024438e8745132102460d284cb0256323c5b94081802200e424680810a1a028c048892911ba31741c1852b0866366a048c0810a1a021c3bc878d038a0e0a043c2bd1ce1020604080870022148c3c5856b180102060198011091a020429781150f1a24a42a5858c8103021c177808105721e34318862f033200cc008809100710206019801100720204048c6bb0b1902061e98ad10066291c54a80d9010e0bbc00880391d1a2e5436484810a72043415d8080810f00cc008803907061acc2c640338022162472c80110b12161c01c82ef00661b24041c3b3004e1f72019c2ef0192173c5aa8c670195004601c8bb101060bbc00880c9010e36ac2e78b5518ce024401980cb8d920d5c3d04091810600440438dab16aa03246f5408780722ec404182ef002203243c581310122327c5aa853b06721b22008cbb100720f4c0088ad10a1a028c2ae8087057238643c6408780722ec41e9801115a21434051808305de021c4ba40a38ce22832043c08317620f4c0088ad10c1e241442381711ba213fc0ad4011976214f44ea813301062ec41e9801105760ea404380cb15c21f6c1d482bb0a7a1db43b387690b72173c5aa8aef094e25e446b88b50b36045c1c680a306ed021e041801107520aec29e83d31762291c3b68769152a021c2dc85cf0b8e2d545708aef094e329446b88b50b36045c65f837702622a92043c0831e4200460998bb1091a020c09a801101f602061e98a9515c22aac52380810b92298a040c5b90a7a0f4c253876d0ed22bbc65288d7116a166c08d886311be22745aa825913361dbc3b3832f04fe0f644204011810614f401c82b90ce600442e78b5518ce020407f833d0639020615c833f1c4100460088c4f076205bc04040118106123417781350572) (ReplayFast.packedGroup 6 0x1cd45a3895681170ed4154898102ad019657486150f26261c3cd82af065a1e1441b889d168e31041ff86e7077e1c7c1d64063808a11a404580630401013e57682a900d601143cd86bb017a22ac5f88a2100ca23645738a8b04c606e413881d1084e10bc29882af065a013c088800f019e117c1888489112a13742718bc70de22f8a040c0c70292316201bc7af13aa00dc5904063808a0d2c031806d10ae10bc03281e901c6068a032c22f04d208c2031c43909f2122a016c06515c631040168a5700c62b64097806515c6032c53881b503ea02040158adf011a2b740ce8a1111f2240c5c28b7b167622445be875b14760cd460e839106ca1f643ed862106922a246f3898d15b62b146ab861f0749032e0658b9482d302b44078bb10272161436282dd07be05a4445413986aa09f46cb8139031e02720b5c9bd047e340a04cc349108a0f3c1b98be4803f363c00f8c2e805b2b5c41886b915b600b4559806315b22b7c34f8099147605ac538835f173a2b1422587fb00ca035c5718c4111d20f8456e813b077e30c45448dc31ba905be286857b1b1e27b42e9416b86b216dc3db8adf15ae1fec06b806511262b8a09bcb4b0cae122c09b8b610e4504de32b848b090e1c44696410d81e235341ed813680c7311c0b5812f15ae0434538880f00c612f20b5c6b1101e043453841218d622edc4078bab0c4a311c6ab8120821b13045d68ad7188e1ebc70a810c825f0fc406b410d859a2b8456f87fb01ae04bc086813b87b621d45df87e911d2187c2aa82951e5d043657082cd15be1fec06b812f15b6043401582b115ba295c544832902560efc474836d026904be31286b11756355c5db812182420e6c0fd88530a422dc2090c6250d621904340861f11790436570808195be020456b40ed98ba0b1a013c7d90fb604bc07681211aae05ac6208b0d0fb61f642648b131a4e1c8412c826d19de22c43f483db07aa2aac09d8d5702d6048445887e907b6395c2fe84eb003a2b845688503094e2bbc2dc86f702de009c0198e0b03c61e2408a810c82df2bec3e5899b14fa34d442e883710ca245c2cc886304ea166c36a811b0e620f62090cb73024105ae5e68de502433b8c3f540ed98821f6c3ec812107ba03b40b58de5117a0bf20b5c0b113361f6c3ec86f7188204842538b0d160a18642dc83d515562c4c395801d15c22b44281834d11f203b411584cd07b604ec3fb8a95077e1f2c57d8b1f084229f469a8bd3005e20f45c1844d112a0b2416783ac81db1f6c3ec8c4102420f541ed813b152a2aac1df8b0d160a186400e8ae10f962c4c523812f0c420c9c0958a6306a234d407684a715a2275414940ed8fb21f6c620812f02420f7c1ed83dd1bca22f4286856109fe03b477585a882430a245868b13160a1cac30c801d15c22bbc0908a7d06a60cf41a88a47152a298c34a8be7121a217c6528ad10fd21fac76d861f05163472090c289099204840978afa82432c345898b050e56186437b86390d123114390826d136226d454a816b030e0d745318121171105ae76d8cef0fd9005e00e8475070e1d3400b416989ce13ac0724165852e082c0f0415f9d0616cc566415d8c4a112432c411797c21182075c44b093501f651d85d71479014e40081fc8093200455e401b868601f40b28227003500961e2812a803f34a4447401195e21e545734003804a057c0b48ac102ba292457885730092367402980eb0022007c73f801d0006045c0e880208007009400180491b3a014c1b380ea82d30094024879515ce20042d140eb951a1e5454b404980a603ac008815d02be01240018025152e1e5c5348869149e2a145478a3315260dbc00e8a89151632045cf8a8681d705740018011091a03ac315853f0a1a05a403d86f3033e0d2416181ac82d3000c075853f0a1a143c0af815d004a004400f8169048e0d0c64885230f7105a60ce816881d7000c1a480ea82d31db43b58a49160e2b0456983e31b2103ae0018c1701d5045e3b6876b160e2b0456983e30ef903ae008800302ba057c0758131004a123408b862911ba079423584ed09d61f9c2f3411782ba0044001815f01d604c42c58627022e191c4a04117804a004447685e681d704c42bd81171d4e03ac314843703ca0292075c0c301d625b20afc003175a000c029802502be2a5c2c283051b39057e001858500a600943ca8bad1b3a0c1454640b98876121c24584df083e33046d14053804a000c0298d9d175a009402981cd1b3a05740018011003e12343b6876b02d21e5c53b8a3114da02e4537844b187a236c5a3815f1d1102e602980b9000505a6001816900a602e60128d9d01720b9c35f81e680ab01544474169804a2b040088b0702ba29240298d9d0006007c246876d0ed62b4c5148c3d11b62d1c121815f850e189c03d8c0e81f313146a8842280a702e4012800306aa05ac0b480f909ae39fc0128af102ba292456085730b4613dc008815f0006007c3b6876b0ece00745718b9d054a28a41f180d9194a35e469d89fd07da302c27981df081a12cc24b8729119e02743f4805300560efc0bc811b106905ae001835501720bec0ae8025002226140248869073229920b4ca650f2a296a05cc16b02ba009400180110eda1d9c05c879502d220043f980d701e22ba451e8ae7158e2eb40148ab48173000c012816b0406))))) (q (q (q (ReplayFast.packedGroup 6 0x48a06ecb9110e9018e42480c7038100ee21e84370876143400e807b0c4e1e34031803a818b2c9407e40c183220e3204cc0c51591023e04e8349125e023c42284ef1791002600483a3013102fe5488a33150a27f4547402594de2b345678a8714aa2b2c3978024817b1e645668acf14aa06d436d8a1080df1be45088c3311f2140c284850b170a2dec4ab81d50d5e01ba04ac61503e62f9a011c0231cfd01be185845080c30a344ce402380c20dac011406180462bc400e802d0d6e1af43618b0715fa299458a8061152e01bc5878de7120e24345e3885f142229fc23b83551492041c05f406f80461b0c53286b7160e018454b81db0f562bc400e802d01e22b4c03787b91762083c1b08a7f01822922037c5850045018601186b70d861af41a4810711da00c608680ac80471d6c04a80230cc200c4026cb9d03ce01061af86c4806300c43ad809515fa008c30a8b1515821a7c5788a490ae60074016899f07c62b4c51485031b22361c40c87290e6a302446b88db013a0f6c45a881f00562a5c60688e30852000c2d0811b023a08b2018c75b012a2bf40118615162a2b0434f8a49003a01bc644877b01e20f541f18ad318123642011c01d160e008c644806f0e8a0272011c0bd160e2b043ad809514922bc400e802d004601345874023949223ac532804115e2007401685bb0b7e2c5457e869f0f8a267c36586f9033a008c5be891512262314325891d0e9e1d440718765001e2b4c14f829d0061008e57e86f9149223ac532804115e2007401685bb0b7e1a7c4cf8023139a245448988c50c9624743a7875101c61d940078ad3053e09dc018c15312fa101a011c0dd11b61be4578801d005a16ec2df85b90d3e29242b9899f0006125424985910b2a164c0118901178e114c48e8ceb0eca109c14d829f04ee363c1ec8ad302a6018454b83db06923c4c46640238df2185c4cf8a11190618fc53f842703520634011813906aa363c0158ad30f7a08e415b8031152e3bc441540dd8df2185c578801d005a16fc2dc869f149215cc4cf8b631242207c48b8a110eca33ac5be89cd14fe181414d829f04ee109c001859302720d541ec8d8f0056054c56987bd152e0f6c46682b9047902f65838b1515821d6c04a8afd149202f40468b0f033a39dc39e80e116c6245c5be89cd000623ac57e869f15e215cc00e802d133e320c31f842b0852096c0c68b5f101e04e41aa802b173a0dfc1f18ad301ba140c47287bd0c962a5c33b802081c32c1c05e819d161e02345788ac10eb629242b980950f8a2c5400e802d11b6239c47888eb01c21d3c3a88e7d01c60f8c5698611194a05dc54b8349119a0446135840081c71d440f3861f0cea3812070cb0711d6299457e869f15e20074016899f013a192c015891516fa273411d823709221254249837f01ba14f42bd8b9d17620c9c1fa8a7e81bb0f8c12f8ad2817f329456940bd8eb602545248ac115e20074016804d809a236c0788ad30b5613c2026c04d14ca010458a8afd0d3e2bc42b987c505b6207c23c844111fe07440b48a6514fe2d7c19a821480ab01540f786330c6a02fa02ac0bd0cf201543cf40bd803a05bc6c7806b097630dc3768e790e96187c00780e7170102565248b15188e29945608af1003a00b404a8a7f11ea0d545838c81173a2b4a04acaf1158229242b98c4714ca2c5435687c5003a00b41668095160e320456980f1161e079c5ce886b0692109c54b8ceb02b2379a04acc4714ca2b0458a86ad0f8a23d4358862515e200740168bb515a619042b2839b084e1d6c5248ceb1182133c6528bb7152d022e5228aed159e2a4c53d8ca5000e235a044c5cb0c4a1ac4333408183022bb203ecae9159601de2f085d701ae007401640658fa239fc0d585d50fd6374c00e802d0bae17546cb802b0fa20f6c4fa82b500ca1dac00880df0eb6311c5d6880f00fa296455a86b10bea2852032cdd30baa365c01583db13ea0ad43d683bf015a007401685d715d6140c3e8806f00ca2ba448c88d7120e01dc06e8619003a2bb46f38a590b9a145c361880f027901de0568aeb003a00b4281844b128e30f40fe40658baa0f741ef8b73001d018e6a7804b09da1bb2027ce9f1a6900de2b187af164227546fd8567006e2b9c21d80770382031c424804f1a1a03842e7865d0b821f62027c1c10a4e1f5a01bc7af1cb237ec2b38aed009e080c01b86390f5e27544e8879300c6310440e40638c722bb410186ab0f361ebc47c8e591d5e310400e8aeb15ae185c281837d10761c341568e07079e2faa027c7af1bf6159c4ea8b210ac62964031808b0f5e396403187af13aa37ec2b38a59009e158c29d80c700da01945758b21012a2b9c022803713a21e4c3cd8d5f0a662b5c28081310a222bb434e80810986120c24584410d762ba42368bd301120abc703801512922a2a040cdfb0ace296402787d680cb37ec2b385630f5e296402789d501020e9c0328dfb0ace158c59087af14b2018c4ea808b887201b4063835d1809019629d80c700c902066fd85670ffa2bb2031cdfb0ace29643d780631cb1019638b87d680c7013c1da87da809f1ebc4ea835d0f5e013c5aa8e58809f158c59087af13aa020401b89d10f2637ec2b3879b05522bb40278ae90bc6018c360841915ce2b5c05186150a060df41da808b15160abc0328837089e) (ReplayFast.packedGroup 6 0x29e2818617062d023e0a18023027239a2036ca2f194a2952033c0650c922b1a02dc57b0a1a054c29b843f0826108a00ac70d158d003618d8157001a04c42878015004602b4734400d9a46016c00680b502521e7c18d8e7e80b700340ab8c770c660e1403386f3082a016c1808d1e80b7003463b83850c66019c3798415093e348c02d82bb027a0c6c2e94067801a31dc1c2815700ce0c04264871700d3008c08c85d280cf31dc15d800d00ce14e4299813f12e1019e219843700ce01b41368069014e14d2034cc77001a0dec0ab858902c2100a033c06706361c9a006c0b502ae05dc63b82bb001a1b8c1c5827318f626240348433086e1c9a034c5390a66052c4b8400d82ae02d40bb8c771a460034055808f0a6e14e418d8068811f10cc096806c80d3161402d806918ee02d429585d3093e03b4276846b0e8a023a055c157016a05dc00680a798ee0aec3ad8dca80b7016c5a040418fea008a006c157016a05dc3198d2300d20024006814b029a031c0a2838b01c61f74057824d0dd6029c21784370a5e0102053c157016a05dc63b806901da27b4276858508d6003c3a2816e801b055c05a8177001a105437583010a7100360ab80b502ee31dc31980690de60de40538585001a12b43cf874b08d631742958c5b02a10036034800902ae02d40bb8633014e16240578d230de6016c63b83791cf217ec00687dd011d0036295814901da05d4276800c814f055c05a817700ce27b429a80c5085e2d54020c0231cd212b43dc80410f6901a605a8157001214346918105014e01a4092817680d314342bd89ed00d218cc2178437082a104c2118e790aba156415f810f01ce13bc30040a7820a143469180b502ae02ac0368153014e05640bbc2c70dd2154a0acc50d015601b40a98c7705760db46e540a7814e31dc319849f122102ae082850d1a4615ec0ab8249015614cc6178159025b1e241638415166d02ae0ab850d0af6041405583ab049201ac0968d67058e2d042e9412d82ae14342bd810501560eac124806b1a460dec09685d2815709241c3838b0f120b1c59b8b41083602aa082c50d0af602d40ab86df02e21b8c6de84350aa60e2c0bb806d0e2e04140bc853706da34820bcc57b0a1a104c2ac85a7014504162bd850d0a6630bc2098d210aba04143dc417780ce0c04108417189920a3a0b7c5fb02e902d618d80b482c7140c7768546816b008c04e8e6880b7093412480b51b3237cc00784e71a56016c1c28d06825b31dc096838e82b331dc053838e82af0f54620808e82a715ec783408f9cd2008a004c08f1cd200220a3c54d15f22bd434a8a5a8283058c0c340098012008a060c0c1070d04f629989710a7104de31b8866826b00ac555412f81ae2c6a08ec49509220aaa084c3410572319c282875481fb355c5b98bfc81670e8c1ea8d970fd210944584017874631041ea8b770fb22d542e785d104ce005a042cbbd1a9a02ca00acc51049e05b40a0801480ff0f6c191817101b900b656f8ad7005a200c570406387a20212009c6b30c4a351421d88bf00c6368c2c2811d01fa01fc387801302121fc43a286550c86051a084c6b30c4a351403f870f00c6368c2c287f10d6618946a2807f00c6368c2c28419023a03f45ae874502fe177c20b81090a0e326203fc06300fe1954009c6b30876047445f845b025e087c0094109823a1acc21d88bf08b604bc10f868280ff047421d8bcf01fa1acc3128d450f7e36c403f8109058a0b2a08ec6b30c4a018c08e851b0f1904be031843b0d6618946a284310a961374717411d8d66189421d88bf19be066c084c6250f1a018e21d87bf0d6622fc3128d45045204740e584f500c604240e0853b175a36c43a287f082131acc3128d450a3e38d42c28e5880c7148c114843b0d6618946a2810900c61c6402388d88213148c11486b30876189409b80470212258c72c411d887604c40e188be81fb18ac0de40e3816a092c163812d071e34ac126800e817f2a4c0218e411529010e07e81f91532010c547812f074a187c2fc811d01de16143dc832701c62a3405f8a4f0eb631045d883e104563c545348c1f0fd225441458391080626543ed412f83f22a6408e8585152600740718a8d008602fc5278e5b187631045d883e115220234110411d952607e454c8a8b003a2a240718043151e02fc527875b14662a143628c8103ce2a1a049c5190a1a15ec052853705da024a071c0e301fb35b454b40e380862a3c3ad80bf008e293c5198a931516039454280e3003a2a246408a87003e0ee409a40e589fa161421d83b9074214ca021c0fd15262a2c07280bf0aa21fec54b8a9907be1fac0b3811d06aa010a08eca8b0ff62a640728551152e383c3a28a910e520f8454187c718762a244fa8153017e293c3ad897314d217a40868a8d19860482086c7cf0d42185c37c8799142223e44818bc716f622cc1a68891123a2df44e688630c1633cc3b2827707b1039605f8a4f0eb625cc5498551152e03f43e38a8b13ea30ec54487fb15320dd41f0874f16e6139c54184eb01ca260c548819d1e2a2a34065861714d217a40c281b51422041e47c8903069a22442dc8d01183903f65498d5b1c922a2a05fc8eb151602fc6b58a96817f32cc05f87c7187502fe65989f519662a1c549875b06be310477f80be81c707e454c40e1887a)) (q (ReplayFast.packedGroup 6 0x29ea026c585177e010c00e802d0eb62ec40048c1f1b262eb466187b9064e03c402487ab184e067428687b50d0e0224015805512d6086c52d8a5f0df20134213847d17d235842ae88f90a1614240678b8516f62cec1878e830d5e0f0c116404d8b0a2ec45d6875b198603c428689ed0a6e1b3402640558b0a2efc021801d005a1d6c5d88009183e364c5d68cc30f720c9c07880490f56309c0ce850d0f6a1a1c5f381db121e227418880cf172e116423e89ed0a6e013650080a9026d01260ce8089001200ac4c78b0315ea290453b8a5d160206d43cc8a1111f2240c5bd8891139a2df467982d917b61254248823b0141011e01c8ab1008e2ad455e805701620e94141804c808f3ca406b403980722ad466185850a7a02243dc834906be0d541b080431cb6011c02e87b50d0e00fc00e802d0a062bb45748a5915ce065c6ec8a73147a01c40da80f71882242c011403f8b0a1ee41a4800906aa307c021835f064e002401580d7078a2bb45748a590fca04ac6208aea8073015401c8585177d00e602a834900ee0124620875b19a22edc0ce8abd146e006c01c813b05ad00e6004802b14da1f1c0168503157a25ec4758dc514a62adc01f8039066a284430b81b5020d01563ad80430a7a002401587af0126011c02a8585013a1f1c62080e517621ee40ce8cc3064e051c03783bf078a023a037c02d00861eb4004802b056a14f404487430db232743378a2f12ce28fc0378a40813b1614004802b0a7a008c73f801d005a2ec404dc8010115015602180930f5a002401582b500ee14f43d78a5300aa28dc06c832f013600b4281897913d2237c097889d17be0c441df81db15720b7404e80498092008a04ec089016221e40658704813700743e3804101ad024e1af8eff146e024c536835f1dfe2af416b835f1dfe2af447587b71002224c01140938126329468a802c81270cac29e800900561ebc46b88df000e2274011898d0dc2310447583bf011f23a40974089801200ac3d787cf0f920222046c7e707d2187a044c02d003a04ba03dc05500f628e202ac56500a900fe01f8abc80f715cc5584063803a00b202ac569146d014e27285bb0b3900ee6658362805f140c3e78617139a000c3de400d85f600340178ac7188239aa017c01d001214342bd8053196600bc00f80a30076016c61b814d0a62174c05284bb18fa28143198250807715ec35f803b012500be65984e900a90036006802f0af61ee4026835f0162296402b8a60805f00345588acf14aa2b1c1af875b0f6e28e402b88e911260efc537832b005d015e4008022805f2954623802f159a2b3c56486f9158e13dc349819d12fe0024015801d005a1f3c3d582b500ae077c0ee807b061e034406a806307961abc249891309b501ee5668acf14aa311c56486f9033a2b1c4bf80090056007401687cf112a226424c8913124239ac76f8b7d0eca224c0018491046e29bc5ed839680c707740ef86930c321eac06880d5079608b44108509092a10a4208890c805f2b3c349819d158e25fc56680090056007401687cf0f560ad403285d90bba008c4748893077e29bc0be832b00ae077c0ee8297066200bc5e888950796034418740578f5630d2029c0090a1a15ec029862700f600ec2a789ed0a6e19740cd85ff094602a2029c57b1e3100360068c4101e2012e0d58022801b080c17d8009001a008c0ce804b11d20efc28a875b097e17a2025c20303ce02c4362400d80962b1c109832f01ea15140068aea8097076c3d58e5500a603d419780570d36012a02bc57b03b61eac004802b01ea0cbc0068bb114f20294003888f112a11fa025c57b001200ac15a8bb1014a29b444780070d3100360ce857b03b61eac004802b056a3a0c487889d0622033c4478bb101490026047809d00120224031804b1cb6003404687c716ee0f843ea819d005a16e406b8ca9077e1cec3f1895512a6242445a809b0a06166400187fb00ad027604e808f811e39fa04ec1270b120d7c5bb86210799023e0258063001a023a044c04b00c600340448e7f011f0f54474408982860f8453982d714f501a646b8d8680bb161435e80b8809715ec59c804b00c6003402e87c702860db41d18b770faa0f345aa8c3f188a1434026826700d21b34060813680bb017473f40698a1a018c00482bb058e13fc2ae84590826029202ec50d0096018c0048d970eb601342fc805d058e13fc22b855c80bb02746cb861f05221d6c1ea81390a1a0e3c1c38d2102a60e7a025c50d0af6012c00c8437094a27b402e8089195e01a2044c53700d605c40aa405d8af6012c28684370a6e27b431484351b95012e286805d0a1a012c75b857b0a6e0b1c44181e6809715ec2868063170215742758bad0095018e475808f00c61bdc04486b10012004c463843703ce18940ae8641015b05ec0fd40898112018c37b800d18d21f64011408980c61bdc006808918d2056c011408980c61bdc463843d073d018e03186b10026189404788eb01121434081830d0735019e51e8ab5158e0364792806680c723ac0048cc31a2a02b4286857b07ca0db473f87d512ea119c03140ad91d6330c43c800d011e023400480430f5e00b4056812f09aa008c05388010029029e53d8b0b159e1cdc57c80a714c102b64758cc310f2023c006808d00121f8473f8f2b077e02ae3a187fb0029) (ReplayFast.packedGroup 6 0x2e740d54007804a11c400182030cc2003436280110046001c34d80010f5e14f42b687a900ca006c0978665005a140c0148ba90086236c01083db00622d1c0e88c0902bd006e01284710006080c330800d0d8a3bbc008c2ef0001003640780008007000c003c00701ae07f43ad87fb1479001e0fe86610eb6005402b8a3c8007000c330800d000e198400685031a0a00b2006c00106aa007401680150a062e74743400381ea19840008355004a11c40018011101e00345ce804314aa008415c83db0446097401c40118006001e06b800106aa2e7475a400381ea0024015800301ae001c1e280431cfe000400d880e8007198400080150046004400186150cc620e43a34003804a112c2b680010a7a198400a802300ca2ea446d8b4701121ea446b880f0d0e007401688b5002216f42cc800303260024015859b02363644471877d0502134c0b24011800214f43308015004601944078687004a112c2b68089001200ac52c8c4715ce18540088d9111c630241ed8042802b0004449880e800f00942b68661000e011c00a401f8f8e008a00ac7e1004a39fc64287c701d600b2003c7e10f52009404480771b8213cc73f8c8512aa3b02000cd150eb6010401f8089005a00043b5800302fa367462082df033a00d40cb800704de235c611846e800300fc00f88eb004a00b40208089001200ac0008349177e158c026819d000e2b3c0fe899714f6298457c80811616140c15886170092035c01e87cd18fe24ac6e6883d02c6110c22383c712a6221c48a826107921b7419040078082007c0038014809b31042d58e7e800f0d243d787fb000d00561a4801f11d6010401f808900121ebc5398e07158e2b9c52c8aeb0a0630cc3d28007809204ba000c03f003e23ac012847110f200b40208089001200ac02180071882000406b83c50155000601680071882002460f8043007e007c475802508e221e43ad80410cc2022401580fd08de175437b8c45009a328400a807b00a20094238807b033a010c43c802d0112002401587af0e5e000402a877f0eea140c2858a391592295456680bd00b606d405d88f9120603dc5bd889103a61b4c679811c80ab1cbc01284f7008600b40448055178e126402d87ad00ba28bc51f8c33148501763d68ca501b2236c46f8921113a1d945ef886105360efc201839105aa08140c5405b9e622b2202ac02508e201ec3d7872f000213dc021802d0112002401588c311ae01b476280991866284408687ad11f2240c03a811b1472102c4598891096a0c8445d400780861d6c0208025001200ac01181ab00ca022c281880114e628f4003856d1b590146537844514622cc43de404d807e00942388879008202240538042809704442024049976e0f6c07e87e90cee01fa020c57b0082008c5df8043003e2fec06b87a7001200ac1e2802508e200fc3ad805b016e1ee41938c1f196621e4620819d0f8e00b428680891806012464287fb0bb61f8c57c89530c2e0ef453d404994e62bb45738197036a1b6c40e4041807e0094238801f0af600240158e6901e223ac3dc8879064e300c331804110023b1c7018a72808329ec0b58b0a807f007c35881e7176e010c01f87ad0162012a01fc02508e2007c35889c903ce2eac2b18dc5064e2edc0218009183e311c312864103a200fc020802d005602c4011809b00cd01065378051088a28c43d68f03100900fe00f86b1176e311c012847103ce189432081d1008637141938009005600743e380d7189a008c02f8895000e333a00fcd15007e00b40128471011200243d7801f008204bc3ad807b0092310405888e90276067461383bf0086307c3a1804d001a1a4c03b809109c101363d78041025e0124620813b008602c4613803f003e0094238875b00f600b40448009005601f453b8acb14822bd428187990f79012600f8023007e2004016804914290106004802b0082010c1e2801f007e1fec3a14041805a00fc2ed87e1003e0094238804118822edc34387fb159e140c0a74041808200fa024c025001200ac53d8acf000e01a200fc57b177e1d6c01f801f01ae3a4c021802d0bb615ec0128471014a223c0678041001200ac1e2808918821ee40ce83271bd21f8a00fc57b0a7a0094238875b177e079c0528043003e03e400680b1142a008a01fc02508e21ebc01f853d15d215ec024812f001a2efc02140498af61d6c5df80090056010c1e28ae90f4615ec7038a73004a11c451e80a5003e0cac4478531019e016c187873f112a22640038b4700463104175403f805a00fc012800915d2381c5638aeb0a061ea4225804715da2f4c06f80b1032d011e57480250d262bb201fc02d004a00240158a7315d22b1c620875b0a06008c51e8065000e15b446b8ba880730d2418f81411199009601c80470b0a01340128bb119ee035c02480230fea00fa024ccf701ae1614004802b0f8e310465981330eb61ee45df8147005a00fc1938043183e3a4c2ed8049190a1fec08b8a60804b330c02680d70b0a2e645d880091c1a00ac620875b177e049c012404d8b0a2efc3ad8bb10086364c5d68cc30f6a1a1c0268ac714de2b3c51c8a55159205f45658e5b03b606d440080f7004628446208acc809b16143da86870f720c9c6618bad1b262ec40048bbf183e010c3ad801d005a1434078819d009201345308af9012a))) (q (q (ReplayFast.packedGroup 6 0x11662080470132002c036804300c601c4023801908de310404c800b0a1a07fc022856302e20144390861f04da099c1ee82990e52200c05f8ae714b2022c57440458016310404c806d008601cc49b8bc7007b200c40e4019808e0264005804300c62fec00c803d0dee11ba01ec065007a2a4c58587cb014d00f60368070803303f46ab80630e8a18b470780191da6003a005c047001600ee43a83db0fd213bc006803b1db61d4c4588069054e2f64788898080770d141ed88750fd213bc5048bc30f3e2de4242816702e60c7c6df84010c461bcc25d886c801b0d1443a8bfb03e201fa005c03b15da000402380991526002c0048af91606310458589970086018c23780170dee2aa40068b8d006e15c4286806b157900363e58615055e1e6c49b893b127e2f1c24c88a3116a244c4698961168e028c0db80770a16136418582c1070200f40298371072a0472005c047013200ec54982af15f2000402180630f362fec07e800515da00dc0c08acf1616140c3e5861711a630840b18937088203645c68a450d0e015c022800b03b1001607e8bfb1aae1d14002862d0166383c35d800f09d600344a7403b900600ea035cc4108de311403e403b808e310404080171016307c613800908de311400080430132018c5738a8b15d62ba40358aa10dce143401d807d81de15e403a822b00a216b4390403b8a1a261c37b820300860264031879b156a020c3458563007605c4028835d00fa187c1ee8172810724dc49d893f178e234c4908b47014618f43808331095e2084442847305421d92040c001008e02645fd806300863104038c80300d700dc3cd8ae715162bac563837d0d3a0abc30b806a807b176401e406b8a0635fa02ccaa910b22c2a006c8ff0e8a07ac006867c80a33be42ad403d8bba0a8a010c0a90b51004e012801300c601c2009c021002600d2010c5cf00d6024c1d983530192020c63540138d96173c00e803d0042027421c80750b0e004c04d85010f16014429d805b016e011c013808107220e8c0008095026900f601e8bfb008d00f623880f5007a007c02f8051012e0162038c7fb025d016600e86cb096202c4008805b004a1a7c02c4051808201441a3808107b621d403f87890f16030c3f4867b1961016628186cb00c21f2c012802d0ff604bc0138391074604d41588dcd10ba1f34619816311f2221c43284430e0218fc4318059035e227c159809f01b60cea011c7fb00490006011800108dd008e0568022800300040488333011a0072000c0470006018c05680af003e140c02080ab0002015c0108091003a0abc012802d00e2013c37b8c41006a016c3e58027107a20ec41b8d6111a60e441d188a511f22d1c215842911ae04d4380863f128e06bc00a837f01fa0dc42ea803d05fe32b2057c0ad015d008e0128023100200ba057c50d0afa000c033c02702e221b2000c0ad0156011c057871d000201d443680268003011c03180af00021f2c05680ab00b61c74193806701220074157804f003e010402f850311a6235c05a80450b0e009c43683b518f60fcc1fd84c3090602740e7841d0d76322c3f540b580c6140c0228587004e044c43680cf09860c0c24140af9882000a056c091065a0262055c091008e0264196800310920edc013409180522a2c04c8803197501b619b806c811b0cac00d40618122004403080b1004501e643a83db011a01e4719405180a201241a3885119c6387406640a58fc2011a049c0130c4a071c06480e10202048c1dc809301a604240e18653015a334a048c6390121028e30b823b035e07740ca40a1823e392a04ec5871765024601580250df20042030c02b0df6009200cc06103f61bbc37a80190e2a139c048409b8026013a04cca7b19c20072021c043012f02c4027409585620b4a037c05500dd024e1d080f28123163c255408f9292000a045c68f012901be0378e9881130f6c06e408187b62faa03ec369000501ee1d9809680f30a5412040778f961aba03ac5cf04a501c659e801080df1aac017406d96ca00c2034c0e903d90006000810a80cf000422a404f8002013a032c0010d45017e00084a6804f0004013405d800220fa02dc0011a4d015e000864c80ab00043fb405180020c52026c0011d2d01260008e5c808f0004757404380021e3a020c0011cad00fe0008e1e807b0004748403b8002277201cc00113a900d6000884080630004531402f80022bba016c001133500ae0008b0c8053000454a402580022c4a011c001163100860008abe803f0004568401d800229f200dc001148d00560008b048023000457d400d80021b22004c001163d001e0008a9515a22aac3de8a4680073964000c7af004a11c40008003000e002409788eb024205a2004c00718823bba003c00300360044021801b00020024001803b001a0094238801500f63454016800700560074011880103fa2b3c5858af90b4624b200ec0cb0001006e00088f500050056000800306aa37140008aeb001a2b1c001803b147a2bb40ce8ae7002a010c008c8eb0021005668a802d0a0600942b68007001200ac0178f1b1009004600080030076003403c400380062ba458180110046005416b401180062852006cb9f0001001e0008355173a1754001807d01fa019400f8ca88007001c01284710006080c330800d0d8a0044011800106aa) (ReplayFast.packedGroup 4 0x22dc216400780320ecc0134005800a00ec0234005801e006402f802f003e0014015805b004604bc03185c9004e140c3e5804f10da0e8c0098039000d008e00c8023005d00160028046801f003c019c0190766009c023400f8162011c0428bfb003211bc286802700ce3114035886d18f615f40074019807a011c00582ef18820064193833d008a00dc0198017184e202c0288af914c22c0c5678a9315521e444e284b680a30e2401b80650f6224ec5a3880300dd00ce00c833d172a03ec5aa827104da00cc1d98d5701fa021c67781e30f12045417b40458016011c00c833d172a03ec5aa827104da00cc2108c4100f60ecc5fd80450fce22f402885611db614b427f8e52808b187c2fc83dd1a3900f60058351003303fc5ca400b81623104023800b003200861ed87e91db621d4458807909de1d4c145846f0a1a3114050886d18f601d4007c4c700ba28046e580208017011c00c887507b61fa42778099001601b402180630f36355c5fd82dd001e00dc0b68073011e24d401e8af9159e140c02c403d808e0264005806d00862fec01b8073126e2f1c00c83db05ba00f200cc0470132002c03680191882011457c8a9314c22c2c1578b03132e018c23780170dee2aa44a8856f17120e541c983bf07820f0c1b288f90fd20f645bd87290dad)) (q (ReplayFast.packedGroup 3 0x440028031066a011c00280010f3600c40da80250eee1d9c01380350722309450840018066001c0028001001600c400e80470162010c0048035002200940138135036a28441c8822480130e8c013400781620064002803100ca00440238875000e013c00e81b518820184015805b0c7e23e4004801f17f60082004c0630a7a140c0448dcd02da023c09a4005801e00140208049001a00fa002c0b100320014052803b025d001600c8011000a005430a8009001e007c016802500523104030802b0e56029409780630a061f2c003801d00020abc0278bd10a82234c41b8d61002e113c2268895122e04d41d689cd0702) (q (ReplayFast.packedGroup 1 0xcc05880010f36001c00d80050002013402a803f188201e2002c0010f36001c00d8005008e2fec6ab8041068e0f6c04481830095001e000879b003a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223141 : (runProg 6 (evenMask 217) (s2223141,get4 s2223141 0) p2223141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  intro h64 h96 h106 h112 h120 h122 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223141 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3278 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,Z3988,Z950,Z950⟩,(R (R u96 Z1636 96) u128 128),(R Z2432 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1129 7),Z4062,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R Z2644 u123 123)⟩,⟨⟨Z552,Z3782,Z552,Z552⟩,⟨Z1330,Z4153,Z1330,Z1330⟩,Z2064,Z2760⟩,⟨⟨(R u96 Z768 96),Z3920,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1466,Z2258,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z981,(R Z4008 u120 120),Z981,Z981⟩,(R u65 Z1684 65),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1184 u32 32),(R Z4082 u112 112),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1886,Z2660⟩,⟨⟨(R Z602 u5 5),Z3829,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1372 u123 123),(R u106 Z2145 106),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z832 65),Z3936,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1510 96),Z2302,(R u57 Z3003 57)⟩⟩,⟨⟨⟨Z161,Z3417,Z161,Z161⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,Z1746,Z2564⟩,⟨⟨(R u106 Z454 106),Z3652,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u121 Z1255 121),Z4111,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1946 70),Z2689⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,Z2185,Z2821⟩,⟨⟨Z878,Z3952,Z878,Z878⟩,Z1545,Z2337,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3469,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1086 70),(R Z4044 u120 120),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1780,Z2594⟩,⟨⟨Z501,Z3733,Z501,Z501⟩,⟨Z1298,Z4137,Z1298,Z1298⟩,(R u71 Z1993 71),Z2729⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1420 96),(R Z2222 u123 123),(R u64 Z2873 64)⟩,⟨⟨Z919,(R Z3972 u120 120),Z919,Z919⟩,Z1571,Z2388,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z957,Z3996,Z957,Z957⟩,Z1640,(R u64 Z2445 64)⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1144 71),Z4068,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,Z2648⟩,⟨⟨Z567,Z3787,Z567,Z567⟩,⟨Z1339,Z4157,Z1339,Z1339⟩,(R u57 Z2081 57),Z2767⟩,⟨⟨Z792,(R Z3924 u112 112),Z792,Z792⟩,(R Z1477 u125 125),(R u106 Z2265 106),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3375,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z4012,Z998,Z998⟩,Z1696,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z402 65),Z3598,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u96 Z1200 96),(R Z4086 u120 120),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1895,Z2664⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,Z1377,(R u106 Z2152 106),Z2806⟩,⟨⟨Z845,Z3940,Z845,Z845⟩,Z1514,Z2307,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z189,Z3427,Z189,Z189⟩,⟨Z1039,Z4030,Z1039,Z1039⟩,Z1752,Z2570⟩,⟨⟨(R u106 Z463 106),Z3658,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u121 Z1261 121),Z4125,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),(R Z2699 u120 120)⟩,⟨⟨(R u70 Z674 70),Z3875,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1408 96),Z2194,Z2845⟩,⟨⟨Z889,Z3960,Z889,Z889⟩,Z1550,(R u106 Z2362 106),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4048,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1794,Z2617⟩,⟨⟨Z510,Z3739,Z510,Z510⟩,⟨Z1306,(R Z4141 u112 112),Z1306,Z1306⟩,(R u71 Z2000 71),Z2739⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1436,Z2230,(R u57 Z2915 57)⟩,⟨⟨Z926,Z3976,Z926,Z926⟩,Z1578,Z2395,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z4000 u112 112),Z973,Z973⟩,Z1661,Z2457⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3570,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1152 71),Z4072,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,Z2652⟩,⟨⟨Z577,Z3801,Z577,Z577⟩,⟨Z1346,Z4161,Z1346,Z1346⟩,(R u121 (R u106 Z2098 106) 121),Z2785⟩,⟨⟨(R u1 Z804 1),Z3928,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2278,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,Z1722,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1223 57),Z4103,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1905,Z2675⟩,⟨⟨(R Z628 u69 69),Z3841,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,(R u106 Z2161 106),Z2810⟩,⟨⟨Z856,Z3944,Z856,Z856⟩,(R u96 Z1519 96),(R Z2325 u125 125),Z3076⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3436,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z4034,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,Z2580⟩,⟨⟨Z477,Z3680,Z477,Z477⟩,⟨Z1289,Z4129,Z1289,Z1289⟩,(R u7 Z1971 7),Z2716⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,(R u96 Z1412 96),Z2198,Z2850⟩,⟨⟨Z898,(R Z3964 u112 112),Z898,Z898⟩,(R u96 Z1562 96),(R u106 Z2374 106),Z3158⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3509,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),Z4054,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1799,Z2623⟩,⟨⟨Z524,Z3761,Z524,Z524⟩,⟨(R Z1317 u122 122),(R Z4145 u112 112),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2016,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1451,Z2240,(R u57 Z2919 57)⟩,⟨⟨Z933,Z3980,Z933,Z933⟩,(R u96 Z1615 96),Z2421,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3331,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z4004,Z977,Z977⟩,(R u65 Z1676 65),(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3577,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1158,Z4076,Z1158,Z1158⟩,(R Z1877 u5 5),Z2656⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,⟨Z1354,Z4165,Z1354,Z1354⟩,(R u121 Z2106 121),Z2796⟩,⟨⟨(R u65 Z824 65),(R Z3932 u120 120),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,Z2297,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,Z4022,Z1019,Z1019⟩,(R u106 Z1730 106),Z2541⟩,⟨⟨Z424,Z3642,Z424,Z424⟩,⟨(R u121 Z1246 121),Z4107,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1938 70),Z2682⟩,⟨⟨(R u6 Z644 6),Z3861,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R (R u106 Z2168 106) u122 122),Z2817⟩,⟨⟨Z872,Z3948,Z872,Z872⟩,Z1525,Z2329,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,(R Z4040 u112 112),Z1057,Z1057⟩,Z1774,(R Z2589 u122 122)⟩,⟨⟨Z484,Z3719,Z484,Z484⟩,⟨Z1293,Z4133,Z1293,Z1293⟩,(R u7 Z1978 7),Z2724⟩,⟨⟨(R u7 Z697 7),Z3896,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R Z2217 u123 123),(R u64 Z2861 64)⟩,⟨⟨Z905,Z3968,Z905,Z905⟩,(R u96 Z1566 96),Z2384,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3515,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),Z4058,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1824,Z2630⟩,⟨⟨Z533,Z3775,Z533,Z533⟩,⟨(R Z1321 u122 122),(R Z4149 u120 120),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2038,Z2754⟩,⟨⟨Z746,Z3912,Z746,Z746⟩,Z1459,(R u106 Z2251 106),(R u57 Z2923 57)⟩,⟨⟨Z942,Z3984,Z942,Z942⟩,(R u96 Z1621 96),Z2427,(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3281 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z951,Z3991,Z951,Z951⟩,(R (R u96 Z1637 96) u128 128),(R Z2433 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1130 7),Z4063,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,(R Z2645 u123 123)⟩,⟨⟨Z553,Z3783,Z553,Z553⟩,⟨Z1332,(R Z4154 u120 120),Z1332,Z1332⟩,(R u57 Z2076 57),Z2761⟩,⟨⟨(R u96 Z771 96),Z3921,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1468,Z2259,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z984,Z4009,Z984,Z984⟩,(R u65 Z1685 65),Z2511⟩,⟨⟨Z391,Z3591,Z391,Z391⟩,⟨(R Z1187 u32 32),Z4083,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1889,Z2661⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,(R Z1373 u123 123),(R u106 Z2147 106),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z835 65),Z3937,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1511 96),Z2303,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z163,Z3422,Z163,Z163⟩,⟨Z1034,Z4027,Z1034,Z1034⟩,Z1748,Z2565⟩,⟨⟨(R u106 Z457 106),Z3653,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u121 Z1257 121),Z4112,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1947 70),Z2693⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,Z2191,Z2831⟩,⟨⟨Z880,Z3955,Z880,Z880⟩,Z1546,(R Z2355 u42 42),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1089 70),Z4045,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,Z2604⟩,⟨⟨Z503,Z3735,Z503,Z503⟩,⟨Z1300,Z4138,Z1300,Z1300⟩,(R u71 Z1994 71),Z2730⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2223,Z2875⟩,⟨⟨Z921,Z3973,Z921,Z921⟩,Z1573,Z2389,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z3997,Z958,Z958⟩,(R u1 Z1644 1),(R u64 Z2449 64)⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1146 71),(R Z4069 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,Z2649⟩,⟨⟨Z569,Z3789,Z569,Z569⟩,⟨Z1342,(R Z4158 u120 120),Z1342,Z1342⟩,(R u57 Z2083 57),Z2768⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),Z2269,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3376,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,Z4013,Z999,Z999⟩,Z1705,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z405 65),Z3601,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1212 u120 120),Z4087,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1900 u69 69),Z2665⟩,⟨⟨Z622,Z3837,Z622,Z622⟩,Z1378,(R u106 Z2154 106),Z2807⟩,⟨⟨Z847,Z3941,Z847,Z847⟩,Z1516,Z2313,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z190,Z3432,Z190,Z190⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,Z1754,Z2571⟩,⟨⟨(R u106 Z466 106),Z3660,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1263,Z4126,Z1263,Z1263⟩,Z1952,Z2700⟩,⟨⟨(R u70 Z676 70),Z3876,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,Z2195,Z2846⟩,⟨⟨Z892,Z3961,Z892,Z892⟩,Z1553,Z2363,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1795,Z2618⟩,⟨⟨Z516,Z3742,Z516,Z516⟩,⟨Z1307,(R Z4142 u112 112),Z1307,Z1307⟩,(R u71 Z2002 71),Z2742⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1445,Z2231,(R u57 Z2916 57)⟩,⟨⟨Z928,Z3977,Z928,Z928⟩,Z1579,Z2401,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3324,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,Z4001,Z974,Z974⟩,(R u65 Z1670 65),Z2488⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3572,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1153 71),(R Z4073 u120 120),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1866,Z2653⟩,⟨⟨Z578,Z3803,Z578,Z578⟩,⟨Z1347,(R Z4162 u120 120),Z1347,Z1347⟩,(R u121 (R u106 Z2100 106) 121),Z2786⟩,⟨⟨(R u1 Z806 1),Z3929,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2281,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z4017,Z1003,Z1003⟩,(R u106 Z1724 106),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z412 65),Z3620,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1226 57),Z4104,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),Z2676⟩,⟨⟨(R Z630 u69 69),Z3854,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1385,(R (R u106 Z2164 106) u122 122),Z2811⟩,⟨⟨Z858,Z3945,Z858,Z858⟩,(R u96 Z1520 96),(R Z2326 u125 125),Z3098⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3437,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),Z4036,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1770,Z2583⟩,⟨⟨Z478,Z3682,Z478,Z478⟩,⟨Z1290,Z4130,Z1290,Z1290⟩,(R u7 Z1974 7),Z2721⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,(R u96 Z1413 96),Z2201,(R Z2855 u120 120)⟩,⟨⟨Z900,Z3965,Z900,Z900⟩,(R u96 Z1563 96),(R Z2379 u112 112),Z3183⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3510,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),(R Z4055 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1800,Z2624⟩,⟨⟨Z526,Z3762,Z526,Z526⟩,⟨(R Z1318 u122 122),(R Z4146 u112 112),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2019,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3909,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1453,Z2241,(R u57 Z2920 57)⟩,⟨⟨Z935,Z3981,Z935,Z935⟩,(R u96 Z1616 96),Z2422,(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z978,Z4005,Z978,Z978⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3578,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1163,Z4078,Z1163,Z1163⟩,Z1881,Z2657⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,⟨Z1356,Z4166,Z1356,Z1356⟩,(R u121 Z2107 121),Z2797⟩,⟨⟨(R u65 Z826 65),Z3933,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1505 u32 32),Z2299,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3401,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z4023,Z1022,Z1022⟩,(R u106 Z1733 106),Z2561⟩,⟨⟨Z433,Z3644,Z433,Z433⟩,⟨(R u121 Z1249 121),Z4108,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),Z2683⟩,⟨⟨(R u6 Z651 6),Z3862,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1400 u32 32),(R (R u106 Z2169 106) u122 122),Z2818⟩,⟨⟨Z873,Z3949,Z873,Z873⟩,Z1526,Z2331,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),Z4041,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,(R Z2591 u122 122)⟩,⟨⟨Z490,Z3721,Z490,Z490⟩,⟨Z1295,Z4134,Z1295,Z1295⟩,Z1979,Z2725⟩,⟨⟨(R u7 Z701 7),Z3897,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,(R Z2219 u123 123),Z2862⟩,⟨⟨Z907,Z3969,Z907,Z907⟩,(R u96 Z1567 96),Z2385,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3517,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),(R Z4059 u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1825,Z2639⟩,⟨⟨Z534,Z3776,Z534,Z534⟩,⟨Z1322,Z4150,Z1322,Z1322⟩,(R Z2060 u120 120),Z2755⟩,⟨⟨Z752,Z3915,Z752,Z752⟩,Z1460,(R u106 Z2252 106),(R u57 Z2924 57)⟩,⟨⟨Z945,Z3985,Z945,Z945⟩,(R u96 Z1627 96),(R Z2429 u112 112),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z952,Z3992,Z952,Z952⟩,(R (R u96 Z1638 96) u128 128),(R u64 Z2438 64)⟩,⟨⟨(R u71 Z310 71),Z3547,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1139 71),Z4065,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,(R Z2646 u123 123)⟩,⟨⟨Z556,Z3784,Z556,Z556⟩,⟨Z1334,Z4155,Z1334,Z1334⟩,(R u57 Z2078 57),Z2762⟩,⟨⟨(R u96 Z777 96),Z3922,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1471,(R u106 Z2263 106),(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3372,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,Z4010,Z986,Z986⟩,Z1687,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z396 65),Z3593,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u96 Z1191 96),Z4084,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1890,Z2662⟩,⟨⟨Z612,Z3831,Z612,Z612⟩,(R Z1374 u123 123),(R u106 Z2148 106),Z2804⟩,⟨⟨(R u65 Z837 65),Z3938,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,Z2304,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z187,Z3424,Z187,Z187⟩,⟨Z1035,(R Z4028 u120 120),Z1035,Z1035⟩,Z1749,Z2567⟩,⟨⟨Z459,Z3654,Z459,Z459⟩,⟨(R u121 Z1258 121),Z4123,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1949 70),(R Z2696 u120 120)⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1406 96),Z2192,Z2843⟩,⟨⟨Z882,Z3956,Z882,Z882⟩,Z1547,(R u106 Z2360 106),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3486,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1091 70),Z4046,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,Z2615⟩,⟨⟨Z506,Z3737,Z506,Z506⟩,⟨Z1301,Z4139,Z1301,Z1301⟩,(R u71 Z1997 71),Z2733⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,Z2228,Z2882⟩,⟨⟨Z922,Z3974,Z922,Z922⟩,Z1575,Z2393,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z968,Z3998,Z968,Z968⟩,(R u1 Z1647 1),(R u64 Z2451 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1148 71),Z4070,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2650⟩,⟨⟨Z574,Z3791,Z574,Z574⟩,⟨Z1344,Z4159,Z1344,Z1344⟩,(R u121 (R u106 Z2093 106) 121),Z2770⟩,⟨⟨(R u1 Z798 1),Z3926,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),(R Z2274 u112 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3378,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z4014,Z1000,Z1000⟩,(R Z1715 u42 42),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z408 65),Z3603,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1216,Z4088,Z1216,Z1216⟩,(R Z1901 u69 69),Z2666⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,Z1379,(R u106 Z2156 106),Z2808⟩,⟨⟨Z849,Z3942,Z849,Z849⟩,Z1517,Z2317,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4032,Z1045,Z1045⟩,Z1760,Z2573⟩,⟨⟨Z468,Z3666,Z468,Z468⟩,⟨Z1269,Z4127,Z1269,Z1269⟩,Z1958,Z2703⟩,⟨⟨(R u70 Z677 70),Z3879,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1410,Z2196,Z2847⟩,⟨⟨Z894,Z3962,Z894,Z894⟩,(R Z1558 u32 32),Z2365,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3503,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),Z4051,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1797,Z2619⟩,⟨⟨Z521,Z3756,Z521,Z521⟩,⟨Z1309,(R (R Z4143 u112 112) u120 120),Z1309,Z1309⟩,(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1448,Z2232,(R u57 Z2917 57)⟩,⟨⟨Z929,Z3978,Z929,Z929⟩,Z1586,Z2419,(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z4002,Z975,Z975⟩,(R u65 Z1673 65),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3574,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1155 71),Z4074,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1869,Z2654⟩,⟨⟨Z579,Z3805,Z579,Z579⟩,⟨Z1350,(R Z4163 u120 120),Z1350,Z1350⟩,(R u121 Z2102 121),Z2787⟩,⟨⟨Z814,Z3930,Z814,Z814⟩,Z1487,Z2285,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,Z1725,(R u121 Z2532 121)⟩,⟨⟨Z417,Z3629,Z417,Z417⟩,⟨(R u57 Z1229 57),(R Z4105 u112 112),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1914 6),Z2677⟩,⟨⟨(R Z632 u69 69),Z3858,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1389,(R (R u106 Z2166 106) u122 122),Z2812⟩,⟨⟨Z860,Z3946,Z860,Z860⟩,(R u96 Z1522 96),(R Z2327 u125 125),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3439,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1054 u69 69),Z4038,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1772,Z2586⟩,⟨⟨Z480,Z3716,Z480,Z480⟩,⟨Z1291,Z4131,Z1291,Z1291⟩,(R u7 Z1976 7),Z2722⟩,⟨⟨(R u7 Z691 7),Z3883,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1414 96),Z2203,(R Z2856 u120 120)⟩,⟨⟨Z902,Z3966,Z902,Z902⟩,(R u96 Z1564 96),Z2382,Z3204⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3512,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,Z1820,Z2626⟩,⟨⟨Z527,Z3763,Z527,Z527⟩,⟨(R Z1319 u122 122),Z4147,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2023,(R Z2752 u125 125)⟩,⟨⟨Z735,Z3910,Z735,Z735⟩,Z1456,Z2242,(R u57 Z2921 57)⟩,⟨⟨Z937,Z3982,Z937,Z937⟩,(R u96 Z1618 96),Z2424,(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z979,Z4006,Z979,Z979⟩,(R u65 Z1681 65),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3579,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1170,Z4080,Z1170,Z1170⟩,Z1883,Z2658⟩,⟨⟨Z599,Z3827,Z599,Z599⟩,⟨(R Z1370 u123 123),Z4167,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 Z2109 121),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z828 65),Z3934,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1508 96),Z2300,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3407,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4024 u112 112),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u106 Z1736 106),Z2562⟩,⟨⟨(R Z446 u42 42),Z3645,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u121 Z1251 121),(R Z4109 u120 120),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),Z2687⟩,⟨⟨(R u70 Z661 70),Z3863,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1402 96),Z2170,Z2819⟩,⟨⟨Z875,Z3950,Z875,Z875⟩,Z1532,Z2332,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3463,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,(R Z2592 u122 122)⟩,⟨⟨Z493,Z3722,Z493,Z493⟩,⟨Z1296,Z4135,Z1296,Z1296⟩,(R u71 Z1988 71),Z2726⟩,⟨⟨(R u7 Z703 7),Z3898,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),(R Z2220 u123 123),(R u64 Z2867 64)⟩,⟨⟨Z913,Z3970,Z913,Z913⟩,(R u96 Z1569 96),Z2386,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3519,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1122 7),Z4060,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R Z2641 u123 123)⟩,⟨⟨Z537,Z3778,Z537,Z537⟩,⟨Z1324,Z4151,Z1324,Z1324⟩,(R (R Z2061 u112 112) u120 120),Z2757⟩,⟨⟨(R Z760 u32 32),Z3916,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,(R u106 Z2253 106),(R u57 Z2925 57)⟩,⟨⟨Z947,Z3986,Z947,Z947⟩,(R u96 Z1634 96),(R Z2430 u112 112),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,Z3995,Z954,Z954⟩,(R (R u96 Z1639 96) u128 128),(R u64 Z2443 64)⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1142 71),Z4067,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,Z2647⟩,⟨⟨Z566,Z3786,Z566,Z566⟩,⟨Z1336,Z4156,Z1336,Z1336⟩,(R u57 Z2080 57),Z2764⟩,⟨⟨(R Z787 u112 112),(R Z3923 u112 112),(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1476 u125 125),(R u106 Z2264 106),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3373,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z990,Z4011,Z990,Z990⟩,Z1693,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z399 65),Z3596,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u96 Z1194 96),Z4085,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1892,Z2663⟩,⟨⟨Z616,Z3833,Z616,Z616⟩,Z1375,(R u106 Z2150 106),(R Z2805 u120 120)⟩,⟨⟨Z840,Z3939,Z840,Z840⟩,Z1513,Z2306,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z188,Z3425,Z188,Z188⟩,⟨Z1037,Z4029,Z1037,Z1037⟩,Z1751,Z2568⟩,⟨⟨(R u106 Z460 106),Z3656,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u121 Z1260 121),(R Z4124 u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),(R Z2698 u120 120)⟩,⟨⟨(R u70 Z673 70),Z3874,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1407 96),Z2193,Z2844⟩,⟨⟨Z886,Z3959,Z886,Z886⟩,Z1549,(R u106 Z2361 106),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3498,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z4047,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,Z2616⟩,⟨⟨Z507,Z3738,Z507,Z507⟩,⟨Z1303,(R Z4140 u112 112),Z1303,Z1303⟩,(R u71 Z1999 71),Z2736⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,Z2229,(R u57 Z2914 57)⟩,⟨⟨Z924,Z3975,Z924,Z924⟩,Z1576,Z2394,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z3999 u112 112),Z972,Z972⟩,(R u1 Z1653 1),(R u64 Z2455 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3569,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1150 71),Z4071,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1857,Z2651⟩,⟨⟨Z575,Z3792,Z575,Z575⟩,⟨Z1345,Z4160,Z1345,Z1345⟩,(R u121 (R u106 Z2096 106) 121),Z2784⟩,⟨⟨(R u1 Z802 1),Z3927,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1480 u125 125),Z2276,(R u57 Z2947 57)⟩⟩,⟨⟨⟨Z88,Z3382,Z88,Z88⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,(R u106 Z1721 106),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z409 65),Z3610,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1220 57),Z4089,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1902 u69 69),Z2667⟩,⟨⟨(R Z627 u69 69),Z3840,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R u106 Z2158 106),Z2809⟩,⟨⟨Z854,Z3943,Z854,Z854⟩,(R u96 Z1518 96),(R Z2323 u125 125),Z3052⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3434,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,Z4033,Z1048,Z1048⟩,Z1763,Z2579⟩,⟨⟨Z474,Z3670,Z474,Z474⟩,⟨Z1280,(R Z4128 u120 120),Z1280,Z1280⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨(R u70 Z679 70),Z3880,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,Z2197,Z2849⟩,⟨⟨Z896,(R Z3963 u112 112),Z896,Z896⟩,(R u96 Z1561 96),(R u106 Z2372 106),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3508,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),Z4053,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1798,Z2621⟩,⟨⟨Z522,Z3760,Z522,Z522⟩,⟨Z1312,(R Z4144 u112 112),Z1312,Z1312⟩,(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1450,Z2233,(R u57 Z2918 57)⟩,⟨⟨Z931,Z3979,Z931,Z931⟩,(R u96 Z1614 96),Z2420,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z4003,Z976,Z976⟩,(R u65 Z1675 65),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3575,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1156 71),Z4075,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),Z2655⟩,⟨⟨Z580,Z3806,Z580,Z580⟩,⟨Z1351,(R Z4164 u120 120),Z1351,Z1351⟩,(R u121 Z2104 121),Z2788⟩,⟨⟨(R u65 Z821 65),(R Z3931 u120 120),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,Z2291,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z4020,Z1013,Z1013⟩,(R u106 Z1727 106),Z2537⟩,⟨⟨Z421,Z3633,Z421,Z421⟩,⟨(R u57 Z1235 57),Z4106,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),Z2681⟩,⟨⟨Z633,Z3859,Z633,Z633⟩,Z1390,(R (R u106 Z2167 106) u122 122),Z2813⟩,⟨⟨Z863,Z3947,Z863,Z863⟩,(R u96 Z1523 96),(R Z2328 u125 125),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3441,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1056 u69 69),Z4039,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1773,(R Z2588 u122 122)⟩,⟨⟨Z481,Z3718,Z481,Z481⟩,⟨Z1292,(R Z4132 u112 112),Z1292,Z1292⟩,(R u7 Z1977 7),Z2723⟩,⟨⟨(R u7 Z694 7),Z3895,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2214,(R Z2857 u120 120)⟩,⟨⟨Z903,Z3967,Z903,Z903⟩,(R u96 Z1565 96),Z2383,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3514,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1113 7),Z4057,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1823,Z2627⟩,⟨⟨Z529,Z3774,Z529,Z529⟩,⟨(R Z1320 u122 122),Z4148,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2028,Z2753⟩,⟨⟨Z739,Z3911,Z739,Z739⟩,Z1457,Z2243,(R u57 Z2922 57)⟩,⟨⟨Z939,Z3983,Z939,Z939⟩,(R u96 Z1619 96),Z2425,(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z980,(R Z4007 u120 120),Z980,Z980⟩,(R u65 Z1682 65),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z370 1),Z3583,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,Z1884,Z2659⟩,⟨⟨(R Z601 u5 5),Z3828,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1371 u123 123),(R u106 Z2144 106),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z830 65),Z3935,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1509 96),Z2301,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),Z4025,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1742,Z2563⟩,⟨⟨(R u106 Z451 106),Z3647,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u121 Z1252 121),Z4110,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨(R u70 Z664 70),Z3864,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,Z2179,Z2820⟩,⟨⟨Z876,Z3951,Z876,Z876⟩,Z1534,Z2333,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3467,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1077 6),Z4043,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1778,(R Z2593 u122 122)⟩,⟨⟨Z500,Z3724,Z500,Z500⟩,⟨Z1297,(R Z4136 u120 120),Z1297,Z1297⟩,(R u71 Z1991 71),Z2727⟩,⟨⟨Z709,Z3899,Z709,Z709⟩,(R u96 Z1419 96),(R Z2221 u123 123),(R u64 Z2868 64)⟩,⟨⟨Z916,(R Z3971 u120 120),Z916,Z916⟩,(R u96 Z1570 96),Z2387,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3522,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1833,(R Z2642 u123 123)⟩,⟨⟨Z551,Z3780,Z551,Z551⟩,⟨Z1328,Z4152,Z1328,Z1328⟩,(R (R Z2062 u112 112) u120 120),Z2758⟩,⟨⟨(R Z763 u32 32),Z3919,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1465,Z2257,(R u57 Z2926 57)⟩,⟨⟨Z949,Z3987,Z949,Z949⟩,(R (R u96 Z1635 96) u128 128),(R Z2431 u112 112),(R u64 Z3276 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223141 ok2223141)
