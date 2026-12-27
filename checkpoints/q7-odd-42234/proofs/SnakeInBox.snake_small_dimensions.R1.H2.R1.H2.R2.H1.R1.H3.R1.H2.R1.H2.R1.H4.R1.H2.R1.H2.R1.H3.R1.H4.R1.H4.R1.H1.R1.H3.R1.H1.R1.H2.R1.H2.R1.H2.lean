import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 70927023841401) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 15704342535) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421881) (lf 105180088500219139439820828)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 100066832859176) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 84628054252200188107210772) (lf 3539273) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772813337) (lf 128655746220096) (lf 31339772813337) (lf 31339772813337)) (lf 100949364644900102929465414) (lf 61030211084363)) (node (node (lf 12819112095) (lf 3506559) (lf 12819112095) (lf 12819112095)) (node (lf 35738221977645) (lf 16644964472) (lf 35738221977645) (lf 35738221977645)) (lf 53332287348761) (lf 141303419347153))) (node (node (node (lf 565253) (lf 141304358904033) (lf 565253) (lf 565253)) (node (lf 10920688686960707141640) (lf 12214255633) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595545760) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3424547) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564270279) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576596) (lf 3490139) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023577) (lf 117661971955796) (lf 66524816023577) (lf 66524816023577)) (lf 12396644407632502292496) (lf 68726792429613)) (node (node (lf 53330676293657) (lf 13422862408) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 136903762043093) (lf 2039929))) (node (node (node (lf 110512261243017) (lf 9482761497348356702400) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 15301640209) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 99516071190675) (lf 3309873) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 109963377180726) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509461699) (lf 1612349146650951718)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (node (lf 136901614280873) (lf 136353804124246) (lf 136901614280873) (lf 136901614280873)) (lf 1531274456747122756) (lf 69826438324327)) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (lf 34638576148527) (lf 136904298930329) (lf 1925307))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 100065759117336) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 8265145767599913156766)) (node (node (lf 47830836387863) (lf 3375425) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366241058964) (lf 119859250413626) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 16712081637)) (node (node (lf 14832378013) (lf 3473785) (lf 14832378013) (lf 14832378013)) (node (lf 11584834534455803985946) (lf 138553498501216) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 122610110881991) (lf 131407411994831)) (node (node (lf 55528894308389) (lf 12885426183) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 1810525) (lf 16980353213)))) (node (node (node (node (lf 1597573) (lf 70927023808577) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 16643981319) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389089) (lf 123709890977949)) (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 116559507521576) (lf 7449468967) (lf 7449468967)) (lf 7896134315035445444742) (lf 141302345490649)) (node (node (lf 88520954929301) (lf 3178833) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524816023607) (lf 139650862661696) (lf 66524816023607) (lf 66524816023607)) (lf 16040730831) (lf 1630363545496281162)) (node (node (lf 14966579355) (lf 1187845) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311901) (lf 139654620758136) (lf 68723839311901) (lf 68723839311901)) (lf 53332287332425) (lf 16174948529))) (node (node (node (lf 1613957) (lf 141304224751841) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 12885426193) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 9298167940976408625308)) (node (node (lf 1220629) (lf 3227943) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 117659824472116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7969930299079227113608) (lf 195720318328900)) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 126458065109076) (lf 101717107974297) (lf 101717107974297)) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 123705863954589) (lf 14630469637) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971869) (lf 123709622509721) (lf 17249018073))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 15704342545) (lf 102815948431523) (lf 102815948431523)) (lf 55530505183301) (lf 140202833862871)) (node (node (lf 99516339658901) (lf 3473717) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387141674337476644) (lf 123157516910646) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1053962173263995074) (lf 131407143297191)) (node (node (lf 6241361947) (lf 3457387) (lf 6241361947) (lf 6241361947)) (node (lf 136902151184537) (lf 125358956118106) (lf 136902151184537) (lf 136902151184537)) (lf 12544200349672429617172) (lf 69826438324271)) (node (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 96114251527134608588390430) (lf 9150562459341049888920) (lf 70926889492573))) (node (node (node (lf 647185) (lf 3293453) (lf 647185) (lf 647185)) (node (lf 11611234469) (lf 116558433779736) (lf 11611234469) (lf 11611234469)) (lf 8412670172896167501956) (lf 9371950412022486253726)) (node (node (lf 100615985504407) (lf 3522881) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 128655343566906) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 16711983273)) (node (node (lf 8117414157133615939732) (lf 3219847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325083) (lf 16107995236) (lf 12819325083) (lf 12819325083)) (lf 122060287959238) (lf 9372026984762366017742)) (node (node (lf 125906229436579) (lf 14227767303) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751548590) (lf 53332555816989) (lf 8658083935)))) (node (node (node (node (lf 1335443) (lf 70926889394241) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 17046683655) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744801) (lf 123709890928845)) (node (node (lf 1319057) (lf 3162395) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 125355600674856) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 141302345474265)) (node (node (lf 101715631349911) (lf 3391829) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953542185) (lf 123158724870216) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 8191210140627843104918) (lf 11275378728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 48933972287513) (lf 991319))) (node (node (node (lf 581639) (lf 141304224555201) (lf 581639) (lf 581639)) (node (lf 11342766217) (lf 14227767313) (lf 11342766217) (lf 11342766217)) (lf 1450199766641705027) (lf 69825498701915)) (node (node (lf 46732801122323) (lf 3457321) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 126455917625396) (lf 132503030849705) (lf 132503030849705)) (lf 58829979623499) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136902151184567) (lf 138552693194836) (lf 136902151184567) (lf 136902151184567)) (lf 8265082710607389065360) (lf 139104396091565)) (node (node (lf 106113677893785) (lf 15301640197) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 123709622493385) (lf 2089213))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 16643981329) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 6641530511650192507012) (lf 3359035) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363464596172608667668) (lf 16107618358) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 15504023753)) (node (node (lf 6241361941) (lf 3162479) (lf 6241361941) (lf 6241361941)) (node (lf 9150449853405433495704) (lf 136354072559706) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 121510330671253) (lf 140203907735787)) (node (node (lf 1351717) (lf 10201653272) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 1558297154291458122) (lf 1711438235534327868))) (node (node (node (lf 1302673) (lf 3244303) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 125354526933016) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 70925010313297)) (node (node (lf 118209782210711) (lf 3457347) (lf 118209782210711) (lf 118209782210711)) (node (lf 104465954168998) (lf 139650460008506) (lf 104465954168998) (lf 104465954168998)) (lf 8707854109071898132676) (lf 16174882985)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (node (lf 35738222026797) (lf 128658296356966) (lf 35738222026797) (lf 35738222026797)) (lf 122060220711062) (lf 9372022478413690945710)) (node (node (lf 6641602578041397330052) (lf 14630469639) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1581121) (lf 68725718605901) (lf 17249067199)))) (node (node (node (node (lf 1089541) (lf 141304359002337) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 136350717116456) (lf 16040452267) (lf 16040452267)) (lf 12101460473106039078920) (lf 123709622460577)) (node (node (lf 119307817394325) (lf 3539285) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279119913) (lf 16107765832) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 59930565189677)) (node (node (lf 53330676293663) (lf 12214902838) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 66526963769369) (lf 1040439))) (node (node (node (lf 1630343) (lf 141303419248833) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 14630469649) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 52232909938767)) (node (node (lf 46732801187861) (lf 3457325) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 138550545711156) (lf 132504104607917) (lf 132504104607917)) (lf 12175328513094859710530) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3457381) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288703145) (lf 125358687682646) (lf 106115288703145) (lf 106115288703145)) (lf 1744981) (lf 9298240007368016167084)) (node (node (lf 7084274890716363292816) (lf 15704342533) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244527) (lf 119311307448473) (lf 2089195))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (node (lf 7315234859) (lf 17046683665) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 7822230220957885309060) (lf 3506491) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 105565599039546) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 16175128745)) (node (node (lf 12684861595) (lf 3252619) (lf 12684861595) (lf 12684861595)) (node (lf 33539064422427) (lf 126458870415456) (lf 33539064422427) (lf 33539064422427)) (lf 118761551593620) (lf 132507192058063)) (node (node (lf 29140078338083) (lf 12080701492) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117039) (lf 1558297154224209946) (lf 17249050845))) (node (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 106390194929471084095537184)) (node (node (lf 7896026205551422750854) (lf 3408201) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104465886920854) (lf 119859653066816) (lf 104465886920854) (lf 104465886920854)) (lf 6376005711) (lf 1117019166727536808)) (node (node (lf 6375858207) (lf 3359103) (lf 6375858207) (lf 6375858207)) (node (lf 33539064504349) (lf 139653412798566) (lf 33539064504349) (lf 33539064504349)) (lf 66526426882133) (lf 132507191877809)) (node (node (lf 1368103) (lf 15301640199) (lf 1368103) (lf 1368103)) (lf 96718788228421268288241696) (lf 53332555767837) (lf 17114587327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 70927023841377) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 15704580202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421873) (lf 123709890978005)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 102265856147496) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 84628054252196339615170568) (lf 3162443) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136309) (lf 16107700288) (lf 66524279136309) (lf 66524279136309)) (lf 14027448523) (lf 61030211084331)) (node (node (lf 14966595743) (lf 3539327) (lf 14966595743) (lf 14966595743)) (node (lf 35738221977629) (lf 16913399932) (lf 35738221977629) (lf 35738221977629)) (lf 66526426882121) (lf 132507057660081))) (node (node (node (lf 1122437) (lf 141304358904001) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 12215001142) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9445602264933595480224) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 3506467) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (lf 13490512009) (lf 9445746397715736690848)) (node (node (lf 7969822186296669536392) (lf 3539291) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279021593) (lf 119860995244116) (lf 66524279021593) (lf 66524279021593)) (lf 132505178595533) (lf 13429720636300764741676)) (node (node (lf 87045020344130017658339344) (lf 14228168788) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472877) (lf 119311441764505) (lf 8658034777))) (node (node (node (lf 6198790635083801870468) (lf 3162371) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736874783114616866) (lf 15302008932) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505150531) (lf 140202833862875)) (node (node (lf 117108257235091) (lf 3375413) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855301943827497287824) (lf 116560447045686) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 981897982156300482) (lf 16040911047)) (node (node (lf 2214830107) (lf 3359083) (lf 2214830107) (lf 2214830107)) (node (lf 136901614280857) (lf 138552827412566) (lf 136901614280857) (lf 136901614280857)) (lf 1531274456747122708) (lf 61030076833871)) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (lf 34638576148511) (lf 136903761928345) (lf 1794235))) (node (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 102264782405656) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 9371954918371161194654)) (node (node (lf 84023517546408279781031942) (lf 3408193) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163456660) (lf 123157785346106) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 16175112393)) (node (node (lf 12684861589) (lf 3506553) (lf 12684861589) (lf 12684861589)) (node (lf 1414163272302936090) (lf 139653010145376) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 122610110881943) (lf 131407411994799)) (node (node (lf 55528894341157) (lf 12886007872) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 53332555817045) (lf 141304224522429)))) (node (node (node (node (lf 1204359) (lf 70927023611969) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 16644104312) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744825) (lf 121510733455565)) (node (node (lf 401425) (lf 3473689) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 117659019165736) (lf 7449600047) (lf 7449600047)) (lf 8486430125394151096454) (lf 123710025179297)) (node (node (lf 84122774184073) (lf 3211601) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 116561655005256) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 1630363545496281130)) (node (node (lf 12819095703) (lf 1089553) (lf 12819095703) (lf 12819095703)) (node (lf 68723570810925) (lf 139654889193596) (lf 68723570810925) (lf 68723570810925)) (lf 66526963769429) (lf 9445818464107209818288))) (node (node (node (lf 73735) (lf 141304224751809) (lf 73735) (lf 73735)) (node (lf 11342766245) (lf 12886089792) (lf 11342766245) (lf 11342766245)) (lf 4765294659) (lf 1826911)) (node (node (lf 15944596496403) (lf 3309863) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908654132681342992) (lf 119858847760436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1663051) (lf 195720318328868)) (node (node (lf 50031738724379) (lf 3408225) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297269) (lf 128657088397396) (lf 136901614297269) (lf 136901614297269)) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 106113677910169) (lf 14630821978) (lf 106113677910169) (lf 106113677910169)) (lf 7084401006900703232156) (lf 136903762043081) (lf 17249018041))) (node (node (node (lf 368657) (lf 3227907) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 123710025162911)) (node (node (lf 117108525703317) (lf 3506485) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387141674337476628) (lf 125356540198966) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1053962173398212802) (lf 130857387475110)) (node (node (lf 4093911069) (lf 3506539) (lf 4093911069) (lf 4093911069)) (node (lf 136901614182553) (lf 126458467762266) (lf 136901614182553) (lf 136901614182553)) (lf 121510599237829) (lf 13503516619794991923246)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 9150593986187708924056) (lf 70926889492541))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 117657945423896) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 1843297)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091735) (lf 16107651130) (lf 105015777091735) (lf 105015777091735)) (lf 14832738501) (lf 15369576617)) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 136354743648356) (lf 855787295844155546) (lf 855787295844155546)) (lf 122060287959190) (lf 9372026984762366017710)) (node (node (lf 99517413531813) (lf 14228185172) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751548574) (lf 51133398294605) (lf 14093889002892771967038)))) (node (node (node (node (lf 1597587) (lf 70926620958785) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 17046757502) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171377) (lf 139103322218709)) (node (node (lf 1450129) (lf 3522845) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 126455112319016) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 123709890961569)) (node (node (lf 119307817394327) (lf 3424597) (lf 119307817394327) (lf 119307817394327)) (node (lf 35737953542169) (lf 125357748158536) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 1941613)) (node (node (lf 1318945) (lf 12080021509) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 66526426865689) (lf 991287))) (node (node (node (lf 1122439) (lf 141303956250849) (lf 1122439) (lf 1122439)) (node (lf 11879653541) (lf 14228267092) (lf 11879653541) (lf 11879653541)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 29139004497941) (lf 3506473) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 128654940913716) (lf 132504104607919) (lf 132504104607919)) (lf 50033081278531) (lf 15906676933)) (node (node (lf 102815008792731) (lf 3375461) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107875993) (lf 139652204838996) (lf 101717107875993) (lf 101717107875993)) (lf 8855378520966094717072) (lf 139104127590605)) (node (node (lf 123705863938201) (lf 15301910628) (lf 123705863938201) (lf 123705863938201)) (lf 9298010295745849426076) (lf 136904298930389) (lf 2072811))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 16644186232) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907571876035) (lf 140202699612375)) (node (node (lf 7822122132367603810436) (lf 3391803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 136351656640566) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 15504023721)) (node (node (lf 85837127663781805736280084) (lf 3285391) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9150449853405299277976) (lf 138553095848026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 120960776315076) (lf 132507192090831)) (node (node (lf 24741763391523) (lf 11274616839) (lf 24741763391523) (lf 24741763391523)) (lf 106115691372719) (lf 1558297154291458074) (lf 14020102025498287898684))) (node (node (node (lf 1433745) (lf 3260687) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 53332555735073)) (node (node (lf 6715326495144419672198) (lf 3227973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465954168982) (lf 109964048269376) (lf 104465954168982) (lf 104465954168982)) (lf 1695823) (lf 16711753897)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026781) (lf 16108011622) (lf 35738222026781) (lf 35738222026781)) (lf 1777753) (lf 16175194349)) (node (node (lf 8412490009117514285188) (lf 14630838362) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221944865) (lf 68725718605853) (lf 141304358756543)))) (node (node (node (node (lf 73733) (lf 141304358969585) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728417) (lf 139103053717709)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 138549740404776) (lf 12819226791) (lf 12819226791)) (lf 13490512069) (lf 9445746397716005191888)) (node (node (lf 119309428072601) (lf 3359067) (lf 119309428072601) (lf 119309428072601)) (node (lf 66524279119897) (lf 136352864600136) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 35736342732825) (lf 12483338298) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 66526426767385) (lf 843863))) (node (node (node (lf 40134926082057) (lf 9482770506747171700928) (lf 40134926082057) (lf 40134926082057)) (node (lf 58826892337187) (lf 14630920282) (lf 58826892337187) (lf 58826892337187)) (lf 1613893) (lf 69825364451415)) (node (node (lf 83418980732527781374738436) (lf 3522861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607913) (lf 139650057355316) (lf 132504104607913) (lf 132504104607913)) (lf 113813212455107) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3506533) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288703129) (lf 126458199326806) (lf 106115288703129) (lf 106115288703129)) (lf 51133264076869) (lf 8855504637150434525356)) (node (node (lf 8264866511433774596240) (lf 15704563818) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244511) (lf 136903762026649) (lf 2089179))) (node (node (node (lf 1679493) (lf 3178761) (lf 1679493) (lf 1679493)) (node (lf 3288703013) (lf 17046839422) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 140202699579599)) (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (node (lf 103366442524836) (lf 109963645616186) (lf 103366442524836) (lf 103366442524836)) (lf 7315628109) (lf 16711999689)) (node (node (lf 14832345243) (lf 3408249) (lf 14832345243) (lf 14832345243)) (node (lf 34638576050203) (lf 128657893703776) (lf 34638576050203) (lf 34638576050203)) (lf 120960574849172) (lf 132507192058031)) (node (node (lf 55528894275619) (lf 12214255623) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 14967087323) (lf 17249050813))) (node (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 106390194929471083827036192)) (node (node (lf 1253401) (lf 3424585) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (lf 7449731147) (lf 1117024664419893416)) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 16108044394) (lf 68723570860085) (lf 68723570860085)) (lf 48934106603545) (lf 17248952557)) (node (node (lf 25841275035683) (lf 15301927012) (lf 25841275035683) (lf 25841275035683)) (lf 96718788228421268288176160) (lf 68725987057741) (lf 140203773386943))))) (node (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1966087) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421857) (lf 123709890977997)) (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 105564391079976) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 123710025212065)) (node (node (lf 84628054252200188107210760) (lf 3490125) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558569) (lf 136352327729216) (lf 35737953558569) (lf 35737953558569)) (lf 14027448519) (lf 59930564976683)) (node (node (lf 10671579287) (lf 1089543) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311925) (lf 17047617662) (lf 68723839311925) (lf 68723839311925)) (lf 48934106505241) (lf 17248952529))) (node (node (node (lf 1220741) (lf 141304358772929) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 12482723857) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9445602264933327044768) (lf 9298167940976811278492)) (node (node (lf 10403111059) (lf 3162407) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 109963242962996) (lf 35737416622121) (lf 35737416622121)) (lf 14027399365) (lf 9445746396616225063072)) (node (node (lf 7969822190145161576584) (lf 3277149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288719541) (lf 123159530176596) (lf 106115288719541) (lf 106115288719541)) (lf 123709085573321) (lf 132507057873101)) (node (node (lf 87046200935750735069642768) (lf 14362001413) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472861) (lf 123709622509769) (lf 8658034745))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218878664867) (lf 15435874321) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 123710025195679)) (node (node (lf 117108525670547) (lf 3391797) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 16040911015)) (node (node (lf 1946378261) (lf 3391851) (lf 1946378261) (lf 1946378261)) (node (lf 106115288604825) (lf 139652339056726) (lf 106115288604825) (lf 106115288604825)) (lf 1531272257522401300) (lf 61030076833839)) (node (node (lf 2886000675) (lf 16912523388) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 9150593986187843240136) (lf 1144052859522465978))) (node (node (node (lf 253969) (lf 3244301) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 105563317338136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670170696942895236) (lf 9371954918371161129118)) (node (node (lf 100615582834835) (lf 3440961) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 125356808634426) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 16175112361)) (node (node (lf 14832345237) (lf 3539321) (lf 14832345237) (lf 14832345237)) (node (lf 1414164371814563866) (lf 126459138850916) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 119311441649815) (lf 140203773452495)) (node (node (lf 99517145063587) (lf 13422362631) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833759) (lf 53332555817037) (lf 1153060608667254972)))) (node (node (node (node (lf 1335431) (lf 70926889590881) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 106115691323553) (lf 139103053766869)) (node (node (lf 663569) (lf 3490073) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 119858042454056) (lf 11879702699) (lf 11879702699)) (lf 8486466154191170060422) (lf 123710025113761)) (node (node (lf 101715094462613) (lf 3342673) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136297) (lf 117661166649416) (lf 66524279136297) (lf 66524279136297)) (lf 14966972619) (lf 1630362445917274154)) (node (node (lf 14966579351) (lf 1187973) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 53332287332377) (lf 1040505))) (node (node (node (lf 188423) (lf 141304224686305) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 13422362641) (lf 11879653543) (lf 11879653543)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 29138736029715) (lf 3408169) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030849709) (lf 123157382692916) (lf 132503030849709) (lf 132503030849709)) (lf 50033081294923) (lf 195719848296484)) (node (node (lf 50031738740763) (lf 3440993) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719529) (lf 16107864148) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 123705863954585) (lf 15033171973) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401697964) (lf 119311441666201) (lf 16711884985))) (node (node (node (lf 630801) (lf 3252619) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 1966097) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 140202833862863)) (node (node (lf 117110136316053) (lf 3522869) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387139475112755220) (lf 126456051843126) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1679437) (lf 16175128805)) (node (node (lf 6241394717) (lf 3309933) (lf 6241394717) (lf 6241394717)) (node (lf 7084382990303170461848) (lf 128657491050586) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 121510599237781) (lf 13503584176538181550126)) (node (node (lf 11476983971) (lf 1187975) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 1794139) (lf 1711438235534458972))) (node (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 119856968712216) (lf 15906218155) (lf 15906218155)) (lf 43435608825923) (lf 70925010329681)) (node (node (lf 118209782161559) (lf 3391811) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (lf 15906480325) (lf 16712081609)) (node (node (lf 2214846491) (lf 3391869) (lf 2214846491) (lf 2214846491)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (lf 118761685827734) (lf 8855513644349823500462)) (node (node (lf 125906229469349) (lf 14362001415) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751483038) (lf 68725718605909) (lf 17249067247)))) (node (node (node (node (lf 1597603) (lf 141304359002361) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 10200743953) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 123709890928797)) (node (node (lf 1712273) (lf 3522847) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 128654135607336) (lf 11745452199) (lf 11745452199)) (lf 12101460469257547055112) (lf 123709890896033)) (node (node (lf 119309428007063) (lf 3473749) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524816023605) (lf 126457259802696) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 68726792478821)) (node (node (lf 35736342749209) (lf 12080685108) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 66526963769417) (lf 1040487))) (node (node (node (lf 1237127) (lf 141303956250817) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 14362001425) (lf 12416524453) (lf 12416524453)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 46731190542357) (lf 3522857) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 16107601972) (lf 106114751766697) (lf 106114751766697)) (lf 58829979639883) (lf 15369543845)) (node (node (lf 120407194837147) (lf 3391845) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297257) (lf 119861129461846) (lf 136901614297257) (lf 136901614297257)) (lf 8855446076609906966672) (lf 139104127590573)) (node (node (lf 123708011454621) (lf 15435874309) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 123709622493337) (lf 2072795))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 16912449553) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 7822230218758660702340) (lf 3440955) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 16712081639)) (node (node (lf 10805813403) (lf 3309935) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 29139809902627) (lf 11275395112) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372703) (lf 12765570287955624935450) (lf 1711436585126035516))) (node (node (node (lf 1695889) (lf 3293455) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 70925010214945)) (node (node (lf 7895918115861830975622) (lf 3162439) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101167352037526) (lf 116561118134336) (lf 101167352037526) (lf 101167352037526)) (lf 5436465227) (lf 1117024664420122824)) (node (node (lf 4228112407) (lf 3506557) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311931) (lf 136354877866086) (lf 68723839311931) (lf 68723839311931)) (lf 53332287348821) (lf 16175194321)) (node (node (lf 8412526037914533249156) (lf 15033171975) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 70922862469153) (lf 53332555767885) (lf 17114718431)))) (node (node (node (node (lf 172037) (lf 141304358969569) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 12080021521) (lf 26940786647049) (lf 26940786647049)) (lf 7121298999747529801888) (lf 139103053717661)) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 139649252048936) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 8302034753247350751392)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953443865) (lf 138551887888456) (lf 35737953443865) (lf 35737953443865)) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 12885426181) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138605) (lf 123709622509781) (lf 843831))) (node (node (node (lf 79790579942186610048679940) (lf 9482770506747171569856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 15033171985) (lf 58827831877675) (lf 58827831877675)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 83418980840616371454885892) (lf 3178801) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7084346957107568115856) (lf 102266795671606) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416455883) (lf 7449927751)) (node (node (lf 981886983952629915) (lf 3539301) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136902151184565) (lf 128657222615126) (lf 136902151184565) (lf 136902151184565)) (lf 48933972254741) (lf 9298226494919463764140)) (node (node (lf 8265006124671624773776) (lf 1966085) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956091) (lf 136904298930377) (lf 2089147))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 125908377215173) (lf 140202699579551)) (node (node (lf 30238247673875) (lf 3309887) (lf 30238247673875) (lf 30238247673875)) (node (lf 103366442524820) (lf 116560715481146) (lf 103366442524820) (lf 103366442524820)) (lf 100344827939109294114947140) (lf 16711999657)) (node (node (lf 10805813397) (lf 3424633) (lf 10805813397) (lf 10805813397)) (node (lf 1414164371881812010) (lf 16107962464) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 990910679573102740) (lf 140203907735759)) (node (node (lf 29140078370853) (lf 12214919222) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 14967070875) (lf 16980484317))) (node (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 139648178307096) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 106390194929469984315408416)) (node (node (lf 84626873552489231146975240) (lf 3457353) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558581) (lf 125357211287616) (lf 35737953558581) (lf 35737953558581)) (lf 6375989319) (lf 1117024664285675688)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860077) (lf 136355146301546) (lf 68723570860077) (lf 68723570860077)) (lf 53332287348809) (lf 16175177937)) (node (node (lf 56627600613411) (lf 15435874311) (lf 56627600613411) (lf 56627600613411)) (lf 96718788228421268019740704) (lf 68725987057693) (lf 1153061708313116862))))) (node (node (node (node (node (lf 1335429) (lf 70927023808609) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 1966215) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 139273) (lf 3408153) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 109962437656616) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 123710025179345)) (node (node (lf 84628054252200188107194376) (lf 3440975) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953558553) (lf 138551351017536) (lf 35737953558553) (lf 35737953558553)) (lf 14966989007) (lf 61030076604459)) (node (node (lf 12819095707) (lf 1106053) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311917) (lf 138555109113976) (lf 68723839311917) (lf 68723839311917)) (lf 66526426882073) (lf 17248952497))) (node (node (node (lf 1351813) (lf 141304224751857) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 12483436602) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9445602263833815416992) (lf 9298154428528259072156)) (node (node (lf 84672462880915) (lf 3211559) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416605737) (lf 116560312827956) (lf 35737416605737) (lf 35737416605737)) (lf 14564270277) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107974313) (lf 125358553464916) (lf 101717107974313) (lf 101717107974313)) (lf 132506252353743) (lf 132507057873069)) (node (node (lf 106113677910173) (lf 14362386518) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971885) (lf 136904298930391) (lf 1693423836756377656))) (node (node (node (lf 7379454313395251101828) (lf 3195139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 15436226662) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 123710025162959)) (node (node (lf 117110136283283) (lf 3424565) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 119858981978166) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398221003) (lf 15503777959)) (node (node (lf 4093878299) (lf 3441003) (lf 4093878299) (lf 4093878299)) (node (lf 136902151184553) (lf 123159932829786) (lf 136902151184553) (lf 136902151184553)) (lf 1531274456545656852) (lf 69826438324303)) (node (node (lf 1306066984232058915) (lf 17046683653) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823216705567) (lf 8265118743802991411352) (lf 2072701))) (node (node (node (lf 385041) (lf 3260685) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 109961363914776) (lf 11879686315) (lf 11879686315)) (lf 8412670172895966150788) (lf 9371954918370892693662)) (node (node (lf 118207768879251) (lf 3506497) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437260579666835849238) (lf 126456320278586) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832771277) (lf 16711983305)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (node (lf 12819341499) (lf 128658162139236) (lf 12819341499) (lf 12819341499)) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 99517413499043) (lf 13422878792) (lf 99517413499043) (lf 99517413499043)) (lf 7084410014100092207262) (lf 68725987057755) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 70926889590849) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744817) (lf 121510733455517)) (node (node (lf 1187977) (lf 3522841) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 123156577386536) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 123709890961617)) (node (node (lf 119307280507029) (lf 3375445) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524279136281) (lf 119860189937736) (lf 66524279136281) (lf 66524279136281)) (lf 16040714443) (lf 1630363545428901930)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 66526426865737) (lf 991335))) (node (node (node (lf 319495) (lf 141304224686273) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 13422960712) (lf 12416524455) (lf 12416524455)) (lf 5033746499) (lf 53332690034767)) (node (node (lf 46730922074131) (lf 3424553) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783081) (lf 125356405981236) (lf 106114751783081) (lf 106114751783081)) (lf 50032947060803) (lf 1603340847750348836)) (node (node (lf 50031738707987) (lf 3490145) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288719513) (lf 136353669906516) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353737) (lf 139104396091597)) (node (node (lf 123708011454623) (lf 15033475168) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697948) (lf 136903762043033) (lf 140754200232120))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 1966225) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 140202833862815)) (node (node (lf 117110136348821) (lf 3424567) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674136010772) (lf 128655075131446) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5436448843) (lf 16711999717)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (node (lf 9150418326558640242840) (lf 16107913306) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 119311307415701) (lf 132507192090855)) (node (node (lf 93469629776035) (lf 10200743943) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405471) (lf 51133398212635) (lf 1711438235534458940))) (node (node (node (lf 9961593105864873607174) (lf 3211535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 123155503644696) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 70925010329633)) (node (node (lf 118209782145171) (lf 3424579) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 138550948364346) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 16712081577)) (node (node (lf 2214846487) (lf 3416479) (lf 2214846487) (lf 2214846487)) (node (lf 35738222026805) (lf 139653278580836) (lf 35738222026805) (lf 35738222026805)) (lf 999917878962077846) (lf 9372026984762365821102)) (node (node (lf 125906229502117) (lf 14362402902) (lf 125906229502117) (lf 125906229502117)) (lf 9371806279240076607646) (lf 51133398294557) (lf 17249067231)))) (node (node (node (node (lf 873787397950718084) (lf 141304359002353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 10201735192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 1204243) (lf 3178785) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 16107503656) (lf 12819226795) (lf 12819226795)) (lf 12101460473106039095304) (lf 141302345474209)) (node (node (lf 101715631349909) (lf 3490133) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638497305) (lf 128656283091016) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 53328528793625) (lf 12214255621) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 53332287234073) (lf 1040471))) (node (node (node (lf 1368199) (lf 141303956119745) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 14362484822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 46732801155093) (lf 3309867) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 136351522422836) (lf 132503030833321) (lf 132503030833321)) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3424613) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614297241) (lf 123159664394326) (lf 136901614297241) (lf 136901614297241)) (lf 8855446076609772716176) (lf 9298240007368016167116)) (node (node (lf 123708011454617) (lf 15436128358) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244535) (lf 136903762026697) (lf 2072763))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 16912621692) (lf 3288703019) (lf 3288703019)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 7822230220957683957892) (lf 3473723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 139650191573046) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 16175128777)) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399019) (lf 125359358771296) (lf 34638710399019) (lf 34638710399019)) (lf 120960776315028) (lf 140203907735783)) (node (node (lf 55528088969251) (lf 12080021511) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117047) (lf 1558296054712582170) (lf 14020102025498287898684))) (node (node (node (lf 1302663) (lf 3358995) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 16107372568) (lf 15906349229) (lf 15906349229)) (lf 98531217821735768159698950) (lf 106390194929471084095537232)) (node (node (lf 7896026202252887867526) (lf 3227975) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855785096552431766) (lf 117660629778496) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465223) (lf 1080990369708572840)) (node (node (lf 6375596055) (lf 3539325) (lf 6375596055) (lf 6375596055)) (node (lf 33539064504365) (lf 138553901154406) (lf 33539064504365) (lf 33539064504365)) (lf 48934106603593) (lf 16175194289)) (node (node (lf 8412526040113757855876) (lf 15033491552) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96718788228421268288241712) (lf 68725987057749) (lf 17114718399)))) (node (node (node (node (lf 303109) (lf 141304358969537) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 12080783412) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9445602264933595545776) (lf 9298167940976811344076)) (node (node (lf 1234000593027235859) (lf 3391779) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (lf 14027399367) (lf 9445746397716005191840)) (node (node (lf 7969714099905612644488) (lf 3440987) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023593) (lf 139651399532616) (lf 66524816023593) (lf 66524816023593)) (lf 12396576851988690042896) (lf 68726792429645)) (node (node (lf 53330676293661) (lf 12885991488) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 119311441764553) (lf 712759))) (node (node (node (lf 79791760533807327459983364) (lf 9482770506746634698944) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 15033573472) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715075) (lf 123710025195735)) (node (node (lf 86321931657363) (lf 3211569) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855234388183685070992) (lf 105565330604086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 7449927719)) (node (node (lf 981886983818403986) (lf 3424615) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973658265) (lf 16107880534) (lf 101716973658265) (lf 101716973658265)) (lf 51132995510293) (lf 1957999)) (node (node (lf 8265006124671624741008) (lf 1966213) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956087) (lf 123709622395033) (lf 1925339))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 98966247473176) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 9371954918371161194702)) (node (node (lf 47830433718291) (lf 3350935) (lf 47830433718291) (lf 47830433718291)) (node (lf 101167217803412) (lf 117660227125306) (lf 101167217803412) (lf 101167217803412)) (lf 14027432139) (lf 15503794345)) (node (node (lf 12684894365) (lf 3449251) (lf 12684894365) (lf 12684894365)) (node (lf 1414164371881811994) (lf 136354475212896) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1761367) (lf 140203907735727)) (node (node (lf 55528357437477) (lf 12483354682) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 999920078253801626) (lf 16980484285))) (node (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 84628054144109948558278664) (lf 3490121) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 31339772813353) (lf 126456722931776) (lf 31339772813353) (lf 31339772813353)) (lf 7449731143) (lf 1925227)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860061) (lf 139653681234026) (lf 68723570860061) (lf 68723570860061)) (lf 66526963769431) (lf 16175177905)) (node (node (lf 56628003282983) (lf 15436144742) (lf 56628003282983) (lf 56628003282983)) (lf 96718788228420168508112928) (lf 68725718556749) (lf 2105473))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x263442a80a905aa034c04b8843147e16945178c9f08961c4c2a08a4f0bc2211641687e4908733644e58989010a21e4222800310862114430804f111b17e42a148798a82178c3da8a3a90ab24d46688969143607440f08a3719ae05d45198a1f122221e442a8a3e90f31a9c2b980950126024403980710b4a28bc64f844b0e26150452785e1105a1a84170878b0ac619241d0839b0df20fb41a886c505f12156525893519a2294c4b48a1b03a207840ef8a3719ae05d45198cd9142e0bec50f8573139626240428cdd12ba258c428885511ca2234170836d0742334c1cd8a2b06a202bc05a8a270342204c172804f07f20ffc43083bb043a2114082887d01c505d650b8a371436294c50f85730a72167c2ce8a2f147e33744ae896310a22154472892d111a05d4652484d8e2a1f3a0bac03b05f6287c4e58989010a0b941928a2b0342204c083810501520264170836d07f20ffc0ba82a501c621f44408845109a21e443880bd00de054428d867c99bb0bec3d388130f2628ac1928a2299af25a450d8cd114a6078450f896d126a07445258cd714ae1c5466e859d147e20343e7836d05b5337651982db193e0db451787d50b4a17dc51f4cd799a2294c488857319ae285c2d685a3145e28cc2258cdd0152151266ec091011e04740768ca499af25a450d8cd114a6078450f891103a215cc66b859d147e0b6c66d8cd386da0e846698a2a99af078450f81d114660b6c1b683a11456335c66dc0a905bd336638b844d0d51335e2b98cd3147e16945178cd588961512669c3230342204c3d3895d12c6214442a88e5111a0ffc10e810699a324d45258cd10d52331e389871514ae331c5274cd19986333e51b8ccd949e332e3cd8cc98daa291a663c095012601d403988270f161ec436a8770998716ac2d08a2f089628ca4b4ccc3149d229e00188a7108f25a4423419f833e21be437806e9987330c36c8a46998b097c12d83fe9987293c3778cbc992b024c0488315060632545154cc181660b2a65fc0b70a8932f63c78a5299770dbc1fc4cb9862a0dbc1644cb7902e293a65ac6d9149d32ce3c58a4e99631e3c52d8a4f148e1d5c3c54caf90c2013a634c78f18d132b60f08bc099570f5c6524ca98fa2329e4b88851118e0b2a652c7931445328e1058c76994302dc2a14c9f88961aa264eca5319371e3452d8821149d32663c88a52975b21145d64c978f2228da64acc8f1445324e4b18be30a8532463c68a5a991f0f5c2124c8d870a203c3e84c8b8f1e291a644c0b70595321e38a8c8588961aa4641cbdf0a81320611e82410ba61744095812f096e12c45d54c7f83c231ec63ecbd30d5531ee05b81e1062e0b32481c96712050ebe21a84e108cd0eb61d7805d075931e60e482ed05bd2f9e1d28be698ef0cb41784c75836a186434f4c7389de018c30c873c98e313ac2304c6f96ae169c59c4c6d89d6119a635c091012a28dc51f85a70d4531a65278757148d319e18b803b020d31965a285a11665318e3d887b5171218c45a8449d8ad612742b84c6187b21d7c3fe4c5f8b7e1a8a62ec3a105b9301660282cc98b7168c2b64c598c8e1a6a47ec95711f9315e0fc86ca98ab11ac3654c5198a21e9a629c9b90e2a26c2628cbd712b5313e0fc82f4989b24e442988c90599312e1a187ae98930ce46064c03804200746014c47871e0b6a622c37b06bd310e488896f12553106219848a8e571cac0314c3f92ca088c45ac857116922be4af88ae987b063c14d83ec987730d43e84c3997c22f0260cc72f183130de1eb8bf2986b2e744634c33973a244a618c3cb05e530be60d88ac985b0dec4684be584162f92615c29b010530a6428892c984f0cac3d74c25918a238a611c33d0f5d23164b788c4984318fc2b54c1f88d6125260ec8f9183725bc49a4c198e62018a60bc963182b24c44464c1390a22572448c9671121304625d8438981f0e841928420981b0aec2124c0b88be018a604c32b05e5301e1ba87d0980b232411188b190a622c239ac73500c5300e2fb85489803072c1274bff890a15c25fec95b17f725bc4b64bf98b421eba5fbc33107ae0bca5fac20b05e92fb62d38bec97e70c941794bf1865a0f5c17b4bef8b3a2fb6324856a97d719542b84be98b3a15aa466c85711992f9e1d1806297cb0c9c17a4be390aa245a5f0c54517bf24e44ab891497bb0b3448b8bdb9262232a5ecc8f917af25bc4884bd58d5a2f4e5d888c892f325ec4bc4bd18ca615c2468c5e70fa122a64ac88a890b321644684bcf864a0bd25e6c01f003a0b325e5c3310f5d2f2623f8bc691ff215447f48f792b223da5e3c59f0ad92f1619582f497870dec1644bc188961ab25dfc81d0b821eba5dec0c70aad2eee1ce8062977316842b54bb78a262eda4a1c97b12852ede14f8082976b0e1440287ce976729bc05b8aac9283255c4a04ba39746000a5d8c85312712ebe42789110a852ea600181e3175121be4378863809e21264248862975b210c0014bab80062ea6027884312ce21825d3c47f0ad12e962258b10974701bc423896910dd2e86437806e973f04a405480a6973b21444b84b9b81da15b25ccc0cd0ab12e5e18a8abe972b2afc5c9c31f15012e465c88b370b2a2c325c8c57f0b062c425c7c30306122a8a5c6cb8d171e2c842bf8b24971f162c2bc8b36971b2cbc5a0857516bd) (ReplayFast.packedGroup 6 0x3a41794d438f761f0c5784d4196aa1ef45704d3f95d20dd45804d3d90222f6a69dc79d153d34e63ce8a80922325bc4888540985700dc6154d3183c216246984d37804a00a42ac4d358b121aba699c1e11a63112c68a4d2f8f3a2d92696c9170a8134ae5b2879d159534a62d085569a4f139c3c54d2183c234846614d25831615c2617cc2f044521b64b3886c9a4707843548d2197a60b2268fc435098934762d08d1b8f362ce268cc0250052156a4a8c96712a1327666e8c9d14a5345e36b8a4e9a2b15045ef86ac9a131c543e64cf198661502489c95f12253376666805498d72e74355493792be24da02ac6910f6a0152444c95f1111015664e8a530d2232c452b80550ffe31ac4018cf09397207c3d740558d2201544e58cf0939b20d46114055993a294c65880550cd620646354055946e327452986911962014402a85e10c5216845dc856901de33744e68cf18f76296a4e6ca570fce16846788a17147e28ac0d0807300e2273403a8d091a2a1ebc41f86ef0dda122c00a821705e21f0c1f64d1580a226344e6807506560cd450f80d114362f6c2ac8971087631044af86e7126e213c5214d098fce28ac0398071131a2734242801704221f0c51383ed180e0dd41de82f112da0bec4b78d0899bb16841988cdd0f5d23ee4af88fa993b32746484d138b3e2e9a669ca3f0c0628ca64ec7bb0d2124fe0768a228d2324fc5298cd30d21322e6458a52927f1a446688a4f0daa24fa348ccb1012a1a44048805100aa18943518819193934462cd8cb29a17304c3d34ce5980e32ce5fe87a698d3166c3d34bdb870a1f4240cc833149d1fee41486a28fbb206435146919962014402a8d0b0cd61a443fd8a3718d6167452986270fba31a46484917922e2f6c16547dd812a024c3ee8cb28ff73394685805500a21e4452985b30ff521c6438806e9a1f1d5c686c3d70ff9342e02880550c4218946698a530b4228dc3d88ce490a30684409867910a21e9a497c931125d342647183f89a0f206c5274d058f26294a658ccb1149d340e048808f068616ec6744d0185c207443554cff903e024c04883d719fb0cc42124ccb86f61f42658ccb1146e1e446658a5299f7074466b475194961d443c54cf992ee23341644ce9819a049a658cce9196133de45a822699eb0e14679c6790fa22fec4954cf18122023c0768cef866e0492676c0a9199133ae0768c5a99d3014402a86490ca61ec43124ce7812602443c98813144628ac1eb8422999f1e745114cc988761562661c1e10d5532c652d8c97992e293a64cc5af1895325e3c687951992294a614c58d12bb068433c493f8f2a291a467c95f119d24e64af893e926b07841648bd3178123a6076832f0249214e076812490a330a44ae484f83c21ab2330c6610f76199a3fdc7b10c4d1abe22585408cff05d42b980a90cfe285c3578a33109e170c3fd484f82ea19fc50b86af146602a42b98c99146e16b43fdca2f089630e2357c5bb0b46325c529467f815205d42b987fb0cfe214452b884f14a605d46678ce7147e15cc2d08cc314661abc2fb8938909f295c02a80530d4e1cf404a8093109e1ffc4008cb0909f324404980910d5624d4427895b0f4e1e4c17d8321144628ac1eb841c90a31ec42b98175015219fc52d88e9147e1ed451d88511466339451b85a110a533963cb8a5a998f084436548518bc6150c428891492732f7c2a448e994b602a467388528cff292c38a8a57149e1ec452d867f104e214e3c68a528cff1fec3898a4b0e2a295c52787b101f60254049807500e60154028898d0f161f943b887b50a9a1b5c36a86c30c42034c2e4867f014215c23fdca4b0ff61c5452b88e919a6294a3fdc8e914a60db405481750ff6287c18d8c7d05a1214642989390d551fee1b682d50d5624dc428897119a61fec52b85e10fa923a605481750ae6333451b85a1198628cc6728cc71495215e42b88e899cf15cc2de85b3145e28cc2258ce597c21aba671cc330fa9337641a8a4e90f31b54527417590f2294c0e88a4b012602440ba8a2b19ba287c0f08a1b068e1ea436e8425148e1e543ce8a5b07ae288a66ec33d19ba28dc2d385a1198628fc16d8a3306da0e8452b87150bee33863548cdf8faa2e765ce893699bb024c048879f0f2e288c52d83d7103e10920bac175149d335e19582da82eb21e45298175109e221c0e88573199628dc2d385ab0b5e28fc5178a1703421bbc3d68a1b03c200ec18e8a1f19b6041a4e5c799144521e60ba884f12b607442b988791456334c52b880f13961e9a669c78d19a31ec452d49cb8f26288c3c78a4705f60c7c50d8093011e082c11b4969864a109a43cc1d1012602443c88a3710f2286c0f08a1f0f1a1e4c52d8a2307ae30dc192842501da1ffc50b83230f4d21e6049808f0f1e1e4c5238a2304160cb411b417599a2294c3c881748437086c1fb486188921aa2237c43f08de125242ac7b50cd11fee3538a4b012a024c048805500a6295c39e884d0ffe20344078801147e28ac52d8a4f0d4210943fd878a9087203c426417592d2286c6688a5303c2287c51b8cd702ea0ca46524175946e335c6688a5312d2286c0f0896d126a074452581751466210c52b8715193e28bc2d28a3f0bee20343e6484383a224d44b48a1b03c2077c0eb8cd1146e335c0ba8a33143e2444525857300a2)) (q (ReplayFast.packedGroup 6 0x21ba6e1c7af06620cdc532487783be0dc4153823d10ed37062dd8dbf866e1eba6dec12f175536ee2dd816e9b731b545c14db796ae2ce43168b48947728ec007800b001a22ea0b7c3490f5d050e450894319021c2a098c16f013a050c0984db5966636ce3cb8b209b632dbc3cb8b3890ef1c6443b45f58bea36be22685409b5b1ec45a14dab955618b45544da9964a2c8c3168b209b4f369c1868319153d369e53f8303150136961b789668c7736946d38b470c762cda6d3c6310c6a2cd26d2cb63168a18b45aa4c6398c62d7a6d1cb5f0bce2d426d0c65b0cba003a6cfc0cf073e0b726cecacf0e2a2b2a6cdc78d0f262b5a6ccc3230076089a6cbcb630bce2d526cac1830375364e395806308be1ae26c8c299053a073a6c7c20f0d953636288850d0871362e02d80570c4a34626c4c039006a15b26c3c7990f2a2b32509ca131aaf2dfc38a8b6e9a8b1e645684a138d522dba33fc67f1485283e38a86a894170dd44264a078d52237a501cb7b0e2a2da24ffcb790f3a2b5a331c027004a0b7a32fc66300fe197a4fdc18d01e927de4fb89fb0b2a166c53749fb9622166453349f796be29e42cb8b1a93bf114425449d593be2752019c08f006527ce4f98a81060e29724f9c31d060a29824f7cb570bce2d224efc9df166e161c53749eb93ce18942a949e78ab205942a949e381de0bca4efc57f0b3229aa4eec91d0afe255a4ecc8bb0bce24724bdc01112f527565af8b410b0229e24e8c05f0271271601c80370d9526ae52f8337153d26360f08bc2930f2b2c19b8a7092f7031c4b7c2df05ba09cc0f9496786220784164495f83420c741ff4959903a361a00bc9bf002d255e4d3895692a7268c4a94931933e24c2493c999124d24864e28920923b26bc48e491b9386246a483c9c9120d24164dd890491e3268447848ef932a23ba476c98f11d923ae4db88ea91bf26cc46f48db9322236a469c99b11a522ee4d588ba810726340414033804600ca021c0230085011601180448037021c00d403d810e00f200dc02b003500f6015803c8107261c041400f801e020a006c00d0105002e0058082802f281c00b495793de005a4a9c9eb002d24c64f18016924f277400b4921941e005a48ec9f7002d246e5058016920f284c00b49059406005a478c9e7002d23be4ec801691db274400b48eb93fe005a46fc9fb002d236e4ea801691a7277c00b48bb93e6005a03cc079002d01de03b8016807300e400b4037806e005a03dc07b002d00d601a8016809f237c027406f924e01ba433c95310cd212e4a9884a80072564001488192b2220242fc95910bd22964b388a490fb259c43e489392be224a439c95f10e522564b7889490eb25bc43a48b992de2472451c96f11a521ae4bd886a813f25ec04f48a192f6246a132c8eb04c905ee475817a82a723ac0a9489f91d6236a447c8eb111d137649884dc913b24c4490443192ae10c243bc95710ed1406483850089bb241426e443191e210c244ac8ed0861224e477843084cb22ec1324877917209920e3c8a3038d21d644f81c690e722840e3486b913a071a0bdc89502f5054e4498152813f21dc04f406f90ea01ba433c87300dd013e435804e90cb2194027484b90ce013a001c84b0005339e3ff8ce6992b00e46ab4c75865e3512630c82318c131c64188c7488ef0bec64a42ab81160aaa154c08b0551068e04481a2834b02240d240bb803a02ea05ec01d0179038e01680e2840700bc1014205805e0812227c03108ed00fe010844e8037006c01f403d803600f2290c08d0a41147e046851e988300e46204c6d805231c2246c02918d9122601c8488891700e424644658072122a023c02908c900ce01980468a6f025429b4531812a14c229ac0950a6914ce04a853281a3009406840d5804a0352069c02501a5035e01280d6857f024c15f42bd81260af2161c093058506e604881b8837f02440df40438066010a022c033008906ee04881ba976f00e45db40f3806a03ca07ac03501e903de01a80f6842b00dc10a40f9806a03e2230c02908c1036601280d88583024c16041f7804e07da0dec0910379085e01b821688cf00a423344638052118a234c02908d107ce01381f283eb009c0fa41f1804e07c26b4c0911ad1347e2708d1e9a83350c6a043af80520eba6c3c5a70f5d36160d0831307f1360e24386ca9b031a8434d81b70b9135fe0da84269293255c4a44d7d8082049a6bdc2c9118f257c463494592de25124b6c96d12b51c9e29686a08e4b1c9439380629af3121c28b486d90da01ba6bbc64d0ff935d62fe838d0fa135ce059838d059521a6027892710d135c62f38b229adf06d42114847908e000a424c04f109222fa479c95911e535b605482ca9ad7179c3e6496d92de25b43e74d6982fa05540dd4d67890215a239cc4c108711cae396872a8e6f1cdc030873891eb259c47a4d6584160bc26b1cd630f321e7c5a24d63958a1e5c56b4d618f221e4c5624d5f96f21e5c59d4d5d84220be26adc05f00ba1cea1f5c18b031e2ee21f4c3eb00fa0fa20a5c971125a17f43e8814b0cf13566081810103422a3c01d8b109aaf0f7c5db4d558c3a186c0314d538c2e18640314d5180be01841d54d4d866e03b46a681251a9f128c2b64d4d82ba06f40c1856a9a97063c1f64d498aea15026a3c2df05b6058c0694d4587aa) (q (ReplayFast.packedGroup 6 0x14004800711761f1c1e8899b1dae23b478a85731e253c5602b8029004a016c2ac87af0c4e102434f4f138b6604544d14ed786922efa2dfc007000a002420b88ef0b7e382e18182ff13863b8c4c845bf8cd61f1c09f87fd07a2266c00380050012105c477879313861eec45d8d8b134616fc2ba858d1c1516fe0048007000a3ac405b8ee51c15105e012802705be0b8420b84010ff9105e012802705be105c170413f8012001c0028f14810726640048007000a1ec43de87ed0f7624844cd88bb010626bc6c589a31dae157c3c989c31c16163407b88ef0602045605b8eb081ef00940138f1281071eec02b80050f7a04fc3fa87ed0f62020c1ed807f1332016c0d781911e2e03dc08a86270b6a34da08ac6a10d3e16fc08a85330ef2109278bc0050012001c3dd87b10fea1fb402b805b1e2e189c34f85a71e331e4c48d4f178b3a34da78ac823002d020e0418009000a001c3af80169e270cf416f40838106001c00480050eba005a149c293057d381e1dd8e069e2316b42b54f0f84120f4c17b4f0d8f1a2722785c79112353c263c889a69e0f1e3448d4f059de2255a781c75f0eba020a780c5a71dff20dc6114efd8f32272277dc057004a008c09381231df303ac0de467383c219cc1664ef78012001c00286ef109e236a77ac79511d53bce1a587ae9de300940118e329ddf1a843d4869c9c6338c41664edf802e1b8476f89b29ddb16cc69b4eeb824e048c0bf81bc9dd306846508c43988619e276cced911e13b9e0048007000a3b967728009000a001c3cd88ea9dcb1b5400b4ee38012001c0028ee18dde005a76fc009000e001437786ed11b624d44d04edd8012001c0028ed89db71e5c4e44ed98dda005a76bc9a71dab1e7c4cc4ed3823a3b460c181bc9d9f1e7c4d34ecd8b3a155a765c1e30d553b261a18ec7819a0b72762c05f00ba1cf2761c3a70752018a760c5e31bed3afe5eb85449d7b245c2a24ebb8af6328275cc55916653ade0f08e729d6b060c0dc44d189a200fa48eca3f001a002c48e4ba983b62ea21c5c38b0e421f3a759c32b05e13ab601888631d593ac61bd85ed1c353abe40f8dfc9d5b13f40bcc17917413aae05682ca9af70e141898d7a9817155c2ac816718152eee6cf8bba9d53003400780349d4f06dc0934c598a4e3162752c56d1d4714446204ea18b3616145a04e9f8b662f2a74ec77d0d493a6e0468087093228b274cc43b1cc93a5e29686a49d2b0ae42114e9381420342748c2b90f153a3e18d8a5c9d1b20dc5e54e8b84e20afa6fcc1b71bf13a2644f89769d0f04bc09580ba9bf30cbc6fc4e85836e1a7a644c31319113a0e0ae80d09d03126c21984629cff192c3238e009cfb00ac01789f91cf7078411147358122025402a86a08e671ccc39a4e799c2207845204e73926e1aaa658ccb11ce539de01280291346184c2ae4cb18122025465886a49ceb184c2ab48e9836e16a44744e738122025435142ab844e088c13f82aa9ce30c641888b04974f16945d34de3863a3912215c59708550a262fe837f0fa1052e496814b1bc632ba141c28305120892737c31d03420ff2736c5531cd710d427084629c7f0ef471f4e699c72332a733c83517093996054855a9cc7167c2a94e618b46155a72fc6b90dce118272ecc351995396e18b8c889cb311742ac4e5798821562262cbb91a5202842624e0986263822677c0ed0b5e33ba72ac31719820ddc43144c58b4234a42a98e4901a210cc2ef805f0f7e142c2624e518bd23942729c3bd1b0b0dbc6c24e518256174a44dc03b092919ee0d188671135135633d84d50cf1393e10986ca9c9b036c0814e4b9bd629ca106c20d05e139260ab80a301a1391e45188e2885700ec24b842b093133061bc8cc084b30df43e7825906b939161de8e409c8710f42a04e4186ea38fe0d083f89b87287c005800f001a23ba6b8c5f71ae124962b98dc28c03180442589249c7b003446d4e3b801a246a71cc975125e19e26f1c5fb1bc538de3768b2c9c6b146c33d4e3381da048a718c8cb182a040a717c2c906ee38b60ea8baa9c5711642a94e299ada155a713c0b10a85387e4368e1f1741389605a81069c47068452f4e218896125270fccaf0882211a04ec09d01c5217e3768b828ce7232c60a8be3119223f405b858d0076112c3578c670ce6126200dc0b9016232bc4328bad10be07f400d82229c3b118435c4e0986de382270dc9170a8538662d78dbe9c2b03b470a4e179c2608442b886511c0138562d6847f0ad9384e10884871c013846043808b044d110622085409c1f2cf46fe8a749c1b112c2a44e0b934e263c6fec3491bf9382605b8d85184b30941654e0786de06641fc4e0586f2380e05c82ca9c03003c00580369bff00ec24c4dfd8b5e1eba6fdc6d516b92f7605b8bdd1bed37e607681209bef16346504df58e1a0d642ea4df390e22204071442b8856113a6f8c0ed179137be52289fd10dd33b660d88c50d5a33b41664ded8b4637ae076856a9bd307fc0fe8ba29bcf14643c54de583a232e22f2c5e51bc7147433b4de1865e377e07682f286ef0ddc6eec1dd0591376e1138225038608126eccb4f0c622d726ebc8d5123e32041ae4dd58bc6150a6e9c4751631374642b89829b9f1b845c24dcd8dc22cfa6e5c79f15a137263668b849b8f116421c4dc58a0a14c21e3c3c7078a) (ReplayFast.packedGroup 6 0xb7c4ca4019858200240038005082e246c3d3896111fa22c44ad88c517ae306c76a89b313b2268c4cf8985003226fc00d89910de21b644d088eb08961aa45e0826103b63afc05880b70172217426b84db088212645d6885b007921764c589850032218c657885d175a00f478ec4710929006e76a89b30012001c00281e11e3a23c436b88eb0d5a11342228ed5136607844c5898500320b341c080b700353c7676a8cad1365105e76a89b313b2268c0048007000a198c4778417135e3c7449088290f5e17042de88ed134202dc2258545122a2ec47a54f1d8582267c4ec89a3000e0014004866311de0e1476f4417800e0014004866311de3b544d989d9134619ac78e89c9082e263c7708f490b86269c4d0844b0f6224842fb8d49122625c47a144179e3a272400380050012198c47789d91346267c1608f2d082d3c7600380050012198c477805b13b2268c4cf8f4512423cf44768f4d05e60ed40028009000e382478e4f4d834202dc1608009000e001406d8101111223947298f1c9e973bdc00b4f4980ae00940118eea9e8b001c00280090cc623bc4ec89a3133e0b043cb89571dc23cb44764ee781b60ed417949d993b23c8c77389a69e87332c4694e778b6620743d749d9805200944ec8e771e1316742ac4e77801200140038d199e12246a4ecc009000a001c4ec891a991b342c47249d9800a002400386631e8626bc476899f03423d1c4b1892f13b2248473b8d191176178433c86311e4d27664ad8bfb000e001400488ef133e3d144ec8c8c9e8f0b043d34f45870a3b544d98009000e00144ad8bfb109a1efc4824f439e86168c7844f4380b63bc47844f418b7634da792cf4111d53b961eb8eda9dc33c9402d42c185f6002400380050582270c33188ef1dca23b418b8ee113213b9677289c90582270c17d8f3d80b6002400380050f2e255c792c5af1de13b96003800500120bec16089c30cc623bc772899f06220c4c4c8898f0dba23ac7a0805b00ae009401183e51e4a0bbc08e8f3d02453c9602c8023004e08dc3778f249e83016c17980ed1e753b9617d82c11386016c0048007000a0f5c1798f4101da3b944d34f4180b60bec1eb82f105e6207c00380050012198c477805711da0c5c4c8822d084a05fc07a895903753cfe22585f70a813cf62e081bc9e771e6c4d342c185f6016c02c8023004e1e3c4db8f3b1e7a2644105823705221b6479c82c09e7b3cec02d8009000e001418f8f3512613cee02d878f136e0bec0048007000a359417988db0646263c3c880ed12ad3ce602d878f0f1a26dc4e48f3787ae359279ac3d71e193ca636582ef0ae13c9614882c09e3302dc66a4f13865e03b46184c2181da16a46104efd83721a8a77dc29b042d3b5676a89c30dc226fa76ac009000e00143c78f129d4f2fec47149dd842e0be24ccc5730012001c00289a713ba161c753898e89ef13dc290451f8cfa13e428f4083887a2eaa02dc9991dfa016c4ca8025004e0b84041805900ae1ec43de83b09d9f178434d4ddd8bda1f4266ac5ed0a85016e4cc805b1d9d0e061c08ddc919f0e04164821b84b60fda02dccd5131e26640048007000a233c0418cd5131e016c10d80eb00ae0094011811f1da215aa10dc9991dfa1ec4041805b00ae06f466a898f13320024003800512423cdc10d88cf8b5e3c62173c86310fd086e041805b19aa263c4cc80250046002400380051df6047c06d8f190106267c1c2805b135e204466a898f1332002400380051e460d2c4d188db0bee34f417e897112ee231c46788570592086c173405b80ae3ca479289c9000a00240038ed512ae192466a898f0b52266402d8f350f26270c791881d0f762efc31381110d3d3cde041899f133200240038005076e234e3de88d29e6b33544c780050012001c76a89571e4a27243248f338b5215aa798c5e10d3d38b60ee8e2c9c070e0c7014cbb85fa0edc65d4f2f937e1bc44784f2b82fe03e266ac9990012001c0028cd51e31070e0e18baa99ab2664041899f05fa0024003800519aa26bc79489211e5a3cac4a94f2d870a02dc2fb858d1c353cae4cc8f231d9d3ca67928f278f622722792c79913313c8e2d08d3699ab266466a8ece9e3f1bbc1a64917816e15ec48b8ca099ab169c69b89a3016e03ec4cc8083133e0bf41628f1f059633544d98f23103a3bf2791c7af0dd20d3278fc009000e00141c2836f1e3a248266ac5a71a6e268c05b82c50012001c0028cd51e3e248266ac8cb17c603ec04188290f5e0d3437989a10b223352790c009000e00147068edd11e138362c88e0c9e3f020c4cf838513320bf476fc009000e001476f4f1d8f6e234a041c99901063bf278dc1e118fa0b32339c0b70ce5382e2e08e0a994f329c3e74f17842a1b2a503c9b30012001c00289bb0e2a281a78ac74710d93c4e4db86cd002d3a9e1a285be9cef00a4012860d0ab5382e1a485be9b170024003800512a616cc73b45bf804a008c753413f8b823a9a07bc2df08020b82041c005000e00243d8899901063c640028007001203dc3de88ef13361eec705813f0c923b3a09fc0050012001c07b88ef12420dec6c58edf1345020e04189990012001c002813f082f1ec4490413f800e0014004841711de16fc4d7813f06060c044e18ed7131d04fe2df89af027e1ff400380050012105c47787bb1e32)))) (q (q (ReplayFast.packedGroup 6 0x248440688111006270c49889c906620f5c3318ee10b7e06ec21087bd076511060028009000e255c01189af003211044cf880b1e4d11060028009000e255c01189af0032110448d88071e4d110600380050012255c4df8023004e016c791833113461bb44c589a0804700240038005002e016c0048007000a008c498844113220cb43778f39123516fe02d83d50a7703c417944418012001400382190882246c786800700120014011893100321ffc02d864907ae14ec68c8f030ff914ee0038009000a008c49880190ffe016c3248d0e88830024002800700b6008c49880270dda0cc44c2402380b600643ff8ed51366002400380050046248440789c31e46169c37689a3184e268447783850dde236c012c3111269008e02d80190ffe3b544d98009000e001401188ed0f62272440489c30b4e1bb46c58c2713421ebc477844b05f60cd405b8ef711b60784626402380b6006401280230012001c00280ed0b52048c19b891b10123c9a013c01900b6002400380050ae6009c4c7853b123611044ab8ef1065e267c40788091e4e2482220c009000e001429d891b0af2110229dc027131e016c0048007000a0cdc7a08e5d1345009e0048007000a009c4d185910b2623c4014cedd1385006602d8009000e001400c85730052265429d832b0652246c47685931a6e254a29dc85b005300642b98009000e001401482fb0a76270c4cc898f1e82268c4828ed911e226bc2df899f0622234a4ccc999134e14ec4e1805b0012001c00283130af616044988953135e26de41b8e9e933314ec4e182fb0012001c0028f231dc2268c4768905062e23c4469c6f3132114ee17d857300b600940118009000e001418a8319063624c44c8898f1c662662014c0190ae6016c014802500460024003800511a614ec48d858f0b26162c2bc88f1131e26bc4ab80ed023e27644db847f0ade1a3425449d98012001c00289d90a77234c00c805b0012001c002853b13220cd44828f2e9db3016c0048007000a16342ba898f12ae0cdc770453b91a600640048007000a14ec72eced9120b15cc02d8009000e00142c885771e0a263a29dced513660784469801900b600240038005066e23b405b8c4d0d5a14ec16688cb17c63c82469c019000a00240038441804e254a160ce5d1785009e2b98d368033016c0048007000a0064013898f066e246c78680050012001c76a89b300b60064013898f065223bc19988db03c20cbc4cf833712360b043d3895b118a32e446940278032016c22089950012001c002832b12363c343d88441132a00940138f0712093cf64858f3b807637fc27b8494920b002400380051242006402d8441132a0c944cf82c10656246c76a89b30f4e256c5fd8843120a016402b8025004e0b843e083b091771c841c387ce888303ec45d84409e6b061407a48bb803222ec4db82c507e226fc772c6d90daa0d4a220c2c10012001c002801900b624c4198891b065a236c3d3895b18363b942208f0c9dcb3b5466189b29d7f1e9c4ad88c518f52f862258be1195922ee0048007000a016c00c88bb066a276245dc8bb1e7505ee09683bb02f5281e15381df043d266e23a844b113522ee45d87c300b60024003800511b600645038ebf133e266c76a89b305823cf477248bb8012001c00288db1176266c79a8f3d8f2a11044e44f1d80763c7279aced513663afc4cf80190582016c0048007000a3b945034f0786da0b8277ac19b016a054a772c36f1a41281e77a899491770014004800711760064160805b1e0e23bc50388cb118a2f8c4ad87a713860cdc79188ed134602dc66a8ee49e0f001400480070032016c77ac32b13b1281e0048007000a236c75f899f00320b0476a89b300b6078450383371e4623b44d180b705a20e14772c7b712413afe00c805b0012001c002833113b1346602d800700fa03c44ee4a078012001c00289d98f1e246a4ddc0f105f1110676a89b30012001c00287b90f6226ec38a892080330b0476a89b30012001c002801913b2281c4e4844111b63b7448d8f4712b623143de86631336263447744418012001400384410031281e0048007000a005c00c8009000e00143768f0693b30024003800512421ec44e48007000a002400c89d913861b6c77a49d98f623c32220c6f1002d006676a89b3134200644d1844b05820024003800513b2246c3d3895b18361e344e487b10f72281c490401985820024003800513b2246c3d3895b118a006402d8d191e6a34dc2ce8009000a001c22086631236016c02b82f301e206ec786805b05e2001c002800911de3b544d9805900ae1ef43d88ebf13351106220805a9a330024003800513b2346275fc9210766263420e822d132127664d0801900b600240038005130a262c4a98f231e8234dc4d387a91dc627646278ee505e5313e02d8059000e001407a82ef00fa05fc10b84250daa0afa4ecc05b000a0bc417a83d501e9262e4d78ed51366001c00280090cc623bc225898b12762f8c2a085e30bee22ec3da892093173b544d9844b0012001c0028f4a930b3b544d98007000a002433188ef1342016c705883711da3a7c4d1844b016e2f840048005000e198c477805b106e3a7c4d18ed51366112c7a5485d82fe109242dc663132911062d18ef0882f10fc356403d81b6313a00dc1a10201006601380250032) (ReplayFast.packedGroup 6 0x28fc406893f0f4d021639a8a3f0b2a0214517493f80aa285c19f8735147e20343a8895b08ef2fec047c055142e1cd451f87cf0f9a0db42fb8ec71465014639a8a3f14ae20343a88c9714b601cc03880751b8611dc0288a2b070a25b439a8a3f101a205c50d8055142e1e9c3c885730f2628dc49f808e902f0e1475b805392e21f3a028cc9714b6015450b8051065e3292028c0930122014c0288c7d084d19d610382f0810b0cfc39a8a3f012215cc2c58d7d019a28ca02ac055192e296c39a8a3f010a291c33f8a570f1e294c4088ccf1455015633a867f14ae1d4439a8a3f00aa2ec44b98c9714b601cc03880750f9a179c3dd8a3a8ea3325c52d8751149d015664b8a5b0f720152140c3f907fe0a04154409587f20ffc4318281117e0aa202ac095010a291c3cd80548ceb293c0428a47192e296c40d8cbc812b19fc52b8a4b0e2a1a9c33a86a90876025233ac6750cff325c66846759466293c64b8a5b14ae19d440d87510dda362c3544675810a322a0bac01102e902160428d17145d05d60e485be810b021452740958aa619fc2ad4085810a1b6450d4085812a1ffc64b8a5b0daa294c4118a2b064231a44b18c1512c222c44ad8bfb17ae1cd451f81a1102e295c2cb86750076281c0828107044602640f08175010a34244c4c7b91495021639a8a3f010a26242fd85fd10f3212c43d80bc82eb1cd451f85971e7d025636a8a530e6a28fc2cb86750db2286c191803b10f2024c04a8c9714b61d5c3c587130d561aa464f843b02ea28ca43ccc9714b61cd451f893d176222d44b082230f4e0784409880d19ce287c51583a114ad05d664e8c9714b6154c3dc81748ceb19d45118a4f0daa341233ac67510f2294a33acc9714b63b6451583d71a2e28bc65a803b1d521cd451f859703f20be406d8a27110e23e44ad81050f4e19d452784970eae3152513ccb500ea01cc0388ed9145607e464b8a5b07ae0bc41928dc31d52231476d8a27192e1ef452d4edb992e296c4c68ed49db3345c5178cb50076325c52d8ea90e6a28fc2cb81f90342204c634896312ca305442b810501b60be41da83e107f2289c1ba8ed58f62295a761c3d718ed32d665a8a1a9d530bec191832114363cdc5154e9f9b76308c0684e35802603426f8c735147e162c2cc85951466285c6f88a2e8c6f18dc71a4e7f8bc61aba72ec5a119d938ce1898f2c9c2f1c5442686ab06da074416d4e13839207ca705c43708c9212642482a8999b004409c4cb18bfe111c2a047359962294c3c887349963333439a4819816e0b4239aca370e6a294c40c8cb0993730cc66a4c9183a2088a39acc9b0e6a3242700c3750f9d0e1e1c383f699a70b7c05085be8d230be4117c22f05e515fe34880550afe15e46694d938e2a1aaa6c5c44b145d36262f687cc9aab031c2ad4d539d4e0fe26a3c5f71a6f16246424751812a024c38987150ea134665d889730f99343e054810699ff0bfc6904cb18b4e32c239aca370c921cd2667ccff199d31f621283d10765023e048808f00e601c403a8125023e0cfc0548dc3070a329a600c0cd0aad0a361e5832500ba31f40ab815d06d610743e0828d18020b6a63ec32505b931ce1ba8abc98af078463e8da4989f1e545784c4d85ea3bec1794c198026034a5f3c2df05b6058c5f34c0b872e0e6402d4be784ee016a5ddc29f07de01fc3b74ba98b42154a4ecc4ef02ce016a4e4c5df0f8605f40aa8138938b1d6432385168d6f1f942ad86b705c1270e11f870e937f14bc2d8869a90c31c7c43041a7906a26fc21081a700b526fe41a89b38572107a493ca23001a002c0078926935f269c58388091715269e400880f16110086010801f0d61253e027894f0e45268e39f8c5691db285c006800f001623b24d0c16301a1267e3cf879d167526662538c6c800b00145dd4995800a3b0a4c8c0051cfd263e0028ea88e670014399498b800a302a4c2c0051c2524860028e00920b001470b48ef800a364a03cc00500f101de0028076806b001401a407b800a01ea01bc005006d236e0028d888073001401c48d3800a271242dc0051aa91cae002872a8e4b00146a94663800a1c922dfc0051a8d11160028c7282f3001460c4063800a2f9a02dc00500c50166276846280af056409c402787421024013402982c206ea013c15d05b9008e27c8178803311342228ba88013077c0eb8baa800f0cb41e58d64800b008c76d87b1000e001400480191242015c4cf880f138620444d780291342009c7768952804f0024003800500b600644908057133e203c4e18059066a236c19588ef066e23b40138ed51366110605b8be08053006400280070012248402b899f101e00a202cc019000a001c004892100ae267c40789c3137e198c477805906221bbc4c84059800e001400480191242015c4cf880f1386198c4778811135e20144e483851cee3b7c4d14057800a001c0048921004e00643ff8ed51366016c02b89c91002200c4e189bf135e3a7c1988ee31c16268c33188db11da23bc05b8be10dda23c202bc009000e001400b8057135e016c1eb8005000e00240118f0b0046157c00c87ff00b60cc470586ef05e2313c179405780b60f5c002800700122484011855f00321ffc40689c3137e0cc437782f105e61b547928c4e804700643ff805b00b2015c0048007000a255c01189af0882)) (q (ReplayFast.packedGroup 6 0x2ccc2b985a90c56063c5b18a2f120a36345aa843b0bc61504487891511422ec42e98e51025e2e143668b6f08d21ab42668008826f0ca43c7878d0f221ef45a28b791bbe1cd40768213041608441e583df145e24144c28f6b16122d5462d8b33026e241c2b685710ae616a46c68b630876204c2f18c510a8104de39a83291bbe0f7c10989850796082c07680c11c2a15b42b880a7006616a409b8ed29ed70bec5a28a9d1bbe0c7c1e58b089ed30a3c15f4f158e923c527b3c32f18613d961cf839d00b53d8e6948ba902c613b402d4f618196016a798c1931e613d7e2d085689ebb1e3c3c98acc861f0c3c532830914c10c3e190830f157d3ad63528eb50d353d6e4088c2c9eb31ef45734f5784163b0a7a9c2fb1ea21d4417887b907ae2bdc7a98b411eab1b5459f4f5385f60c5418f8aa9151607940e782db04d609427a8c3e31e9f084c1784f4d97f6301a7a5cbfb11a13d260f282da9e8f09340064f4596761e545a247858422081c37d43938f0a1a7a1c8c3930722016a7a1c4b110dd3d064108b369e7f1d5c59f4f3990422cfa79bc3cb05e13cd63cd8ade9e5f1e5c59e421b84be086a0d3c2fb05be369a028c051034d276602889d897cf01445f3499580a226524c8c0511321263e028898e8e670144399498b80a2262a4c2c05113092416028890491df0144477400d80a20032005c0510015003e028800e9b4301446d04d4d80a2353242dc05110b51cae028872a992b014464a472580a21c92331c0510cc51116028844482f301440bc406380a2018a021c051008501160288044976f01445db405b80a2016a429c2c9059a1ab40a784d910c9183e19988528c170144307860b00b53cb62d185589e4f057c7634005819a00126f4c78f0f222ddc6f48b429e4b1ec4791c7b516a908163c7879304093c8605080f5006a15a421c854f08d2017c0694f0f80a208dc36f80449e1b0ccc6ef4eab86263aaa785c27505c138ee028800f1c753c1e2888515198d3c160288f050cba196c0054f0580a2197432d800d1b42246a781cac904022d6277bc69f0d46139c2994c0b80a2302a002c0511d8e0b7c0028ef184e6059c1d84eed84ee09d41714ee994b63a9c7004ee38bee3422770c78d153a1eec5468cb31bb93b7e2b485710b5a03ca71ec051001e38f276ecb81101a2d7276dc80f16053b6605080f2985f30bc3564ed588e6146c24b4ecb8aae156c2d884629d530144308861500b5394e0088bc5065602844b744c3935e2e1a21bc50b086e130a722c0ef05f1390603e8081091238fe00980f4999f061466747818d3e1e0434e49c5890e149c4e24e0b82ba06e26f8c47b0ad137be0db86a29bd3121c7944de38d0a108a6c5c2b9084d35f6299869a9a47340c55d4d17841231da683c911125534162d385689a071e545584cf98a2228ba673c21306620bc266ecc1b17ae1aa43e4854099a315dc6424ccf814a04e265ec307076e295a65bc0510016263a428cb29156221445ac45359ae22c942f68b4689bf140c26f8534996b03ac2b54cab8b1a3ba2652c20905e1006e05b8313003506fe0de81bf02ba01040914c9d86de2bba64bc79d15a1322e14e892098fb03c42b5492180a22482428ca731c662bfa339c3170ce51dae2cc88508ed31c6476546238ed202043b5461f8c3e017c3114009803e002200cc01f003100be0178de8933715ec4cd4c559016378a615c80b1c7d296e4088e4494af2044720467b811219ea529c9b51bdd2146190885087030c441c04a4f9016394a011c08d0045292e4028bda948f0cb478744d18b3a39d20b9c42d09a102760b9809c9487142c7054a3f80a20034005800f11d524c6028800d0016003c4984a3b814a3cd2469c0510016003c00688d2946f063417c4a339532082c5ba4a2f80a230aa490c00d124128ae3cb8b42944f25c45ed4a23911e246250fc32507ae0bc250dc36d01520b7250bc01103d216fa028c0511486293c50b86e114a500f644488af020a00f41114a17949e0144521878f0d9a291a0cfc199033d262601d831d044d1d461f082f08e6b03b419482f48cff0044068457f8b7e334c0088c4c88ef0dec653425d819a0cfc16f4093870a33e2042c37b0f9d01d612f825d043d01ce0548071982a041a02ac81f1b75014664b8a5b00a2341c042805100aa285c39a8a3f00e601c403a867f14ae024c6e18a4f0dde1bb450d8a2f198624ec5f184770ae616ec79f8a3288ef0144527867f0dda28bc52b80850e6a28fc23b8d47146511de042807500e601c40498dc3149e01443778a1b198624f446681e119ba155c3d780a905f60b32049c67f14ae02140288055142e1cd451f8d03189628cc2b985c30bee32145174085992e296c04287511da9024617f8d22810b014464b8d0714b5014664b8a5b00a232dc042408f839607ca042cc9714b6295c52780850e2a2622042cc9714b601444118a2b0ffe294c02a8a170f261e3c3c88a23148e28dc6f886d914360c7c40b87a7143e256c194847680a3294c02a8a17192e296c04980910cfe295c0288085067632ac212408580aa285c2bf8735147e20343a88a2b010a286c18f87a712b61e4c5fd8a230652023a2bfc735147e15cc2c5857f180228ca042c055142e0cfc04283091446015450b878f0f22291c51b896d841624fe07682f4810b015450b80850e6a) (q (ReplayFast.packedGroup 6 0x29cc08e80ef07c6263c685c65b0f1e0f5c57f881306420f8457383b50f621fdc3dd8d0b1bd133961ba8ce514ad342e1ba8a57169633967a588e29927047407780e50c921e1c41084f70f7a1ff41f183d705d6263c2938c930f62339416e82730762057c0b386a099cb382c35186a10b3a05940694c9399a60b7c2ce80cf1df913de3af875d131d126624a84f709311e1e3c781c716e511f61938ca4838f047407780db01ca1e8460881c70d961594242848708fe159c01a8cb70f7a3d441f182fb064e0c943fe87b108fa07a436681cf108209143c382e11926059475480d2992717140698c3f80b6117c2a945c580be05742e247878762017c0af81670b8b14cc34e447d8ffe1ee43dd87b10f421bf43c38821054227dc12281cb0f4e11f44ad896301522fec60a82e106da0ec40b38557187e324c2e2803b020a33945b081a1160d339629a87d099272a247708a9a987f2c4c58e8b1710862bca0e3cc11023a03bc06d80e503f20bb41778213041608444c78985006a196c3d887bb0f721ff42b48573038e25bc054847d1a26305e2df864381a601740f9447d8ffe1e8437e8821104611f42e2832309421e9c5898b1d161e2c5c588895b0e2a2fec6b545c594e229ec5368a7514ca29bc38a831f196635aa250c32300761e9c60b810288fb29745488a95151e2a6c5468a850e2a35ac1908d590477223c4bb41c78cb615a43d086d10d9a2c640e38a970b3a16fc0e885730ffe06c453b41c79082172c6cf8dc708b212ec7b9805a83630c8c01d8c3f0f4d0476072879114d608ec57b811d01ea0284009878f1676304423e82ed0f622d0c0e38b370c9a171440783210f221e3c59d87bd0d962b7c24484a10936301c2ac81b08b8b190c59a864d0bc217b459085570b62122436541c78c561dac2f381c688fb18ac7a88cb70c9a195c15fcb37166a1dac2f38dac8477047407280f501421e443c78b3b14d61e841eb8ca3064a31745458f5116860c8c65b864d0cae275459b8b351da6179c3d3895b17f61f441b682dc83a709bc15f411d8f221e3c59d8c11023a2bdc1eb81d284531b6459f411d8f22047458687910f1e3dac59d41b1964225c42c98d0a826f1414244411d8f221e3c59d80e50f722cf45358c11099e0c846348963182a256c5fd8c1b023a1e84750832101b60c9c1758a8b0ffa00ec0828b3f03423d0208ecdad1c2e042e59c86cd167d03963c887a1065204dc0d880e50452047407480ed18223d444c7810b00f6084417886cb07ae11f4282851115ee2c347a9823b09062ce426785c516423b1c3dc82df04e607943d887f1057a0ec437e8ec50f151f762da8ea90aad17162c787a712b6306c5e081d105bd133e4078dac890707a416f423b8f222b7c05480cd021e0424590858f04761a8c3ee869d0ffe2d0c2f08ce484771e4464981c78f762cd2085c11d01d2039419481b104523d444c78c110f2204dc0768adf01f610a424185c50d9602a406480cd021e042c0fc82ef04162a2c0e38af7063e08ec326865719262cd211dc79115160c7c24187a10f762cd46498f6f1ee23dd20e3c79107e2071c0e9c7fd10462cfa0e3c791164213cc4f68a35134a1e84315864d0cae2cdc5c68b351da6178c2a1890f17ae2f8c450892b0ba639442e886770cf204b409784cf0346225c44c8903175a218c25c823b03a6071a2e2c229036204740748c110d96082c2e24c118eca1d9c65b45c58452005408e80ed01d203940d8813706521b2c1778213131e171416f82dd12de3d9435a8c109da720346d645c58f222a2c00a8af70b8a0c7c5908ed3002a1e443fe87b10f761ffc16e896f16862cd41b686d10bda1f4458689710b1e342a769c79116420c7c3d0864d0cae2cdc5c68b351026178c3d3895b17ae150421d8d8c823b08a407281b1026e0ca43c88c3705ea0bcc5fa821304220f9401b8a2f0906290c769811d0b8b3b1c16f896f04e61ec435a83b102ce156a08ec7a1023a3db401985c5024504767b580330f6204740d982df05ba09cc1d84c938f222c843d08b37171a204c2f18c930f4d3b4e0d8832905e61fe43c880cd036208a419482f504260394108803705e60f945178483148603245fa87651da604647b587a10b8a3dd428184bf086a12ec02d8f730dfa1ec441086270d413dd63c88f749da706c4114832917ea0bd410982f307ca03941088037145e120c5218791186e033476980c90eca1e8409281bd1ede3dc47bac5170a4e2cfa7b8c503097e10d425d805b1ee21bf47b9c1ef17ce1ae27b8c7b11042189c34d4f6f8da2149428b83af09513b4e3c88f6b0065290e6d0857084531e3c3c88b3b03620ca46ef83e507c628fc32d8ded16520f5c57f80ed0e6a039409b8deb0ae215cc2d685a90902290c5ac80371026081c0e48a9300660c7c3d3895b17ae08a405480c90a8604e42f085e30bbe2d2a114c2e3023a057c0de40e5836204dc194801101ca030417a82f307ca3dbc62680a71da608a416f4f6f836204dc06080e5014e0ca417a82f307ca082c0088ed300663db6368896e9ed71b5c59f4ed3823a05543dd813c836304dc194878f0f1a1e445a28b7915e2377c39a80ed0426082c1088c51006e030470a80a70066061c08e890507da06c409e4c518f1a1e3c5bc820b153a084c3c88b4501da284452c8429090a316c70a856d0ae2) (ReplayFast.packedGroup 6 0x112c24a88f918362f5c64f8bc10a8215140a884db015e002479287b3112a12dc5bf4dad945e0c941e98d65996e0bd26aac9af07aa0f4c5c289a5090e2f9e0068f76934b1b242b8483b8422241a364c2ef0f021b2a32bc83b0d95190e3c6802d0f1e2de43c88b450cae190c4d286c910760be24d2c57110772e143c0c7590eb632da321c78d005a039453e8791168a1e3c5bc8657057e2a74191864305f20bc436580db064a11ac2b2847f16122c7c2cd803b10761ffc4d7881316c62e143668b6f134a2ccc268861305aa382c3c087e4934b112c24a88f912022f5c44785411e62041241dc03b0b362c2419187a10f4e12844b08963015223f460a8497092a041428c843b032606842ac8b6316661a74351844b0fb220ec32cc6cd16dd190e53e8657057e2a740fc8f7105da084c10880ef130a15a42b986590c8625bc16f86d103a206c458f46438ae6036c54e8a7d0152128458f859f0da2190c669465994fa195c7b88213196e261410880ef120e3dac17681f9057e2a7419187ff170a15a42b980db153a29f436b86cd163e25bc01d80a91e42040c281888b1162089411182a303a22f9c3c5465781e204764ea82f8805b1e3c08e83e50cb203c432e8c3705f200b44ea8afe805b04741f2865901e20bcc17d82f9186e039401687b10f1e2e0c1f2865d134a03c403e807f0f421ee46aa8a730eda195c42087fc9aab03c432e85710f761ef45c183e5134a1e84506847f0ffa21045f78bfd94ee2bac5a78b19165a0dd46348bfd1bb9283632e80f10d9215c24d2c80f04771ec45c1402d823a196432e83e50f1e1ec401687ff101e1ff43ab8b76805b04741f286590cba03c4179832705f21e3c01689d5152500b608e83e50cb203c417982fb0cba039411d802d0ae615aa11dc7b10f1e20843fe87571bd229ca016c11d07ca196432e80f105f21e3c3de802d13aa2d62016c11d07ca196432e87b101e20bcc17d82f903f203943c787a1005a2b9c5318aef1aba1eec570856b0dae15c456d85cb090a31a40d8807712b607440638bfb05c20db4468402d823a0f9432c87b101e20bcc17d80e50f7600b453d8f4b14d900b63c7811d07ca196407882f305f61ec43dd81a11aaa2694016802b141a04141ba823b11a135561f2865d01e20be45a589d58d8e15c24d2c1a1023a0f9432c865d0f6203c417982fb05f207e40b5878f0f261e444d2862f1e962ddc52a8d5d0f4e25844b188b1182a1b5c2b88b1d090a00ec03b8225020a025c1528df2934b068432c811d0f1e3d041f2865d0f6203c417982fb16ee35743b587a70bc2178c4b08b3111fa1b5c2b88b1d08d6121401d849500ee10ec6aa46598f2236b408e83e50f221e3c59d865915ee2fcc0c68b3f0f0f1d5c41187fc8cb31e4408e80e514d61e8440789a50f0e18ac327865913aa2cdc59a81a10bce19e44958bfb180e1ef456f49a58f221e3c79f8b3a8f0f03943c8811d07ca1ff43de87bb166a1e4456f8a6b0642203c1ba87a1167e20844ea8cb3166d0afe1938d64823b03943c78791023a30dc15f83b507c20f8c3c38a6b134a2cec51a89ed15ee2b7c4ab832109e6133c3d88b431ee60c8459f86d718d22c327b9c37512b625945fd88a310ae301c700825906ba0fdc1fc814d09b609f40ca886e8f0f1e1c15f83e307c2047461b80e50c923dcc7ba85711eef1214243800b00713dd6108800d0eca360a7b9cbef0c921e3c5398aff15ce28fc59483210b26247648e85709a17057c0dc491d876a142c48e493190422dca48ec78f0f622ddc4078bef165219243c7891d12b61e9a48ec37517f6228c6038ddd06be17845a581290bbd1e1e15f83e301ca1e3c3c8878714e62cec5ac8d0b147d1e1e15f83e307c20ed408e8c3701ca1e443c3891d14d62bdc59b83211261255e007800b001a255a498cadf0f622d0c3dd8ce51669247608e82bf07c624747b98f38923b1fe415f47878f0e3dcc79c865b1b42247440989309ee72edc3b2875714863dbe005800d002d3ce62b8848711a51e1e57b8813166d0afe08e8c370f1e1e4417c82bf0ffe3ce43c3821312421d943fe865b1da62cda79cc7ff1aee2bfc3d8880f16ed35de10989210eca35da15fc11d05e60bec17c8c3701ca1e4415f8f6f042624843b2864d0ffa3dc479c4f6f8f1e29cc57f87b11bd32ddc32bc78f0f222cec5f78b290c921ef43dd856b15ce2d2c2d283750bda2c5468887d0857f047417982fb05f230dc072878f0f223dbc15f8a7316762bfc5ac865316961ec43de8de916ed0afe31582131242196c32b8a6b057e2bda7b7c11d05e60bec17c8c3701ca1e443d08f6f0f7a1ec43dd8f7115be2cd45a189d50f4e304c59b897111a20dd457b4f71842626142b84f6f8f1e29cc57f8b590f622ddc3dd8b4b0f7a37a62cc8f4b15cd324e04c80e2838f1d74645411d8f1e071c64987870f7a04723c3cb5909ef2034770411d8f1e071c6f480e514e60474077878706420c8c57f8a9308fa263c32d84f716e53dae25d851709ca10e227bc82309ee1ff23c3cde91926071c08e80ef01ca1e3c7b58aff064a0bc43c3882309ee1ff432d8cb71edb0a3c20f8425073f0e7c0dd4f6b8f1e071c0728a7319262d647a9c78f15ce16643dd8b4b0f622ddc7a5c375196732cc4684f4186ea23442f38e389dc31ec45bb4de98f1e071c6498b5901ca))))) (q (q (q (ReplayFast.packedGroup 6 0x16a4610856b0ada047c0c48f770366084c09e83dd1c89025e197809705e901ce00882190f1a1e3c5bc8791168a00b403980bd1c8a061c1e98f771be60da436540bd8f1a00b43c88b450f1e2de410c801100e6025c17489d5042600443ff8189132224145b18d69101a2e145c580bd0f6e04f205ec15b02b21f943bf8422812f084c3ff82f31862061c4828f71027a264402e815b02b205545b18427101a3da45c5877f0fc901ce3d08b0906a6204c17982f516c6061c10989911ee100b63c7878d0f2203940168a7d168a2de405e862b05ae096c23584870ac2159c242847f11b62f9458f8a9d0b3600ec1918073076a063c44a8f7716120f741738b630c7e025c3ff89af170a050405384d1027a2ccc0ad81591bd21f943948b6e82831e343c78b790f222d1423f8b1f0b36031c5998de90cb1025e3c68b5515e20c8c01d859b012e284452c89c70f261e44634895b12c2258c4b288a3117222c447e8c1510ae125424b821b09a6050405380a9018e12840838b33033610f40e1414189a604a409e83650bb2050421684f5195e240c5d6824109710b9e2cd881303421dac63485e112c2258c47e8c15092a041c21d80a90a7e155459940738ace2f9454e832308fe2c7c01d859b090a158446d82f917e6084c4c88b09130a2d8c40981a1031231a4053807312c5096e3c6802d0f222d1416b80bd0c561e3c5bc80e514fa0b1429082bf153a096c48380ef1c8a15b45f981f9042626442b98b0916c6204c0d083f317922ccc173800b031219540538b550152178c621854285cf18ac3288b550bc61daa12dc02d0f1a1e3c5bc8791168a0b5c29082bf153a02f4072825b01b606341738b1f0c8632dc323850d0a2a363436582ed10f225bc5b18a7d0b3602a425087ff102620345848b8b181e05740dd48799b8e1ad4669464396f2084c32b427f8f1a09fa12dc78d0f1e00b45bc8791168a0b5c29082bf153a02f407282c505f215b45f982131612264412d43f394fa2d8c0d088130ae60c8c58f803b18d206c44b18965182a215c0838105198a0fca12dca7d16c60684409857303f20c8c31586c50ed61e9c4b08963116230543218b1f007606c41128107020a096c1f9c09907e5190e5e484a7166636342f188d30caa2d52290c78d01ca00b43c88b45017a063c2908a2f05de1e3c5bc820b05d20b5c2b6878d0f222d14323878f16f21e845c286cd0dae172c4bd896f120e153c6c645218f1a00b405e82d706d21e3c3658b7887e72c7c53e8c6912c624bc60a857314b2271c3d08b630b9606843b58539020e13540a8887886d3063c28a829f06cf002c007890685af02f43c6878f005a2de43c88b4504220b5c5f282bf0ace0c860a386ca85af1e343c7802d16f2084405e8791168a039453e87a1153a0b9c58f859b00760c8423584870ac2159c17c82f5031e003414b81cf03a207a416b8b6f06ce24ec47f84950876112c75c43678d5a2f0421d8eb8864308443658515028e35740c68cb70f0236440f486fc85cf1e34016827f8f1e2de436b8b84828f14540c7829f001902f6016878d0f1e2de43c88b45179e11fc58f80e514fa190c243836907e62a7401d82110382225458483210b3611ac1b383b514b2271c3c987a712b625844b28c1b114622c447e8857017a125424b821b01b6134c28c82f50a4205ac1ef8af104fe073c11c836506ba02740a382e684ff166c3d38961116200ec0e0878d142229643c88b4503a207a40d8822716de09fc102844b11562ccc0378be90a362d8a290c43b0f1a1e3c5bc8791168a11fc58f84870f422edc0068291052e073c0e881e903ce0b5c5b786fd08961aac599871317d2156c3c5885b10790fce108832717ca07940c58cb705223c3a05ec3210b361e9c4b2885712c630544b088fd1162284452c89c7168a0b1401d84a1092a125c08280a90876134c0cd81a116c6086c657884b10f602f40578f09166502f65d6843d0179086e10d82a7044d0da63c680e5005a29f43218791168a1e3c5bc8bcf090e2254584832108fe2c7c2cd848508d60d9c1da8a1114b2271c3c987a1120e025c0778be50ad62a7401d87a712b625844b18965114622c447e8c15125e215c24a84970876134c7908b330b9610f4335825f0386128408280a9014e04a40c383691eee2bc413d835f06e20fcc65788a51bb5097e0cd8e24838700ec29083f7044a262412f81c28a430a9c657804f10fa2434071806d0a413c8601d8a1114b2271c2ce80c716c6156c0d08e6f0a36178408281070cf20fe415382a502ee053c4374bcf8f1a00b43c88b450ae21e343c7802d16f22f3c3214df381de15c215ac2b504a10d9e3c6878f005a2de41b38dad953a355636c8b8486cf1e34016878f16f237243c6802d0f222d143c78b790c860d9c2b88bcf83161b245c24367805a1e345b78791168a1e3c5bc86431aaa1e8c0728a7d090e37a459983670c262d8c4098b09112b0f546d643678f2200b43c680e514fa1ffc3d18b450f1e2de43218d5516de37a4599847f163e00ec242846b076a284452c87b516aa2f3c21d8059092a1f9447c83670f662bc444a8b7e979f12142a9855b0aca16740638b63120e204c1088bcf161122564518c1b0d5a1aa438987170fca0db41af835d025604bc3828895001137a63c6878f16f21e445a2847f163e00ec2358a1114b2) (ReplayFast.packedGroup 6 0xb455d814f16120c540398a59138e08641058bf505f20ccc1da8a7d03622bc41b781c307ee36141fc8b630336167459980b70596230c465885917c60d742a2825704fa111c42441c386de0c543c688e511c6231c4518cb905960d7c1ae81d1015204a411c80a7039e241a0d8c487192a0f741ef88d2803700b43c68abb029e2c24039878f16f21e445a281b101b603b42b18a7d1b5a15cc18a87910f1a2d1400d8b1f00761e9c2508963016e305459981050b3a06845b1401b8ae60c543c6878f16f21e445a28d130b4a2ccc5b1801b182a258c3d341b18ae600b43c68abb029e2c2418a80730f1e2de43c88b4503862dbc0d88b1f0b5a2f2453e8b330dbe3afc54e41b18f1a070c5b785730f1e2de40d88dac828f051c1b441b1805a1e3455d814f16120c5403987a712b6306c3c88b450f4208640f081b1178207e45998c5b06a60bd20e1c78d0f1e37245bc414f8f1a1e3c5bc82d704162a740fc8073029e070c3c88b450dae1b3458f8b6f036215cc2cd856d01da29f20d8c02d0f1a2aec0f083190f222d143d381b112b629f460d80ed18b62f0459942d780e6053c0e1878d0f1e2de43c88b45043e098c16b83670eb61b2a16bc78d0f1e2de40e182938eb21b2a131c6cb0eb21d6c006421f81e20f5417c41c38f1a284452c802d15761e3c5bc89c70f222d14243848508fe2c7c12d8ca3153a0c6410f81c305f2391419780db01e2263c4838a7d0f020acc0e0859b18d20a8436684a112b609345b780ad183623145bf81e1082e1da4355800310a5096e24383d507a62f9a10fc78d0f1e1b1c5bc40d991ee2192062c5430bee178c7918b8a817b121436540738f1a2e1405e80730f461ffc3c6878f16f21e445a2802d018a2e2c4d7880d16c6036406a80d71c2a0cbc0db88e902c6109c15d803281b302a407782050dae0362102c32d17e9036658f8b3315762a745f08658818b1e3405e8b3300e602a43d287a3005a2aec3c78b790f222d1406285e102ca150c06b80d9123203bc46682cd0d9a2dbc0f08a9d06662fd2062c78d017a2ccc03980a90f4a1ffc0168abb0f1e2de43c88b45018a2a7412d87e506da058c16580d9119238545d88b1f195a1962062c78d0f1e1b645bc40bd80e61e94016878d0f1e2de43c88b45017a2c244d78813170a2d8c2ce86130f6e154c21d80c50db22a72062cabb01522c24578836f059623245d886cd109e2dba05ec07301521e943ff802d0f1a2aec3c78b790f222d1405e8b63101a2e145c586d9153a087c19780c5040a096c3f289a10802391212dc7130e523c6c5b7420582ca1534068801101de39142b683d507a63dda062c21f065e29f436c8a9d0f6a1ecc0548abb03f2084410282ed17922c7c01d825b018a05e413187e50a9a216c2b582b91b2a108a131c36d05961b344648b6f116239ea12dca7d17922c7c01d8abb01a2241c02f848501ca15c421c8d8d098d087e36c8a9d01522aec0e182051bbe278c4d080d102ba1082102c21303f20bbc1ea8bc9130a2c7c62d86cd14fa2dbc01d81e11809070e17a82f101e20f4c3648487196d02f63c6878f16f21e445a280bd01da385419788e917ea00ca05ec7910f1a2d142ce80730ffe1e3c5bc802d017a070c105832d043e081465182f50022062c1e980d1001a05740b286470d3d087e009848501a215a402f815d02ca191c36c85330d49081617a80ef120d070e3c68a7d005a1e445a2878f16f21ffc03980bd163e2a7401d859d01521e943d18abb029e1b345b781e1059a38c467688c901b622b447c8bb10ada3664355846b0d860a8c3898de7092d053e3c68b84817b11fc5e48d1301e203bc3238cb71342034410983d30dbe1b2c02e815d08461b5c14940738f1a01cc54e878d0f1e35545bc40738f4a1e8c016878d15761e3c5bc8791168a086403980db01da03c40778a7d008602f40fc82ef05da084c1088921130a241c0a781559b922dba0a7c429142229644e381e102aa306c46286ad0d560b24166843b09b21f2c131814f015a10e46578b8b09822eb45bf88750f6e090457841558ffe221c4568223043e00ec1518b1f02822ccc05b810103260fd42128b088283344c2cf850713bd02f63c68791168a01cc0768a7d01de1e3c5bc80f101b61e943d18a11005a2aec4e38b850f021b2c36b846b090e12142b286cd163e32dc4838b6f007609ec0e081e108822ccc71880ad19da22b447c8223092a081421f88a680e708643c6878f16f21e445a2802d0f4201cc05e814116120d4c40982f516c6084c108899117fe241a0a0c78d0f1e2de43c88b45028208446ae83d507a6003424383210ae105063c6821900e602f40168abb0f1e2de43c88b45120e12142b8856d02820be40fc821313222e1436b878d16c620345c58791168a1e3c5bc848514fa1e943d08b1f0b9600ec3d987b501ca363421c855b09c6131a072c43b08b203920a0c7910f1a2d143c78b79090a29f43d2802d15761e841ea83d306d2003c3658d8d0c8e14340fc843b094e172c58f8dc7007603965b781e1185d02f63c6878f16f21e445a28e15006602f47b3832f15e20bcc17a8c51107502f63ff8b09135e204c5c28b630b5215ac2b6811f0c8e192c24281b30d1a241c0bc8d5d001a051c04bc2910f1501ce10c878d0f1e2de43c88b450022029c0398e150066025c584881316c6)) (q (ReplayFast.packedGroup 6 0x29cc10c8b7309e6166c18d878f148a26d43ae87b10f761ff45bb8b4b10460dec2f388d115fe0b044b8897512ee02540d08ce5118e24bc42b86330772330433e8cc50a3a294a250c16d0f1e1e4459d8147165237b4539801b07ca0f8c51f8447162a166c27983d715fe0f8457383b5005a2ac418d8a4513fa26d43d88b77101e3dcc3d344478b3e37c21f9c78f028e05b45948791167600b4558801b088e0fcc1da83e107c60f5c5738da115fe37b42b4831514e615cc2ce8b59102632346c243f3888e1e3c0a3816d16521e4459d802d1562006c1f98a7306361ec43de87bb16ee2b9c5a5837b094215a42b9859d16b2203465944a182da1e3c00d87b116ee00b455887bd15ce0dec3dd8b4b0f222cec0a38b2907e629cc52289b5043218ac3248da116b208244068ec311a22bfc04ac1a11026166418d897112ea25dc463892f10ae0b2c16484d5198a02cc04a4447805a1e3c0b6801b0f222cec0a38b29090210041f9843300260fdc2b2869088030f8c1f2800e87ef15644f380d087e703b46f6833306d33684190c20905ed09362ad810f0aa5091634486830aa506963d386a90ae633220b6c02d0036051c0b681a504161e8436f8073064200447ba86d901020f8c3b38f511aba328c78686cb05f608d42b285670da6073c3de87fd049a09143d887ff10820da457a8b3116162c9c5348b2b15ba0dbc688884286d33aa42ab85c501a10c86105827c82db00b40b6427d80e6053c1f187f704f9051e01681470f1e05b4558427d9eee1b2a0b6c6d91569051e00d8791028e0bec18a831b02da082c13e8ec315ed09f61058f57127e29920b6c14706360c5400d878f0f222cec57f8a7307ae3c320a3c78f0036051c3c88b3b02da03b4539859304520da2117c7bd064108a63d8801a82db1e443c781471676006c117822904fa05b4770427d9be619740aa416d8f1e051c00d8791167605b458a858f045e0fcc5ac85f7101a004c29c87a108ca13cc32d856b0f7a172c5738f0d06f6332c1da83d712e225ac4bb8aff1226231c42c885719623814467835d1c0e0fdc13e8a5287e719242b585a914e61ec41b4c7bd16ee0c86573811504ff1eec5a5422f8f1e051c3c88b3b003609fc1f2822f00e509fe3c7814702da2c542c787911676006c13f8649064223ac1038bf105f22bfc1f083e315ce247400643218f221e3c0a38b3b00360b9c1f1820905f109fe3c8878f167614e400d87a116b209fc47582e707c6082452382f715fe0ccc4098a730b9615ac31586531956178c5a542e7801e1204521427f840e2fc417c82f515fe0ed41f0833310262b9c7048a7282db1e443c781471676006c0b6827f11d6081c5f8807305f20bd457f83e107c60ccc573800d14e60dbc32d847b0b2602dc165856f17a2232c2d28b4b17c637545ac427f8f221e3c0a38b3b003608a413f865d0ad616945ac83e50f221e3c0a38b3b00363c344f18a73065a2bfc7198ee084ff002c23d815484530f8c1048e4482db1e443c78b3b003611e42b6857114862f442d685a50c56291c5a58a7316b22bfc2f188131955051e36f820b00361e440a387ff045205b413f87fd0d960b5e2b382f884ff082c0d882f882db082c1f183e51eea05b20a3c147034b1e4411441478416006c0d280731eea0f8c651801b0f761b645a7801b034a082c0398f7507c61ec43de8f0d028e2bcc2c78a6504af02dc56c8eb1160d070e2428038836303c460841a58416006c039814f07c605b67bb81550d961b643b2800f002d05566f9865b0015053e03982f91c8a304405e8034828f082c00d80731eea0f8c78680c50f4e1ec44ad8bfb118a03943de8385193903966ee82cb016e29ea062c5930b1e299a039c3e51375006e016878d15761e3c5bc8791168a053c58483150036031407680f101de29f403981f90426082c108898512422a7448385690ca2191c6c6862b16aa2d8c3b5827f0bc62c7c599803b01c901ce3c6878f16f21e445a28073163e11fc0aa4073818a1e343c78b790f222d140768a7d003600b455d814f161201cc3d0859b028e0bc46aa835282ab1e343c78b790f222d1406280f10cad051e07780f1062a1e9c4ad88c502aa15a40a386ca82ab121c24281b1120d031600d802d0f1a2aec0a78b09062a01cc508878f16f2271c3c88b450ada15ac243848508fe2c7c06282f505f20ed40c781551192230c4628bb110b2238c4ad87a718d2163c2ca8a7d16662d8c6108b550386030c48381c1001a0f7414b8af1039e0dbc0e8835f07f22e14095816d025e1b340d28b6f112e105c5d641c3823e13440c98b8b070a0fe20aac7910f1a2d1400d856b0f1e2de42b68485018a0be40c783b505ea11fc58f8487005a2aec0a78b09062a01cc0d88f77120e0f740aa8af111aa228c1b78c1311c60b2c1fc80a90326047c6348a7c823f0ccc019811e836300341ee829715e237940e74155876a002c1ee8af106de0b2c5cf835e818b1e343c78b790f222d1400d856d08fe2c7c242856b005a2aec0a78b09062a01cc3d08213041608444c28991120e063c0c48b6305e6029c2ca87a706a602a44ad80c317ae0314599401b805a1e340a780730f1e2de43c88b450036070c363857315762c2418a8a9d0f4e256c462856505f206c45788da502a9070e3c6878f16f21e445a2801b08fe2c7c24285650ae6) (q (ReplayFast.packedGroup 6 0x200c5ae478f970a1e364028b028f032cfc3b5c79b1abd1b265c2879516e51a265a0863516bd19ee2fb8b5c8cb31e5c5c246578bee2d5a329cb850f2e2cfa321c6430ca629a42c08b248ca715d42bd8a6e8c872cdc590858d14d517164cf8ac50b2b1e6c566458f95aa1e7c5a145559dba2e0a29fc01b15a61e7c5a0452180362e0227bcb770bda2d2a27ac05f00c20eca26cc1e10622088a1e1c8391bdd0f061e083c31741065e0cb867902ee04121b3c00d06cd133e41c8e96898f0f4c21244b3883e108c19781ba895f269c5828805171112862978c5e87e7168c60043c98b46069c066855709d6216c4ca803f83d60b8a00dc793003600fc568431b80de23741e441a7819a3cb204ac12b1b7900fe3c9801b1ac21e3456b8f5d007e2afc3d88ad50eae0c6c3c38c610f720f6c4938acf1e72121c36585690db21b3410a8acb0022072407985a9021e168c56481a71586203404a89711dc50c6e3c9801b1ac21e3456b8f5d0dae2b0401f862b0c92197432d86531592249c563859504f61b643de87b915022af4366801b0f262b3c3c68ad70f622b542f3880d13b628844cb8acb1b3a34244b8896b12ea304c4508143125e1e9c2e88e510ba613ec33c8323025a19ea0d2c29b0429025600d8d6118261e9c2b98568807f006c3c984a115023d743c68ad70f622b5418d8095159600fc3de8abd0dae2b041f988171c022a7c4b889371826327c6348ac314c203340d244a180361b647ae416d8cba05b21f9c7b91b390c6e3c9801b1eba0c7c36c8a8082db196c490410b889633c204ac01b0d9a3d7201fc80f0f622b52016c7bb158d006e01f816d00361e443d88b4306361fe43f787f5005a3b4c4078b37167e2bdc326864f12ae35dc7a886cb05f21b5c1978e40805b1e44016803f1552006c3de8adf0f622d0c1bd87b9167a02545458319021605b218dc03f0f22006c0b68f3f06361e44016803f1552006c3de8adf0f622d0c1bd87b9167a0254545831902da1ff43ff810a86371e44016803f1552006c3de8adf0f622d0c3dc8b3d012a2a2c18c816d07ae2bdc267837b02170c6c4b888c7131a042a18dc84d021500fe0b6801b007e03940aa827d87c60f943fb81b19e723dd4177827c82ab1ff40d882f9141a3dc2072c65d0cb61fe43fa831b11a500fe00d802d012a05b43d887a10ffe1fc43f787ed02aa00fc1098e4f1ea20be423f856505f603b41a98787104a27dc3d3895b17f623145c187bb0f7a2bac0728ccb06f61784714853481cb1eec5558aad0bce03920aac01b02da1fbc07889d500e5053e5ae85e7169d00fe016801b012a05b43f787f10ffe1eec3de87b11eea3ddc0a781550ae215a40fc803701da15cc01f8a7f15422aac55c8a5f06461e9c4ad8bfb01ca17b42f38aa70b3a2ab2072cc0715461e1c55a403f812a00fc18c8e8e807f15cc3ff801b012a1eec3de87b10f4e256c5fd803f14ba2a0c5468a9b022a0dec54488d10b3a2a3a01fc7ff0ae61e9c4ad88c517f6006c3d8803f104220942d2859d17061e3400d87b10f7a1ffc1f987bb17fa0dec57c80e515e90fce56e8d4115b22bbc03ac5ed17b500fe3ff85730f4e256c462896111622fec60d842900361eec3de87b102da1e8401f86d10d9a172c22c8b8315d60dec66582cb0bc2399201fce79007e2d245728b57185a2db201fcbcd03c20b2411186ad0d5601d426c885311e600fc531898d14f500fe63d803b007d0c6e10982f9029e159c6c742298016084c722416d803600b43c7879116760c6c0b6822916ee2dcc2f087bb1696179c2f68b59165220846f68bef0b3a3b340778e830d3d08be1bd80851d120d7a0b6c31b005a1e3c558809515260c643c88b3b00360fcc5ac816d0ffe1e8c2568a730f622ddc4078aff16e60f5c63087fd045e1d745948a3f01e22fba0b6c78f00363b843c7802d1562006c250816d12b512863c783f316b22dcc18d802d0f1e2ac404a8a9306321e4459d801b09422bfc1c28bdb12e2231c4b38b65095a29cc72d8b2917de167407783f708ba31a458a44ad81da3cca250c82115260f5c63087fd0f7a37843ae8ae714e628fc665837b01e225c45f788c71cb62ca21f9c78f003613dc3c7879116760c6c1f9802d15620254549831900361e9c4ad816d1dc10fce2b985991c950c6e016878f1562025454983190f222cec00d862b0c92197432d865316b228fc5a5827b07c608a45bb880d0bce05b4471895b063629cc6f08aff070a2f6c4b8896b118e22841c082cb0592174c2e8809b028a07547ac8a4513fa26d470383f3096612b471743f3948a27f44da887114a612bc001431b8b321e9a0b6cbfb19963d620a3cbb10d59025600d802d0f1e1e4410c816d15622cec4da8a45028e18ac324865d0cb6194c5ac8a3f16960f8c1048f0d1d8629cc57f8ee110260e142f380950fa1051e3c8878f028e05b45948b3b005a37b418d8b150b3e15a42b580ef09360fda18dc3f30f221e3c0b68b3b091e0c6c03f80f108ca15c218dc78f02da123c1f9801b0942119451f82091d8605b43c787911676051c5948ded14e615a42ce8b5915fe204c0168ab10636006c3de8f52894312843c7816d0f222cec0a38b290036131c2ce85690a2624c43fe44c782da006c3c78b5909ee1e3c0b68b5900363d640b6878f003612840168ab10f222cec0a38b291bda) (ReplayFast.packedGroup 6 0x129c1178d290b761ea43d68d69084e056409c801309121b2c3c0422f9312129c094843b0dfa2e0c501822f06720b7416f836d03a2280c6348971126e1ac46cd8b6a9abf129c44b83b507d2364437a8d5f0d9616746ccc4330911364669485bb0f5a0bd46bbc0a501e9357e09486f50dfa1b2c2198039014a2f945c18989140608be00d8aed045e2ada6aac3af00fa225c2ab8291053e02043dd8d5f07a63554252878b0f52210a6b0c6d91155357e1d7807d112e155c148829f01021eec6888d558b6616746094d11894a1e2c3d4883c99932c0c4088b5c8123024455a4cc1940608ba65cc33f05b9129625284e50a6132ce0fa8278991b1b7478b4bf58016006c71d4b978f3e255a1d7c7c3075d2e3e5c78ad305fa2c125c7cb8f172d274636d86c8914b18fc6b145dd8ca23234233c6db0ed50ebe5fa8bd1176e0ebc3dd88a5030e17745f384a708ce145c4e886ed0db6188a4e8c5dd123715a43dd8c1288cf003c00589d108cd22963dd8bf5075e08d42ef818f07de0fb448d833119661b6c3798c4d114a32da659cbf50f760ebc2ef818f046a246c023800f0ca2194c651c6d50ed528ae5158803193b2d6464ac79b166d246e3dd818f191a003c005801b123532363288c1298bf20bc3c54c138036304c5c44c518dae22aa44bc0a3112d304e3cb8b4097fb1b2c4554bf585360a7c5db87bb0d962fd46098bfd18a1316e3d784090d4931463da87bb0f1e1eec1f48bb705360a7c36587b5087630b462d84a718be31445214c6994061f3a521c07d0102290c2b6866698bf15a43d14c5b88761ed461687bb07d22edc14d829f0d9601f41d786f717ce0cd42ef82f51886314631f87a2988701f40408a430ac6199a616c7b50f76350c5f8cb8b1612355c5f88b9d1c01304e5fa87b5176e0a6c14f86cb0f760a4403e808117a20ebc11a86ed0dde1e2c2348be7106a20cc3d58061179e177c1f482f503e6199c16d80ed180a30463ca8b2915262d9458a8ab116b219cc5394c0596de2ccc58f8b8b1aae351c5b14bfd87a60ad25facbb705360a7c365893e97e3284c5c54be995de2ae45838da515352f9e0238469002627425e8c4a509ca11a25e7c05f00c20ec25dbc49b0866011a11ac7c304692e7e5b78abb15ae2a745848d5705fe0e1469042b59b0e27fa11ac2b5114e003414b8a2f046a1ad40e74b9195ce24747238c4494172b444eac79f167d25862b08488914f063c0c385df0f7e347a11ac7bf0f7601f44b082b50022347c4ea8235094e126c4538a0b0dda1ed43b58b850c7e2f1c6c38a4387a60bac41f87ae9417275449fc7bb1155229e45385de846b275415a8d1f0f760a4414f807d12c20054008843b08c6119402f84e50272177c49f88ab14161ffc3c586f7046a1ebc2d085b30ccd282e4558291053e290c3d180110b4234a42b68a0b03ca03440768d86941707443da86f70f1620d45238a0b10c9291e3ca8b7694171ab45d889730f2a2b9c5b88a0b15fd290e0e887b51a862dbc5bf8b8b1b261c545d889731c022c241e989fe93ab0a7c4ea849b1b1d275615a8d1f0f760a6c14f807d002a0044231805f00c2139449f81390bbe363c244863f0ace275436a86dd03ee2f144efcd45170927563da829b13aa1bf411a82f510852756148829f0f1620f41e98843908626d600d879915a526be12581ce8f1f1e3c5c149a794062e0a4c4c7931705258615a89611312263e37386e30a41262615a896109360ebc4ad87bb001a0a7c6c789890dda1b224c4c00d1b1e22aa4b2c8390f15258e31f876a92c3005402384610d6a138449fc93f12b7063c0c385de927f0034517887d852e073a3c8c3e507c6003215ac7c30f221eec15a84a7093601fc040887d07dd229e44b855690fb01fc0088557112e229c43e85690ed5229e6638f070a1e177a44bc15702710ad603f87c301021eec1f783ed0f22225c35a845f120a229c43e87bf00fe02041f788a7056a1daa37dc50f0f1513165c88b1b168215f45af42b580fe02041f788a707da37b4022893f056a13147af42b58df61e1419681cf056a08da49fc07f01020fbc45389318dc222aa467c8011712233c5c548ab80362dd43ca8b88914f020403f80110f7e08440e78f0704a2017409c85df0a16143c663489780fe1f0c04087bb07de0054008846300be138409c88a681232dec5758b6917062a5c568871506f602423c8c01511561ad444b84bd0a16143472f8461094e1b8c3c844118d36104434e47918ad22e043c88b3e81af048c092815d01ad24765ac8ae715fe2ac46c28a72920f006c4588b4091bb3c0c54748978f8622ac03f80810f760fbc44b88dc920b3d9447bc32505b5237646e86c891d7129c24d856891bb1ad404080150f7e1b441088461039e018412848978f861eec45580150dc61b34230807f0022017c09c8896919f20345b148b180361e6c5ba46578cae2c9a455c7c3010201fc1d78011002a119c02f81390f760fbc3dd88a7912e3c1c2ef48a58f76225e2ef887d8ca21daa43cc30b007630ba43ac9370d5a21963ca8b6490a71ab450788499566078454a476b8ed63d12400c80110922e1a400c801100e2d82427c33b1d8d130e25784c29093200c5af484380362e22420cb7710771e7456a47ed970a2cfc31a8b5c8f972cfc3d3c79b16e51e966e98b728f471e546af4793970a)))) (q (q (ReplayFast.packedGroup 6 0x3086406880f15f52eee0c58cb682531efc094487d903e308a314caed19962ada2eec6cf0ed5101e5c28b5d10162c0a1f4c5dd170904a61f485db02510fa6203812910fa004c00a843308a611643dd8c6d1c121ed43dd86b509d60fa431488aa8da70a4411b46298da6304c2b8818b0c522eec6e98a2f0d9518a62f08c13148618a421d8569184215cc00d8aed156e0dec6964629982633042b843e9933218a47238e2907d1391e6098c210ae20bac2df4e3185c20b6c19480d29c5303dc7b280d306760b6a696cb2f153229e455b80b7062e34b2712c795165126660b2816705c121f6203812913321eec636887d1c131b3c364487d90fa22aa6e9c07f1ba537a619382de90fb210c2a586b5182615a42b584870d8e062c077803510fa32da636c7bb080e24c636689309333101c35a812918da266424d86d11bd1102e204840b0d4515e62c9857914d537c655a8ccb15d537a62758e5f0ad2241a6decb811db62e0a48dc32905bd101e3df8406830f062c0c380a700ed1e061bd8375154511865728c0715f9103e20784a70ad1103e27584690a9615a2203c1290bb6101a04bc29f012d101e3dd812908c2152c2758e810ad2246c233891b1b7a04a42758e8108c2152c3dd85690c1a182c2a8860308c600546518de90f02094c36e840717763232203cbcb1bce103c2038cb29bd30fb41f4883f00fe1ebc3b782e9066a1b2c37b4de59bca2d844058b069bcb20144018afa9a872dbc6a18b8a923704a42758e8108c2152c48d4dbd825213ac74084610a961eec2b4829f053636f26e9c08107dd36464b88d1f926e1aa45b44c5f90562f2a62dc82b1bf9229e15c8c5e8bbb2c0c4048b8088c304a42758469091a2edc3dd8461031e229c2ee800e914f229c5fec6ed13a1229e14d829f17f9118609484eb176e11a425387bb0ad2119c48d42358f9a2e0a094c7bf025108163cd8a3e82531f0c09488a7040a08d43dd846108b2117422f8d1f0dc21b3c6c883ef010201e429984651ba6375433385b3106e316a6eacd290b4202842b64dd38d9e36b67af876a9b231b3c1e9876b0b4237546e44b978d9a22aa311cb17152a2dc459e8b9714e911863dd820508c2188c36782b49a232b445e3c79d16e5188e3dd8461108514de6278ae688c304a41e987bb114e081411a8d1f0d9e1b9c23085370ed60f4c328836786ce1e5451f45378d9e1ba4370862306621b9c3b585df178e34442d38c4d199e159402f85370a2d35de3b788d29a3f0814270c7bb02b222aa230c4e1086a1182688c56b1a2215a2660c0ed01de00d42e584330ad1310e66785de978f32dc62085709487006c5c3483d9eca0b82094c7b50252229c3dd83ed0102081441e86e10d9e1b9c620876b05360fa431f8c4314861eb417a483d8f7604a445383ed05220a7c040883d18252e5e23a889a907b18fc252883d0f1614824adccd305e904a645387b50251229e03f8d1f12b504a63dd83e9040a08d41f68081053e0a6c68f85df0252004c05282f5114e36b25c8c36f06bd229e2b8856b09361eb423281598d9a1482094c3ed0102347c2ef889702520a6c14f86b500f204e421981590d960b843b586cb07d20ed42b4857101da22ac37085a71312291c5c2879517222ac2452c79515fd1bf604083e6840b1f0c10243af972e249a102c7b5040908be00d8aed160a2d7c53c835f1c8e30aa102c3af046a1eec5e3822f040a277a37ac7990d522b2a281cc010aae3b6406381c30ad9104636e8780840b0814453865307a637946ea420587a6229c45289b71982104425385b50dfa39ac2ef8d77040a1bd2208c8a7134a347c2818410998316746e448a587a6229c452876b1b92129c2d086f4914b26241e988a7114a304c36d8e6b0bbe269444b8d9112421b1c362851709ca14da4d2cde90bbd22961e988a7076a37246898f770b421bf47358571065a177c66781291b3e006c5768b8719822ada117c7bb114e374c4d283ef114a08ba6f7cb430f362dda6f4c8970aad379e192896e9ba72f1c3dd88a7134a0fbc040829f052212943c58835108526965e387bb075e229c11a83d3134a374c6f28ca3182537961e986510b422fd26e9cdd31baa1daa6edc83517953756328800f0016236a6e9c6d5182619447bb8cb70ad9269645389a50dda1bbc36a88351cd63bec5e585df0a9e36424d2c8a718260f4c4d288aa9b9315ac6e3c569196e34460778481007126967bb89a4978f1eec1d788a7046a0fb41f48081053e0a6c1178d11178e18fc6d6cdad1b7b1b2c3b54dad893636625e3c081107e199c6d68bc70dea1bdc2d083350f5d2f1e24d8451178e03bc03c4dad931220fc6d68d290b421ebc61380a905f62e0c501847795d611dc55a4dad9b5a15843654dad9706280c4c486cb0aae10cc01c85670152031c17a82fb0036366e5768477156d344645387bb07da08bc148829f01020fa4688863f1946366a6a1cd4316122aec6ab8c571539366e45387bb07da0a7c148822f07d20204688863f1825344621d84a50cce34443c587ff107a1bb437786d51882357e2b680ed1aaa291e5238b8a9aab30b43ca8a9315ce2dc45b28aff16b229cc18e87151dd1229e03f88a6845f1eec1d78235076a020403e829f05360a4468f85df112e155c2538d551abe0f4c11785b30b3a1bd46cc86ca845f347c2ef88970aae) (q (ReplayFast.packedGroup 6 0x2c745988a9b16da2d843398a7a994b0cd46524c238db600ca246c48d16b52d162198015191a1daa509c6dd0ed521d64d38d1f12fd202e1b68c4290131ed43e1880b00ae1b5437786ed0dc238a43df8015002604a421d88090ffe1eec6c08d5508d2017c43a8b3316fe2e2c5b18b6f16f2284c38a85f70f362ec45a289730ca219546fe87d5001e06ec1b68a2b8566108a43ac06103e636043ff8875067a16fc61185af0ed521d602f8d810ffe13d443a87ff0f5a10846ca85af145535563dd8d8100261eec3ff8bf117960cc46e085a113f60bca404ce29086a1efc3e1880b00ae1bb437780330daa1b8400a8129087639ec6af846900be3b443dd8809148e0ad46778d549abf015c36a8e6500ae04a47148015086a1efc40587c31cf61b5437786e1086610ec3dd8e971abe20263d188089d2f361c4044e7b8daa1bbc41a87bb10ea1eb415a82f305e23c942b182170102199a732c5a11c931eec3b54d819bca2e2c5b1881116112fc636a89ff0daa361a405c0570f76360208bc0130aae1ebc0ae8e9f022e06e209ccb13164e164453840578a4238a421a880b0f6a1eec3e185df0026272421981290272233c2618bf11cca015a09cce29101610d43da87bb002a1efc3e185df002610cc724893f0db2399421d813900ba07cc73d801b15da2e1c5be8b6b156e1c547814e83864e0b7273dc0571d2d39967928beb18251a767328a0f1cbd0e4e1c9869c9c931eec5cb4bf19072204e21187890d41202e2908e290f7610cc49f8c130ca21954007875b1da61b2a404cbf115e1201e4038b89160a202c5af4807902620244038afa90272d8c4098b089c8f2bdc3cd8afe972b2a9c0f08a88861b2e54184830d1509141e28385150f1538a63e1811c9bab1e545ac4d818daa258a621cc43148e1e545b8822916c935de33d87cc98872dbc5bf82291715277e3af88231c5126be28885150d9505f60be820f001926967238a9a91bb20e46c04879871e213a426cafd0e2a2c02311c7ad0b8216fa246c5f7165508a65078b9d109905f64d7800c823b1ed47bc87bb023a04a421d8f8502fa123436d86d50dba39ac231805f09d6188c11485a10ca508a62ab87bf045221e404846f58f321bd456a8a9f1dc22af243cc33105e60bc41088f0e8453155c3df883f012237040688e490ca6177c32a86510451188e36d8e6b08c6017c27580610daa1b7443c854f0f5a0b7c709862290f3155c06387bf0ca6310c32a865111b635dc10786239d66277a246c17d023a3e147bc87bb02523e0c3768cc11cd6017c275848d1ef6188a43acbcb0569188e2ab876b18861944232856d1baa034407682b4891b1bb466080610dde10ec2468835067a1ebc2b9854f0b76168416e82df06da07447098eb30f7e27fc73d862310062d5c5888a8f14de2b2446e88788c4721d44b889a50d5a213449d88ff0c451236275805f1cd62f3c246854f0f5a0b72246cec90aae031c3b58c430caa1944232856d01e60cac7414109821210720bec11d1f0a3de43dd8129087612342d98f330db61b5436e8e6b08c6017c27287bf02fa3df432086451aee3e046b189b70121358e6b18f751e9d3e062d98f7d1f02358a616c7bf18593cce08e8f850b663de424687bb1e6639ac23184e51efa1daa799c7bb1e661daa7b9c33d1d66384c7b94f85823a3de402386db0dda3e0e3dd86c89f0301841958eb31dfe384c5e782da9eff309c15a4f7d8c7e05f27bdc5a10ed53de608e87bb1eef1b847044f758f560cdc75a4c43988615aa7b9c5870ed53dae5b28a9315fe36945584f6783c22f565ea8da49ebb2e743544f598f362cfa2bac5751a293d5e6648b829e133c24594467b965a19ec5c14f099e122dda7a9c2e105b60d0c06947818fa21e045788aa114962b62790c7d10f022b8c5508d3d15b13a863c08f21154113865758c0716050476270811c8b0f377c2bf45838b063a842c38b0c9e9716d46004f45924232dc17b4f418a22119279fc2df08260b82181c30315693cce31f88ea814b029401a4f3195de2b8c2fb8adc9e572b9c1de8afe9e4b063479246898d122e22792c1850bbd3c8e19382da8af31e7c59e4285850a2d04597857b14f10a162bc8b210b0e29a2121c36306be0a141214f21870a2b6278dcb290f362c8278bcb03076e2b42786cf0d15853c3e05080349e1b0edc57a4f098bee2d62781c6a91dc32e740424edb83d60b6a135c1e7039e09ac1704ed38426210a08ec11d0a413afe211841f067600a275cc56d0142236a74bc89705c1160e535858314cd3a3e3ad82b312c93a0e32886550ada278c65b820d11b504763dd811d025231447414e8996be29e42c68b2e9d07358437c88431d06304c32886550ac608a417c8d5d006d3a0e60986510caa08a446d82111aba159c131497b824e25ec79581229cf71e6456a49a58f322b2a0bec5df0d3a05f44d24e6595ca0ef457e411d8f7604746094e5f95de0ef45834e4b95d20ef4580411d8f7604a408e884286a30d4416e411d91d6118c02f8e6b09d6177c66786911cd6118c37c805f09d6177c667811c9c8f078455c4e2985661e2a246c6030919374e00881f29a7f11843e88d091a7d04a63e181288e832dcc3a08b7a9a5b0cf416e4c6d9ebe31b42b64cc18dc21bb42314c6d8ca232da610cc2116c22e1c4098b0698433084582881116bd) (ReplayFast.packedGroup 6 0x392e2e18dbe804b0dbc0124c6d98da392c5b94ee185fe0c5c5304ed38f2a2aea74fc07d07aa3a5e10b8eb29c971eec7254e959e1e25ba73dc44b163d3996137827105c1392e6368795170938f661385c491bf002c46f4d499866352266dc1d119b531b63df8c6c92f703341a185bb12f536c62e08dbe9873112c16e82db0152074461c4c6d927e1bbc37086ed0f7631b43ff87a9106a1dec41980571b622b9c5498b6516b22de45b88b1516ee2bfc38a837518ae38041148ab112ee112c42b8b2918aa2e645394db18f76291c636877b00ae24fc41988350f521ffc3dd86e10dde1bb472585530ab217840548795153a2c7c5788b6f16fe355c5b18b091a12315c4b88abb11122e6453e803b0b2e0c740d0810698db1eec49f86e10dde36c471e8c6d15ce2a4c5b28b5916f22dc45bb87150ed6200c2d087af1cca2ac40f08c6b0109399617d8803067a312c57f8ee914e531b63dd8a471c7a1eec49f86e10dde38c43ca8c6d0ed5350e60d8bfb1c2d31b657885a11efe355c54e8d4315762f2c6368ad69c7b36c43dd893f0dc21bb471e8b6516b22de45b88b29162a2ddc40187150896397e7ae8ee29c7b24fc3708db11c79392e49f86e11c7b1eec3768c058f2a301271dc79b168538c63ca8b6e9c531e5458f4e098f2a2cca6d8c93f1b62180c2d9869b0aa61df402b4db19b621eec49f86e10dda38245738b6516f22dc45948b1516ee2bfc225880506ea08a2704c93f0dc236c43dd86ef1c121dac2d38c270f2a350a6d8c93f0f7636c4704c7bb056936c65e585a70ed536b62328d918316358e00980f29aab09bc13984229a8b0bfc55b40198172006220ec3d907b6107268fcb5b034229d267fc1ed1bd11bf603f86fc99cf2c0c1b78ab48edb01fc03e876c994b06040c58124991b003c7b7423592e208d2636c37b19fd310e18c898c948b291423a8a2c91bf003400788de97d736945444be79a362d9232bc07f01021d741f387fc891b34fc7988657091a1c547008af51dc62bea5e8c1b50d4116661a2842481cf039c01a4019816200622c9c5990b262c9211bc27304e208da5cecaff062a2ac25cacdeb0e6a377c3288655145d182e776860a968b05740af82dc945716e46004a138e620e8c3f249c98022034a046c08d011219f223ac08d010e28d423a849692c71da45ce838a8bf717ec38f87cc90eb2acc1bd8ae890d72b9c6038afe90930f7c1ee841c87fb022404583fc8b37002c71e452b8a5613c2080c0db02010e1e1538386811f09a4047444d889a1c7c35444a1836e12821cac3950fc905de0f08d92818b0314534859b161505c60bb817090170dec1ae480986320c8c52f417182e20412359c19b10dd104635984108f031d743c5476f8eba1ff237ac5230f15194e1ef83dd001910760058e3a878716a41e1440f879a28aa0fec1d503fa21aa08ece9100b5024638e886e80af015c27580910822047436786d5083a3a047af840e88ef0cf44b7440f8f76194a08ec7bb0822024402b87c3023a10cc0ac840f182510d65ca8b2688231eec048843500ae13ac208847708d11a765828385156d10463dd84108ccf05fc77b441180ae13ac21a893f08223822311cc751e89177674a805a8a07006c5ba84a78f3a2b4a228c695084510d63dd893f0122015c275843508b238a221ace811b59107636786db08d1104637086ed08d10d5e54b8b8316d22bac55a8a7703c20c5c160412996ce212468a410988461eac20e40918bb6015e0948e290026005421a843300ae1efc3da80910bbe1f0c3dd810906ae104470484510db611de475876a88a31eec21d8be700fe01f47928b830ede2fac22886dd0d220ad2228c6f71b62302464644118f7627247778d050bba2f421abc1090f7610cc7af8652821310d43dd87c30bbe10cc37086ed0daa04245f38f2517d61daa157cd1f157104262198f5f0211045e2dd8c0082131b5472440918f761f0c404862b1c521efc02b8433002a004c094843b168a020403e8109012226243338e09022e129c37986db0ada2e1462182b501da0abc613883f06623dcc02e80d312dd0abe523879515ce0dec5584117887611a408b86dd194a0ad208bc989170a2e0c030805f134e1bdc0f98117179e3d4c37a887504261b2c39f87eb1c961a744998bb1128625cc385878118d20d5c7984117970a339c6a2409182122d1400a80130c7e045c04886db12c502465e8843b08d2104403086f703e611443c78ce7055e0242228c05f08a22f3c7a98d630dea1eb47a7445199ce1bd4157c6231dfd045e31f85dc82132d1403e80810c5610cc00a80130876116422881171312199c2d08d290ada11dc36e82af107e202c08442af8f5e3bcc19a80f2821301f41a38d17055e042407944779a5202a42d08989134e01f437b850304263d3c5c286cb1d660bec198873f10ea1fac23b8e5e8a07140c37ac9a70dea2e1208bcb450102114422a853308b201f4009843b0c7e16cc2ab81170ffe1eac41b8a130dee30b42d9863f1ac6032c4fd82f31a89045e2d981170d492d166aa8d5f18da399420885dd002a004c5a2846708762e0c4d3898908d236c402f806103e638c41b68d910f9d39963288655001d31b62198c6d0ca536c64d389891b621aa45d88973170a1e5c56f8085155131b632a85a118d9357e28a876e9aab1904322800e9a3f))) (q (ReplayFast.packedGroup 6 0x30967ef8ed88f570dbc6128cba80733f84414882b102a168437987ab0dba00e46e880ed1bda33ac752851113ce3e04768866519de0fac11882f69ba3205415a41eb8bc22ea201cc6dd1fc21bcc40a85a100722ea47ed885b0fc607ac79182b480731b747f087ab0de61ba47528fdd1ba200e442d87e31db500e62d08fe1102a20ac37987ab0dba3a9407780f1007215a44148d29019e3cac4ca8edb00b53cae276845500ae1edc01b86650cea02046a540398866310401c80810cea1edc1f64dd18de61b7475286e91fba03bc6e88f5f1d02017c30d80d11a51374636e8fe1105220ac40a87ff0dde18ac3db87b3170a1d04452879514e63cac5ac8ab115ce1fac6e88d849d4b16847524fe18b421bcc3d78ef30dd21b741a083351fb63f74752cea517713f762d08fdd1fbf01fc0c68c411ebd3f7676c80f30aae004c30d84629fb715641fb80a100262ee47a0856c9f272e1436a89fe973316ec5cc4e7f890a118a239c1ef00b511c623884731745385e2f48f928fe714d45a98b610bc62cc232ccfa51622164453743698fe60da2251c4a3006517d62fa8b7b0f2e1ee45c245f58bea2f5c73f8c4b0ffe2fec19b8c1b1c2e2e0c40a86588beb0cdc31689bd140a29343cb8b851fb620546df8e4b1b8215cc73f8b19165a243c48a879b0bc6112c2fa8c3911422ec45b98575073617442e986a90dba2bac25b8719152e075c04a4fdb8f2e2e1449586ff0d4e269c5c1879b16e61b743cd8b730db60cdc33586a700663f6c3ff8cc91b7e30dc1eb810f1d6631e44b74fdb8f362dcc36d8b190afa179c3168d6b0cf225c40c989130d5e39fc6748b2c9cff15cc2e185bb163239fc5964fd9831a1982737c2a5077239ba7ebc5090a2a1a8a7eac33d1b3d3c9e06783430b763c9c0934fd383c2345201ac56b01d600d248bc313070a17b448b4e7b966639ec5b74fd19f9a2cba7e7c30714f116660d585988b2708443d582f08b17164c534858b14dd3c460758f10806b002c01a4cd984020892181c30315a12f7e0608cfe88030f94200800b006d09a6134824e8beb17d45ef8cd89f9b2c6c2258b6a974b2c945d28b569dbf1e7c57b4b93802611e476f430986122e4a1b8c37110c509de20f842507223d9413b815f07653f2e00d8b049f930cac7a84e79943a39e450c4fc7945e3a043654fc58d5a2db2785c9d91e153f0e0f486b89a9f353c5c14e858b6a3a127e0c79b16793efe3ce8b7086430f8c1904be9918a2fec69f8be916d93ef65be8b6b0e2a2e1a659c01b16bd094e1298cb29f770c4452e4fb9837a05740b085569733030c2ac460b8b76300406683430c1616ec02b8b989f6f2cdc3cf8ac89de716ec7794fb590222d5c5478ae318ae2ab27d9c79f15993ec65ac881115fd3ebe7b58ae6840b1b541024c17982e25ba7d6cb4503793eae7c88b389f532da453b8a9708822c627d0c4871a0900d6007800d006931b65998b1f15762a7453e844116dd31ae3dd8c6c8faf269c3eb8c6b16d12efe1a18bbe9f3b15dc68a4c6d86ce1dac31f87c318d93e6e49b86a88a5314a475a4f098f362d92771c79d157d392616e805b1acb0574213486b8b823bcc37b43678f760d9a428c83506622e5469386c9924235921b3c367056919564358b5886cf21443648e49106a37f43e18c6d0caa19441988d2706cd353e575837b1569349e15983d31f3528062778d26937326e45008a4910dd30164d889f9148221ba01ac039006a15c251fc79d147d2e5607683371f3a377a428c851056921ae3ce8ac890a31b2442887b51c921f0c37787bf0dc22e543768c0515fe2a4c5398f09063a21aa5cac5af1729214615a86c91c92353c3778a4710a23e826a7cfa90d92392441386ef0dda3864608cc111dc521466a788509f531b843644fa1948e392401988510b5e3e82559c71515653e9e0788cb69e073c0c57e4fa59f4a2c2c2c68a669f4b16242cb8a6899132b8c5928afb14de2ab41b78c889f472bd453483071585353e2d580ed1a9e3e827cfcf9f17893e865ca80ed066e3bb406b4f9f945e3022771cb331dc62d8a7bacf7516b93e7651782f4806f00d401b82f49f37109420f8f9982be06ea7cbc79b16b13e5621d84949f27067433c4f918f3e2b2a7c7c1a11c713e363cd8aa886430ccc19048f18016003c00688f09f1729bc4088a649f132bd44088b249f0f0eec5c8488d817222327b1c0b90a853bb60088eec9177201445d43c9867e0f221ccc9d91ec50a361cc828c99cb20446724d4d8b863532774c8031dd111062c88440828311ec0a0411f823e04825cac3291729229e39888a69ec709dc7b14df98b5237e27c2c649095926161098984942720bc5094f818c1a154a68bc3d31a2d2e3e1628b8e98bb0c9462e45838f42160a4b0c51112c11e8e3f387a293b309dc4ec43ff8112022c1ff4199833219e27bec2a907f5090e04d82429ef3043c6264f7596d22ad453b8b190ce62a5a771cee316dd3dce5738f6f8f3a2af2792c79b15ed3a9e40d82b494b7301c7538a5a90a321447928b3290a31e544284f2596122aec7928b8a9ea71e6c5354cf199e21f527a2c98d152d3cce139805a9e63028c0ab80d29e4b2d8c7198a7c9e072bcc53280b71c1921ae6c08ae716ee2de45ac8aff1e5629cc4358ea714ad31b63da8c6c9ddb03bc6264ee395762c7c54e867314f9) (q (ReplayFast.packedGroup 6 0x313428b8015091535fe71483a30f621bb437786d50dc231743bf89fb98b61daa3bfc539182119a63ef901e874738a41988827074605e43ef877f1afd0e8e4138e2917960cc41d185a720361ec43da86d50dde1f94031852d2066131c777869307aa4094334469385e60bc434989faa067106420281af12ca0bcc178902f81ea0a74349c011042d0e8e34983a2a057185c03142f78f62328a089c11305ed38a63d88e2888031e44200402595622d9457f8a93004a2b9a800cb150f362c32714c6ed0daa40047148b14a0031ed436a902b20022d2a815c539205640bc22587b70daa1bbc37088272066328c5f8832b184e15fc77685730b4e074460b81c9178a3acc07883ed1872345435687df0bc624ec04b8a6f151e23fc28c8dfea06740ac36a882719321daa818c5c1189540be36a86e110cb21945b7502b8a721bb436a86ef0dc2209c5f88ca31c3231b4432882717e2328c70c86d50dde40ac816cab115261104539502b8dc21bb43778539104e2fc46518e190f2a31b274ec06100ba188450949a18c2613444d08e0b1d3940a63ca8b3aa04f1b543d882b49ff71e745a54cbf997e2aa2053c0a700ed35f65548a8b18ae2bda693c3db0845058677b805f02c235f2607c1b71072109a5dec07d1a4d1de61798c0f0d1705fc724468587ae0bc4342901d0ffa1e1c3ae8c8b042e06bc0e48425120a15fc3bc86110d411a161eb8c3705663184263820d083e1924346868b02be1a144ef8bbd0e563fec6694d8b85660f642124a95952a1c5454843a38e4a0e8c6c550258fca100c28344c78566131a1d7c3af14d121163098844929722744a5502390621f926d5caa91b5618d43dd8aba9acb0e840bc877f1aca0b720e2c1c5012940862c58c8d17194076326901ca03f1dfc213501d8c9e003261ec89d11b11d563d786ed107d1d4e3a987550019081619b8ddf0e6a30f4102501b905236c2423c18102fe0be2221c8470886218a80cc37b1a41360e3b08d82a02f1bb432c4819870a20620b3c0cb02ce155a7b4c5bb068603340914e9f80fe02041f64a1b925a24ac4898bfb1fca286c6ee4e97963234d45b44c6f8dde2d3a475cc8518dd1eb67608ab481432ee4475855901420fda3d4c91b05ba25bc0f383b08d6b326c6c445658656313403e818b1d2d12ee2d787ad0b42285c3678c6b0f523bb42bf8e9f189a01dc0f786b50aca10e47248f6907ae12ea7b4ceb31ed21092724cb45037512ee1e5889507a6130425d81d30f8a265472440838b2233542a08cb1016a02bc0414bd190722f4221bc7bf086e1c4280ac3db07b200323b1c4051a15083e006820f1e8e1d8c15045838b062d0453c8585163530fe7548c3e9d13033c30a85568b17162c7445013818a1b5c2904ffb84ea07ca062c0c514f22cbc2c88b1a9a4b00844d84ce399aa17b467143cf879e003203dc1c30d9628bc03cc18f1a4901de03b807b00f2003277ec391079e108a73acb2f0bda2d423adc75b0eb200326e1c6a10d3e14bc2e44991932215c267ac59d0ad132fe5358a8b161a2c842208b38996f2d3c59f8ab514ee2d745c185810c5a06842f38cf4991b0ca46ef4c0d98421ec44034bf59ba22fbc324861501e23bf25f0c5530aae116c5eec0cf00b528fe41086490ff9249e297892692af2d140dc49539ff61a6a493c649124e3744351807d1ff5249e29787bd0b4a192432b89218ad61a8c0bf800c8c1f03342da8e74800b30040d384eb000906fe58487bb15f101060208deb01da183c0c181be91e3197432d800c868b0d1460644098c920b1440e85a71f4234143d78ef70d861b741a684090ff923b63cd8ac491bf1b8456848db952a0cd456746c996fa1ee45c4467d8b22112c65f459b8f3a2c52276c3e50019128e2768552875f112c533428186560b72118c1a10b2e19f2102c5af1f5a1cd40768231094615ba01bc3cb05f1005e0cd8280801f178c5ee400d97ea002e006800b001e005c01b89270daa28fa01bc00b001a003c01b83af040a255a1d7c5a111b500de006800f0016254c3648335196e24845e28dc3075e23b405b86ed001a003c00589530b3632dc4908bc51b8600dc4788be10dc2237a1d7c3370d9100de007800d00162fd464688ed075e0cdc01b43af80160034007857311b60eba646cc8d00160034007857317ea236c4ab85850dda23c2808c7af0dde20fa807c55909d634a25dec18d177a03d2806c1670c4d402e27284eb0d4140260bc80cf09a1401e59985f71715401605a8542a00708447f94ef98b420d0c79380cd1fee048c093882b1df13eb61a18cef1bbe06047d650018f2a2d527ffc79516953ff634d86a31ff705840dc49a18c2613444d087e48e8712d43a187089ff328e43dd8a58805b18d4316802d15ad3fde2dd8f270c16069c6008f8f89d61892029ce7300a50dc61b983709a0f06846834d1f9a3e2c02230cafd14e23e3c2304cdb807619e44968889007a336c0834d979b2e2e2a7facb371686179c59a4ff392de028460b4ff19d2a004c4fd4fef809e3fb648684989fd72c945d286590a8131ce55f8c7315a93fa62258f5c9b3b367456a4d579aae2e2a7f3cb4916a61c545a64fe599aa15147f1cb1d08962db27f0cb43100a2bda683cd070cf13f7e1ba87d29fbb33547c0ca23020d3cae3cb8b369d87153c0c34dd18c921a6a65dc2091d85) (ReplayFast.packedGroup 6 0x1e545b9879915a21e5c59f801b170229dc58180a11632034402c8b2d0b222d740d081c307da03c45e286c700f107160508b1917822da20e1c40716ba2e143cc8ad100362e041958059165a1e545b980a10f861edc5a78b830cf618c433c86cf1435034602c8b850f322b443cb8b3f0f2a2dcc00d8b8101a20cac36e8eb313c608443678c1681b31b1c75940d1970a1e545b9801b170201ee367801b17022e140508ab500b22cb43ca8b730dba3ea202ccb850f322b443cb8b3f0f2a2dcc00d8b810b421b3c0e2807b1bda3d7c36380591d660fdc740805f09d603442ab4059970a1e5c59f879516e6006c5c0807b1ebe121c3cc8ad1177203c400681c503861b1c6f685a105d6096c14b87af039e01645d483f70fb2079c754883e80b32e143ca8b7300362e043cb8b3f00f63d7c363879915a207140e18487177203c40068297039e074412d8b030ca60bac36e8a971bda29dc06c80db090a1b0c3678b690b42028458c843b1d0239ac02c81f70d5a13ac272871100ae255c49d85570f8a1fec60a80a916ba165c6ac40d985f60c74178825b160501ee5c2879516e6071400d8b810d9e2da436e8a970f2e2cfc2d0879915a2028458c8a4d137a18ac03d807f010213cc28a89af090e191c2868651198e07e42b68ceb16ba2d3c03b80db05de0bb453b8597085210e422a87af007610ec3ff82cd156a25bc72480a9019e016c12a80d902060c745818f65120a074c08440d98b2e222c44488fd125a125470b85e501b2113a166c1e1062e33b4456822280f72e140e2801b17021e545b986cf0dba1e5c59f85a10f322b44050807b044e15b4078801b17022e143cb8b3f0f2a2dcc3678b690dba2a5c3cc8ad10142071403d800d04263acc55a81e1044e33ac53b83170b420fdc21d86ad127a233416680a91a520b247a785db0662199458184d1070a2e0a113c1c30ace357203dc5a1031e28bc006829f052e1b2c03d84850ace3e7c0e78b9503ee0fda0e2c01b17021e545b986cf16d21b7454b8797167e16843cc8ad101422c645268a05137a03bc5dc856d0a221b1c7298e4505ea2ad41da825b031e0bec19b81e119da2c0c0068a77115a238c1ee803b044e136457582a7149e339c6d28b5d1192230c31f8bb110b22d3c356841717220d7422481c483ef118c03081f6814302846a68b848143274400d8b81203e2dcc3cd8b3f0b561e74568902d103a19246d88c27014140b680f8b730f362cfc00d8b810f3a2b442d586f3152e1eec5a78b5d205a1b9c6138bcb16d22ad4581823b2067179c4b3502d96ba407c5b9879b167e006c5c0879d15a216ac3798a970f762d3c3ff8815103e2e0c58185e70dce2da44b38ab5205a25c449b87b916f6364c50781d10876335c5d489e70c4a1ef45e7502d8bce409e3de84e092cf0e1469e8c3512cd407e00d86db170127464e8801b17021b9c3d88d778f72269a4e8c7bb169e006c5c086f30dce274454b4c7f95a21e743678b7293a32da45968d4d170a31fc6bb8971126e274263fc01b1702409c00d8b810b561b6c5b9879d0f5e2b441958337156a31fc53b4d7780362e043ff8815103a35dc5c14d4d8036407c5c049d180362e045b48cc31a9a274280fc795203d353600d8b811a9a409e59f879b203d353655a801b170235341958ad1204b1e7480fc6db16e5353680f8b69156a2cb44ac8b5d0bc634dc58c85ab10fa1ebc36d87ff102a2dcc5c1879d0f9a2b444b88eed126e1aac0e882df1a9a16fa80fcb69156a2cb41a086f312b22c645ae8d378bc634da80dc0cd1dd51d562db87549f071b747c1402d959200b45624fd78dba31aa014c427083e060401443ab81a62e1216cc16304e60b641d54fbb8de621aa7c6c1111ded3d0e29a8c9b17b53c7e547844116ad0ebe7d28df70a820ebc5384eef969e2c6453b8ab515d6164408a4e9d9c12254e7eb850912a538c670481811ded2ebe12f85ef175e221a714ce2914ca3eec52f4e299c520c5c1898a849c532a8c18e8a7e9c133bdc0b081b884af2bd45328af30b22095a6e9c4650a0a01fc7fe4d7f9f122cc2012cb29004a2c52632cf1f0f5d095e57a8a651546095c57c4c118bc63a5a459cbe311652bc60698b2c9343034c5ae482781a62c0a17bc4b51e85034e41386d5204e0bdc5e580d30f623dea069c0d30daa2ca43ca87b116650bde81380d30daa209c17b855f0f62268461385a11c4a31924d0c827204e0bdc70c87b101a61bb436a86ef0dc21edc5788b2914e62bfc5738f6b15622de42d088c51fb6238c7528a4f01de03c44d08b5895e31edc413902705ee38643d880d30dda1b5437786e11c1216847ed843b1c622bc45a24bd594c6165c5714b458f2a2a72578caf103c23b4a578c79516122aec5ea8af093f72224082477f8f362cd233ecf8d1561197e3ca8ad681a71b543d880d305690e8e33e8a5c81a738a429c87b50dde1b844138bcb06620e8c74e865f0efe0e8462e82db168a04646e980d28eff0bdc1d186d50dc2209c3d886ed0dde38643bf465f8daa38a43d889fb0a7238a41d186ef0dc2197c1d086d50f621bb4608466996ca40b458a465f904e38a41988669098e0e8c5e585390f6a1bb436a86ef0fca108421383d50f121ddc0068d7f02ca1884271865f0b8e3bb4069465f874638a4198882717961ec43da86ed0daa1bbc62d810f0cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fd42b48527188112ee40884ba92371e74573486f866a404240cc62b17711e165738c4f0f0a1bb457547d786563dba3c2c78515d51eae40e886a8f0b2b6c56e8ae50f0a1eac2b9859114c6034c577881b0f5e1bbc17d834315062a8475089348f5731ac5708add01a62bbc2f687ab15b51e166358ae115ba034c57785ed15ca2b6c573878514c616443d5cc850e2a1ee45744785903637f479a44bb89762bba395c1b7065e10922e5c5771905082e10582f8873f0aec41183d7186e16fc624817f073d16fe1eb84df865a107a020c3330b5a010225dc0d315d5123635586a903b6110a229c1af0d4110e67c08542880300ec2cb897112ea244c44488af125e33542a08197015202bc21e82df005e32420a2c01d02890bf63e387d681af01e406b40b5816a2eba173cf01097507b63e3848c82db200c52d413b8a72405a077c2fd0f55031e189881880ef031c03b40d581de01da05fc0bf00ed030e06180768183030403b40a3814601da009c0130275004600880d482b3004409d40f3802203ca07ac01101e900f60648a170f760564324865d0cb605b47248a2f03da3d44147858705e6278c02181d10ac6159c03b87b10fde1ef46138425204200f422984a908721b8c26f403d984200f20acc0c90f7605640f682e703a2100417980f119161ef43fe87b10ffe263c2e585bf1046208440d803d8fe6006c5828a9915da29e458d8b8716be301c0d0831d007600f44b845bf8192172c00d85be8b9703144ac86588b7f032453b87b1170616fc3dd8e7512b214d22dfc7ff17022a5c58c8959103e00ec5ae84e1160625c40d0831d007910061f28a2e85cf334c2bf82f307ca3dc20f6c1ed0412334c20082f282b3032450b808102b211ec6f986d10b7e07b410b41598102032450b82e719a607b410b86cf02b10b9e064807f142e0bcc61b856b0ae23dc41f08505189a33fc70586e903da0b6c1b68cff015215cc3dd85cb0f622f3c80686a10ffe006c5a88b2f170e326c6ee40c9991a03b439a83d707ca0f8c1f082e7145e05b42b5856f1ee216bc064821717be01da064c1e909061e143d882db01921cac5e78e1c8adf11ec2d6856e8333178c0cc47fb8f362c523f6c1c314ed1e9e3dc82b48cb33e9432c8b248e97070c2fa46c783860d3234bcda10ad119ee0e185c68ca7207c5e545f59eae32dc58143b7876e33922f2c9f314ca2a141858abe8bb72e0c5ae8aeb14ee2c0c78b8ce5169d14365988b2315ba29a457a8ce5164913de27b8b2883ef109c0fb8420889f401c5b143698bee37da14bcbd515b50a464f1867500ed09162af866b0c5a09143f641f78522074a0e1c1f716e6070c2d78f588387070c0fb8b730f3a034456888151b7d070e0fb8b731eb207dc5b98c9701a20cdc4ac80d1052e2c0c0fb81c318d62d3c5968b830bda028458c8b5d1eae162406b86e916d23a5c22589131a2a25c40e88ddd17b60db466b8ab481af03b419b80331dda3eb406b42458f762d3a0e1c24515a207dc5e340f9819a0d0c0198f2701f2070c4bd845f1d8e3ccc16f41c38386326207ccf69068616ec674817f1732069c07c4245889e370419b85bb014207dc2868b3f01da37ac5cd824513ce144423280d113960da4768803319dd14360fb87a689b3033448d444f814207dc5b98f59059b03b47524245848a37aa14bc3491395089e096886e84370c1410d41458ba617440a2842d175501ae035806d0e9507de068823b03ee282c14b87bb169e1f1c1138dc10d9e2cb45b487b9134e0b3476b8b5d1b7e170c69b8b18859b36c46644297844e07dc14b8db114150a5e3dd8b4f16ba179c14b8b0300aa1b3c5968b690f722dec684897112261b6c74b429796ba0b3414b43f78b761eba166c7bb169e179c11381f7167e370459682cd0b861b3c5b48e970bea244c5138ab4859b089c6e08b2d0f762d3c2f38c4b0d9e2ad436d8bdb18663a5a113c7bd044d0a5e0fb8a0a844f089c3678b68844f1eec5a788151706207c581881d16ba179c3ff8aeb044e2f6c4b888c71b4a1b7454b422783ee2cfc55a86cf16d217d450541f78db603443dd8b4f0d9e1b745b48a97006607145c181f70ffe207c40e8b0316ba179c3de8aeb09c225c448988c71d2e36945968ef91569086e0f0809283ef07145c186dd152e1b3c5b480d100f22b442d78c4b0f722ad45bd82ff03c205dc49e88cd17861ef457541c58f6203420e1c3430b5e300477c869719d1042e61d82c88127024c5ed40d180362e0402ccb850f2a1e5c3cc8b73167e2b4402c8079866e16bc6f58b9b00f201ee4f1822680f316bc5cd84871bd6063c5ca4059970a1e545b9801b170201ec5c280790f2a2dcc00d8b8100b22cb40508b1914ee1644367801b17022e143cb8b3f1e021e64568832b00b22cb40508b1916d230e41b683a11706262433d810b038501e653b80a116322e143ca8b730f322b4400d8b810dba2a5c01d832b00b22cb42c88b03063a03445ae80790342020403e82131f3e256c06d81d1020a221c3678c1b038903465c2879516e61e645688797167e006c5c086dd152e0cac06883b500b22cb40508b1914ee164433585a7184e1b3c3ff882916d22e0c61c836d0386028458c844b063a00ec2c88a4d137a25c44bb8937111222bc47d885710c2097c10d8fee838701645968ddd18d21efc5a74079970a) (ReplayFast.packedGroup 6 0x171c01d85910dde0c7c4878915114223f4201862b0cda19bc24b810508d6036c2b8440398d6187c19e8fe70e261744255843907ae0f641ed87f71b3a002c201879d18722d9221cc6ed10fa171c19e84391c92362c212800b0eee196c3fe4439867a19743fe87750eee107c2128f6502fe13c45db85708263280c3768a270dde2a5401d8a5b0b221f1c18f8aeb18d63f9c3e48c53165602dc4d98441022a335421c832316ce290448789190cde067438e88a1111e174c6578103112204c256fc6fb15be2e563de882893672acc52d8a030dda289c37784411529193e32789b296571c7c38d8b66962f0bbc3654aef8c8e192c0064aeb8f8e274436a8a0295d32b741914ae78f7a355a56dc18515b62f9a3c0c8230f012b961eb8c8d073d2b7e3e389d115bb280c3e386d515ba296c6358ae71fcd2b7650186d515ca213441a8add13f637f402a876a95bb03ec3e38adf063e280c3768a950daa2b9442682c515ba06142d08fdb1bb610ec6ce8d2f131a2f4c4294ae794061b543768a270f8e2b7c18f8a9506f6162449a811514ea27ea572cadf152a0dec1aa87c7063e20445728fe70bce042c0f08b670e3629044fc88d112e2231c1f882c517d224ac471801f14061bb436a8a2714ea27ec0d08d850462165c7378e55004639a2572ca030f8e1eec6ab87950daa2b865b2871516e12b7e3778a0295bb3c2456dc7150f362dc2559ca030daa1f1c5b28ab3157b1e746ce4ab3957a2aca56ccf0114c92af63e389b71a5e3672559ca5b0f8e31ac7f385ed14ea27ec5b28a0306621bb451381390f362ce478086ef0df60c7c54a80b7022a00ec2a18297123230c44478e4c9543280c36a8a7495071e7c0c24a7596ca03ec3e3879d0f2a261c6ab8a0310362d943d785af14cb1e6c0c24a6385723aa24dcc331186126ce1ed878692db0ccc4b6432386462d5a37ac6f516ce1c844dc46f58e3a1c5460244039eca100c37a43238e2a2d6a18fc05113a1061659e871516710146191831f00a20bec4d388350daa37f42e288350daa376c6d88dc106ce06144d98a63021e31e43e283d71d65298e0c28c370f8926ce7bc847686470c8c54a89a70df60c647de86d50646014418f89a7152a1bec18c8fbd106a0bec1fb8a5b0dda289c6fe8c6b1fce17b45318b390aee26ca531c71503c2112c7ce8b3c94b72cac38a8b26944f2c5c38a8b12936726cc48a8bb1195a2f9a4d9c54108962f9a191c31f00a20bec4d38b6d15360c8c55c89a506323ef4376883500662c741fb8b311fc62f0449d8be31bfa2cc417d8b430aee15042a280a9027e1fcc3cb87bb17150c8e18f8051134e0c8c4e8496987a60f540064323906a1b544b48b76863f01444d3832315362c1c18f830506223ef46ce8ab90daa1bb45bb803312d220cc7d68e3a92d3326471d432380a2269c54a832315fa0c7c18283111f7a367437d86d50dda2d9401989691932346a4b4cb65134e20cc7d68d1a86472a5402889a70e2a2c0418f830506223ef46ce86fb0daa1bb401983228a4703342dd8dc11e4e20cc77543238e2a2dc44d380f7103620cc6ab8fad1e5d03de64c8fc080a3148c54a89fb063a21345138d9d0a4627ec54a83170df60c8c7de82fb134e1c4c6ed86d501ee3acc0288e13136615fc38a85a11f822dc2028c061073a01444b449b38a462a544fd83231f7a269c18b8a271b3a0bec36a8b650df61c4c07b8eb31bb6384c68e857e8df72acc55740f787a60f5400683cb07ae20d436a80f71bb5148e5138d9d05f6269c3898a9b14f60c5c18e832315722c1c7de86d5106a309c4d983d7112a0f541e580f792d2296c66b80f7120a15fc20185230a9a153c37d84f094b707cc7098bc501ea168463587c492d320d436a8061073a0ae4482896903ce392462689b71fe526ce53d8a9b063a2c1c4d383231f7a20d418b8ab905f6296c1ce89b294b7289c6ce8a9b14f60c8c7de83171572302475989a7063a2c1c41a8c2705f61b545bb8e1319a6168471d4a27944e2a6c1858a7a944f2a5418589fb94ea1c5453849f390723d94210841f036a0ae402d49e3a03a1ff24e8c01b1f7906161c7828d064a0f2c61882f1030a0dac14a81cd04d2311a0c2c9d1030a05624e8c0a5030a004a4d7c825191d263e2ce84870ad125ee0d78d26833f19dc33c84d7033d256e275846292b316a45cd4345836e20e41a24957816e3d0a414caeb052f1b5414b441b86561b6c36e85bb1b82033426c8ec90066048c1398f2719d203a402d841b037a20a45e7491b86560bc45e2818b1c7d1f5e195821105e22f143c2c18b01e914de67b893c89771514511810281af16bc06b429795d61b8414b86ef15d50a5e3c28ae7052e2b8c25d8ad9136e3dba25dcae50f0a14dc14b8ae30f622bbc73b84bb15ce2a0c3dc8ae90e2a205c3eb8aa0852f12ec54185370f762b843c28ae512362b6457580d310362bbc2f382970b7637046258abd04362a8214bc5370f762b8457580d315de179c3c286ed15b6246c56c866b09762a0c5738a63052e0c740d0803b0f362b7c2d089570c5619e44968889020a041c06d80a91d4a15624abc7b9177234fc06d89fb12e1246e57385370f0a1e6c56f85a10ca63dba25dcae70f0a12ec2d08f3489771ffc29b891b157a194c56c84bb15d62b8c61387851b8214dc3298ae70dda1e6c56f86491fb6)) (q (ReplayFast.packedGroup 6 0x29cc59480d316ee045418b86ef152501463cd805088ef11a42f68cd080a31ee42d385b30b7a1eec3358b0d166a2c8423b85ed1b9a014223bc5a71686034c59f40518ae601444754449903a1ebc37b886b02c23bdc1a381b887d7169c746431f8fce03420ffc34903d626dc3778ddb0b4207fc152c6d5106a0cc45de83d717ee0bc434982170ffa03d43bb885c83ff07ac36a8f7b1bb507ae2348acb03d61b540ff86ef150107fe566865f106a1e6c56285a10f7a03dc3d78297153e0bec80c41eb95962b3c1a48a6108d22afc23b82fb0dde2a040ff8ac91022068436a8acd03d61bb456041eb959200ec2cb81eb110e24ac08280db0f2a2b5c3dd8ac70bce1e6c33c8819158907ae0f588ec83ff2a0455f86d503fe201456b85c50b661bb436a88330f7a2fbc32486571ebe11946b183eb02fe28fc3ba86a283ff1b5456685b310660bec55f8a6113b6265c51087c70dda2b0401d85c503fe07ac443879515ae1eec3de8bef0c922b1c14b865718e6036c7af831f1c021194114855912e6358c22480a9129221dc0b580fd0e861aca0f5cc1b17f61aa43e6843b03d507fe55f81ff054a08944568c1b17f61aa43e6843b0bc2154a23bc6d50b2a2b142d08ea70f5d0d263768477159603ec23486f506920d2c1a18abf150226ac62b8817105220143de8b9e8deb11dc56584690daa2b3437a8abf07ee1ffc37780f91502205c54f46f5906a37f447644778b760cdc6e08ddb0daa1bb440d86ef0066148c691847715fe1e54584447788d221946e087ff102e2d1454944698f8e006c7de8a0303da1bb451344038c8e111a191c64b18f907b63e3805113a106f61948ec6811b354c3e840518c3e1f1c55e8403030a123c575808d037a01446f58ea317350146028808d0806061424781bd0c3e2bac50187c713f607b41918833080211a418f86490de9100602f852d09d63ad218fcf5f0866374a0f6c08d0f021bec3e384771fce014442688110bce06842cb8add1a7a20a44ba892f0cf218c4573408d8f8e11dc7f38403030a123c028884d0c3e314c50185730b4216bc2d38a5b13f60c8c29a88110342255c37d832b143619e404686310c5e355c3778a95063e1ef420081ec837b100c0c2848f00a2280c3e486ef1bd60cdc0768033024a048c0c1815d037a20cc3d747c98f021bec3e384771fce100c0c2848f00a2213457589fb1fb60c4c52d80b70bda164466a8eb1122620a44b88a4b15cd1e063e384771fce100c0c2848f00a22134501832b184e1bbc3ff881b10662a5418f80331aae0c8c7d686310bce27ec0d0859719b51bd63ca8d568cdf168419b832b1fb511de3e387bb0cdd100e3cd861e80a3187c3e3801b1f7a014420185a114c9100e3e3801b1f7a280c41a861f17962af2094c8351b821bbc07c40f78b422732028c0f714061f1c00d8fbd0252187c5758b2b14b631ac7f385ed00a20cf420183230f02289c2c48477154227ec3778a95063e00ec3e48887115a23e449581971daa385c37a81ff0f3a088c6ce885383a215fa3e4c7c700363ef40288a030dde1e045138477154227ec5b3871d148227e4201832314b616245758c6b1fce17b430f8c5317ae3354041879d015207046f38d9c8f031f1c00d8fbd0dda280a23bc71514921c8420183230f8e006c7de8a5b15d631ac7f385ed01ee280c41a81290c3e314c59585890f36112c69a8e0f121e24545eb8913114223f4495814b0dde174433b8903152a146c78e84b888071f1c00d8fbd00a22b6430f405194b61f1c00d8fbd15d631ac7f385ed0252280c37d84771aae1e041918ab308061c544fd80b70f7a21d465486ef00a11e063e3801b1f7a11dc56f8d5688071f1c00d8fbd15661c5452d8aeb18d63f9c2f68a03106a1bb42018a2681ef1f1c07b866f9aae11de3ca861e851327347ed40f794061f1c00d8fbd0f763f9c3de829701ee0a24191862d15ba061437d85a110f90a263e3801b08ee3ef207bca030f8e006c7de87bd052e03dc4fd87bb1fce04a45758a5b0bda0a241918ab30dda1c545138591089634542a081d1122625c46ee836d10ea335c78085c485131f1c3dd8fe714b617b4501801b1f7a1ef414b80f713f604a430f8c53165618bc3198add0b1a1bec376833d0dde289c50d8a95063e023401d840111a20a241b686f505b60b740ff81d10152088c4598fe481ef1f1c3dd8fe700363ef450188350c3e2bac02a86ed14ea296c51387150bda03dc2018ae90df5187e5758ae08873149c3c0413186720aec1eb8d17135e278c17881af038d04a63e389d115d61f1c0948131136e2acc21c8d9c88ef1f1c4db8d9d15d62acc21cc7151f7d04c60948aeb140604c46ed85a115b504c619181290f8e200c6ab8d9d02621bec43e85a1150504c63e388031aae2bac56e87bd1ee504a63e487ff15d6280c52d81310dda29d4513871508962dc420183230b1203dc377812888072dc422586ed06921bbc019813f0152151c48a8bb101ee214a098ca5b15d6280c4fd86ed0dde289c54a859102621bec2018ab31e021c54225818516e2337447c899a880727ec09886fb14061bbc54a86ed144e296c3e48aeb0f8e0c8c4018d570872100c48c443982621bec52d8a030dda289c2c886ef0f8e2bac6358fe70f92314c2a18d3501522d9c4fc8a4108ee1c740e080828807223c3ff86ed10fa) (q (ReplayFast.packedGroup 6 0x34443de8829004a2d742cb87bb169e179c5b981c31eae2c0c0d0831d0f362cfc2fa84710732313406d81051e9a221a1ccca1703d2120c2d08cd70152309c1cc81070fde1ae44458569087623f460f44718e822e140128b5d0f762d3c2f387ed1632165c5b98b0303421e6c59f831d007620a45bd8745038629344de8a05156a3bbc6f8857b165a163c7348971038216847ed80ad0c6623ec2388f948beb17d41958ab48af71d045c287bb0fda2dcc581879b167e0c740e18eef0af62cb233fc0250ca60cc41eb881f0b561ff434982f301023f6231cc0a90c71199e4b48f4f0019197e36a83668c730db414041f7874207dc16d461f817636f22fac7ed10522c0c068802516ba38cc59681a1070a0b143e38a4d137a070c17d80bb169e17d42ed88d10bce339419a897112ea25dc1608ca907722a5c1ab85a111f624bc42b81dd015202cc4af86e70ab2087458c843b0b2e08c424a8e690a3a3ab22c7c3851952163c5a7861d8f7603422c7c5e700a22d722bdc5a10af6163c22e86cf1d49163e2d086cf0dce3f6a2bdc57b0ab2279c71a8f0e8af7116406a8c7e8af31ef42ed424385be07bc4c582dc837f18b431a81be81771f1c3c780251991000605d80010485154631c863d10e114ce0e886ac89cb216c1d3885b03de1394170452588b21ae2272c85b03de187439985510d71127e07d840b81a61fb2204cb4f0f5a1fb21d6ce350cfe3ae2161ced91ac6118c2ac405181a20096012805102231b840e1405182220144012865302c31b3c3708d1082231ee401280510dce207436786e1022219243de816110ca1db474e41618c92009402886e7103a1b841918d051c1214147fe4111804a1b3c3708b73004a1b847ac402580a220743dd840b0a4a1cfc0888819004a3bfc5df8c270f5e0d041d687b90f7a1b543b3876510520b0c80e87b1134e1cdc24f8161165a29dc59f857b0cbd05860b0844900c210242998ece893f207401280510f62309c088858e88131024568444980b63aa434d84e50aa5102620487d506ea3b7a204c97112e624dc4a486ab0d52074421d855905aa09e411c870b0af10eb6012881d00a2127a012c819022214942058051103a1ef43dc87b10fea20a420484490ebe1d7437787730eea1ddc006869b0d4606b40d78c65075a1f244238217039a072413c8ea90f360092224c409103a01443d785250fea1ee440c87ab0dee1db41a389530891127e0888e3c853f0a7c5dd41118c9201442b586670db6207402885250b0a1ebc324861f1a0a127c35181111ffa194c6884667903a014429285850c921acc3b3876517da199c00646b3903a014429285850c92341428984490c3f1ee43b645858c921d7c3ae877512411496028881d0f7a149477f8bbf184e187c2c286490ffa341443286570ad61b546d645858c3e149440e8051184e2efc20586b30dea2b542c28ac303d71ee40f58ad08b0b2b145308ac10b0a1eec56385ed190e1ee456746f5903a01442928c270d662b140698dca8d6720740288525184e171436a89d48c3f207402885251dfe309c36d8bbf0b8a207402886490ffa34142b5849f03163ff2292c525081220743de882908160144359884d15621bd457f885d167619245f687fd0f62062c37e8b770f72112430f86ef18ae2a4a42ec409109a14947d946f588121acc2928051103a1bd43d7484d8d66207402887af0a4a102442686f5868e1bdc37a8a3f0b8921362928d3b0d662074028852508121ef442e86ef1f762134432c7fd0dfa38c242ec40b0d66149420487bd10521bdc06987b91dc620ec2348c571a711ace3d886b2909b19242e246b38f721bcc02886ed103a1ebc17d840b134e2a5c55a87bd03c21aac49e88cd1a9e0b22292c409103a1ef420580510f721ec43d78bcb1b620cd429283e30ffa192435948198dda0282359c82917960cd43e486b30cf91f2659e8b430e2a35f2359cbcb10521e6c5bb8aff152611a462b4525a03a278c1f2800d1ffa149c29286f688131ec440e805108122f2c36a840b0d661ee44d38b030f7a20a462b8ab48813102437dc6d515a11ace36e86d5152d1026172879f0d661b5459f881d0db6014436a87af17da19247d08f8d08111ace36a8ab48817014440e86b308161bec3fe86491672194c7c846fb8d662074028865315961bec3fa8d2f0daa1b6c3b38ef70f0306bc00646fb8816207437d440b8d660f6480e83db001a0f5c028881d0f5e102c28285691f551bd61ec83db001a407402885270816272a359c051103a1acc37a83e307ca40740068db116d2149c7fe46f5903a1bd437dc08113c61d745b446f58d66207437d89e30ffa192459c86f504263c2237ac81d0df61ff43248b3915fa1bd455786b30f762d243d88b6d05ca01443d78987122e2c9c6d889e300fa0be471f80f51e1e155c2ac861119822da237dc6b300a22da43af8757001a2d941918d1a8deb20740288c270d672da436a8d2a80a31ef402845bd9dc2297c1858a9e8b2b29fc5468a89022a297211dcb0f154a2c2c08a8a66810717b404140518f7216cc2de85730f7616540288b730476197e59686cf169e17b458c8b7b190e2da22cac0510daa15cc2d985c10b7a20a43dd8b4b0b2a2ac406984f716522c545bb87b90cbe2bfc1ba86e116ca187c2258cf08cbf1bbc2e085a7103a0cf434285c48b2b) (ReplayFast.packedGroup 6 0x13dc36a831e8c731b540e145af8fce1e5406886e116c913de0a487e717f60dec3ca8b2916962bfc6ee880316b21dac1f582b484b30bec6b64149863e052436a83f10c721a9c46282c506aa1e547d74149863e2fec52588a3077a31140a48bb509b6201412c813f118a1f1c2d78bcd10d2253439186ff08d21b34339853918d61e5427b467397f62ed418f88a3077a201412c8a4b09b604fc6228149118a16bc5e68869129a1c8c37f84690d9a0dec16580a90bc21f9c3ca876b1a522ca22d7c31f062216bc31cc6ef063d16be3708a90827f2fec00d8a51027e28a431c85af149918e652c8ff9004a3d6c51e45af827e28a400d8a51118a16bc3778a188b5f01a40338065009a01240258da514821b342d7413f827e28c400d8a51118a293431c8bc30dde28640f086728d6f29640128a3c8c7301a40338065009a012402586d514a618e4359c79514b118e602a86ef142a0c5c50c413f827e163e00d8a50827f04fc5eb82c50b1e18e451e84090dda28b469a86738dc2290231cc06900ce019402680490096009452c85490b5f1e54529458f8a7231ac2a4c6d5149904fe29c88c50bee17b451e8a39003629446358549015202dc50a813f0222290209fc8c50dba28644c68da505f628a4611813e8a9314e4635806900ce0194026804900960dec16786cf180a078436e8a188a6709040fe451b856620e40db8c0f084a276404b44fd8e6a3bec6ef44e78f76373a254c6ef01c512561e0835c8757167c0d38e630ab2279c021807700b611e41d544838da224fa227c7e50d6e033c39941998c660662226c0ed05f2084c00685a90645101e38f8d1908990b46489840881270784188809281c70b4407143ab89ce12a2168c6ed17090b360ba8ff2850f0eac6c040e38d6600cc16880e30b5e0a1c5998f931b8201e41668cef1bd6279c7338ed08757034c203410d821a3a92143c0e305a214e41d580d7056a1b3c14343ab81c6399c6fe4287953a2dbc29c82d10756113c5b18b1f0b12038c2d780330a3634cc5c28abb139a3eb415a40e387563e4c24180e31b9e39ea071c0e30662120c168844f17162ccc5b18b1f14fa165c54e82870f261b845b7867316662aec36a82978b1e15fa143c48305a2113c5c580e316662a7458f8a7d00762d8c2cb8911110e0a5c1438aba852f0cc418b80b70206152406d8913186225c46658828850f038c198848305a2113c5998b63163e29f42cb80d10a821b8436a891516de15fc5d8853281c7120c59982d116c62c7c53e85970abe2a7452c89c714222c245c280d3171636042278f9305ca1b845b78e7b052e026618e81a10076165c44388ad11c623e4495825f0dea041c0cb84951bfe19e404c80e309fa147443f888310c6219c5038287070d0a5e0698b8b16662f5c5fd8e33180e2aec14b87c316aa377431c8cd489072a7458f8a7d00760b445b185970b423e4c241856d1ebe036c31586fd1612068437a8889125a2e140698d810cf217846cb8ba90dc210ec61646fd8b421bf2241cf930b422a7458f8a7d00760b445b1859708d6120c21d851b1d4a036c24a8901111e1bd458486fd9bb62e1237ac1a1063a0412241c51b0b4215640548ba90bc23e4c54e8b1f14fa00ec1688b630b2e19bc7ed87af0ffe373c5b786f701a60a245c58b0903420c74083888717f6350c6038b7f0f820a5a144c5a10daa0a22161c5a11ebe15b40c682c285a32e1441986f50daa16cc37e82d0884f14b424142d18d662a7455d8b850dea1b845b781e101a62e2c36a8b790b6620cc2138b1f0f5e0bec39b8a7d1fb600ec21d8c2f0d5a080449e8bb115ae23344b989b7131a2c2414b83850f820b4423480a90faa17842ab4737970a1b544198db113fd1bd65c286d50dea2e1441984270dc231b46d882b48deb2e1441986f50dfb309c4ff46f58b4e1ace28d876a8b1f074468a451b8daa2e1227fc6b90aa607442f082c0892f06bc77e44838c223ad2213c6ed00a10e6601282b4804f20ac19e83a1083e109c0c08027037503e636d80f8846b3d5c489823480df0c7c037417b83863ea2037c06f17090386070817a80df1ec403741f78ef207dc1ea8e4880df18745bd8b8307321b7454b80a11632120c06883990d9e269c3f686cf0dba00ec39f87bd1052009435d8b69169e2d7469b8597165a125c037823f051613fc55a81771016216449944ff81f6207c43e833d0b422cfc3cf8ad107ae30dc3eb8ff10ff9125e2f3851b0c5e12d427f849711f22fec45c89451bea1f52037c02516ba179c52689bd140a1ef441487e70e9a2554037858f126625ac6c988610faa077c1bf88688b1f1ef4414812d004a2d7431985e70af722842e944e18b663bfa241c05107321b3c4d386dd01423d5c3f68b8316322a5c5b48b4f16062d7418e81a10076165c69b8d6b0bce2cb44b88975111224bc082867901b618ac1228bb9167d11c61a185bb1e4e406a1cccb830e8202840e187ed16f62e1458c8b730f7600945a78b5d0bce165c68887bd10520e6437b8b6908e23d5c58184e1190e0dd44b88b2d0f3608a449b8b3f0876364c2d08fdb1752279c0e88cd7179e1892238c73f0ca60f5c40f87fd0d22158c7ac43998e8234445c2802503861cfc37483990ca60cc41eb881f0ffa0bcc0c685630cc2020434943998fda028458c86e9152e00ec5c18741170a)))) (q (q (ReplayFast.packedGroup 6 0x6048805700022e5c0a7413f90721caa042cd61153100065fd808508d21bfc462837b059e1f440a884db029e0074164809100ae04fc4518c1b003622ac5b586d90dae0e2c54c8b1b109621a418b887b116e2f0400040918122053e02b85208123006c5fd8227010a1c4c1a3814f0dfe11a41bd87d10bc202443dd8057118a39d421a882105f6071c569830114f206dc74282599b1640720e3c3d705e21b34462890704b2167419181c6868f2fec11380850122015c1a3801b0f7211a41f3840917f60dec11387d10f76015c00d8e75010a1ee423485e10122231421ac2cb01521b347668906881339c41898a9914f21b647c2890687cf015c3668502868f015c7e54227844e006c02b809117f60dec38987d50bc21eec73a8261120e015c36c8a990fce015c60d86cd16d605dc3644261904216743be8dd0844f02443dd805717ae089c3ab875d0ebe4074006801b120e140c7c280f114f22fbc2b58e75165e15cc650424d8b5232d2071c75f203a1d7400680e30d71089e0a7809100ae09841268227147e241a113c09110421eec02b88a317ae0ed41eb83e307ca1fe4405800d047a13cc2938347120e3e147fe85730b3a16947e5880f1636089c6588b2e878328244e08ba2868f2d444078af8849b09840a7809107661b6437f809110421eec4628bfb18360dec16286cd0dae11a41a387d51a4a17842f685f10be60f043fe89e30c9a3d3c72782131b320bec17c8bc31c82093421a43c1827e228c1da83d707c60f944058c45001a08fc11e812d09e6218c1138ba1101e27821d9c649147e06c61f183e5036109860a786ff012220843dd8bfb06f60d541308649147e0ecc36686d908d20d1c3ea85e10bda0f04204878b012e1a8420683e68813024451f83c10c92015c462837b058a149c29688d31f8e31845c78bc3059602a42ad84348783024402b88c5058a193c0c58b8f17de10d45e143b380ae140a1a3c057118a2d445468c43169109664108347203a277c34086870d1a155c12c8d8a868f20843fe90150872149c15c840d1d521a82130c0570a7d053e02b87b900362df2071c821035e402c3dd87770eea25ec35086a30a964032048c0571966015c071880d0782024413082fb17f60dec02b87bb01c60d1c2f387d5101a1f1c6108edd0ffe0b141aa871b0e3a053c20e8409084a107c0af82730765102617d82c505760ae454c81f105fe07241788ad2829f053c02b8b6b0f76038c1a38edd0ffe13cc3ae8227076a1ff432d8b410d9a22c2113c0571382282409f88a31016311411f812b044d02461308bfb06f6015c3dd80e3068e179c3ea8713029e20345b589c114121f1c6108edd0ffe04fc45187b916fa1c6c20484f3092a0ed44058c45047e04ac0968090892b1d743fe865b0d9a241a204c6b90dca129454c89df05fe0c5c0068ad318ea29e2130c05701c6203413083c18f722df2130cbfb06f6015c3dd80e3068e179c3ea871b118a2f0c130880d1382282409f88b9114610245978e0510c6139c56984950c6618bc5d083c1047e202a24ac5d1190212d424a44e797f60dec02b87bb01c60d1c2f387d50e36231440689c1027e10245978e05059602dc53c80b1029e2dac50487c718423b743ff88b909ee18ac2e884b71c5e139a27bc32f07ae31843fe875d0c451026462837b0596015c3dd80e3068e053c4068b6b1dba22e436689070a06102472880b30c5637b453c44098f8e015c0718c21118a2f0c5fd837b0f760d1c2f387d5029e20345b58edd0d9a140c1eb871b04c2270450487ff027e251445c88a310c6102438284b706c602540ea84e78dca2a62204c5d70ba204b4315862f0ffa2e8439f89c2868f2d444068b46829f1eec02b814f02c3006c5a8414f8d4e2fec1bd814f0bce12a20a7c0571965038e3dd805717f60dec3e8801b1b45015e0b080e317f60dec2548161004a0d1c0a780e3068e058401289ef09ce015c462840903fe015437782e50b7a2f0c4c687330bce2a32204c6d50f8e0584012834706f6231402b84090ffe17843918ff50dde13da391c5a11a5209643d744f781c62314162879b1ed5139e3dc8160881305840718bfb0812021202bc05702920d1c0718bfb06f61f1c01287f309531f54204c7b908d10d1e3dd816180ae05262548b8481c7015c27380571b9e00940718bd7058a1b845ae86cf08122dcc59685a11eb1038e02b8bfb02c21ba407187bb004a194c3708b0316ba3d6c5a7405789ee015c0a489b7068e1b3c6c343478e6e015c0a4883709ee1c8c2d988c50f5e0d1c7a28b688e6f015c0a484f7136e1c8c56883010fd90526391814916051c8e36a8149114a015c27b86d50dfb26dc6c345bd858a16f4540830114b9015e27b8149118a0dec18f805715f620d437e8b570e660b24391831705fe29bc6e08ac88e670784391c6ef151d1bf6370831e80af0c7c3708bfb06f6200c3e885e1010a136c3898d7511a213dc09f88c508d21bfc37e8b491362253c13082cf0152015c2ad46fd97f6200c04284690dfe0dec3e884db1aea234418f84f7027e0e2c37e89a910d2212c45b887b0e66078439147338a72228c462837b05920b3c00083170e471bbc54646fd97f6200c04287bf08d119ce36a8c6a89ef19cc27b8c6b0da31b54596467389ee31ac462837b0daa1b743f68e5b152d02ee36a80ba89ef) (q (ReplayFast.packedGroup 6 0x53e0418119044e011c2618dbd03ca079c3ff87b903d206cc22287bd1d5217840e88a3f1f960a04297801b170e2bb47de814f06ea337a0d9c1190106089c02384c30c9236f43ff81e7039207a40f281d104c20a4c296852700b60ff421a869f0366057c0ae8350886b130c3de87bb0b3a006c23143fd80e61e4400682d38ebe28fa149cdd10b4a1be43ab8a3f05031e2c04b82bc84c3089c0238dbd0986020c08c87bd0c921ffc0f381c903d20794130873d1d8a14b45e78dd10d4216a40dc89c900e60d42023c227086a1ffc04181e70e4a1ecc08c8227039207a40f281d1002a1ed414086d70526011c3be82d2808f1edc3f2899505b214b427884d1008d0a4e265850b05250b4e36b87ff02f240243b986cb08d60b4c0d9901300362a647e88b1b14f2053c60e889a85a71a942b086a085031ec411388aa8233089c60983fd05a6089c04187ff03ce07240f481e5002a1ec43de82810eae1b5c3658489026e020432682bd0cae1e2c3dc8ec5088a10e435085c902320ca43d44463970e39d45828b8715da0dd45b58b8716fa3ef466f8d92887302043ae8527057a1a6c222878a87fb089c21a8dbc85a7089c1fe82d3086b1ec41f442d38ffe0ff404181e71d52089c0e481e9002a183c200872f0fca0b4c29f840985ea1e1417844019d522f74765437d86fa154a1ffcea907fd0ff604181e71d520ff41ffc5b117c10ff61138dbd0986020c0f38ea90ffe07240f481e5002a0a043ab86cb091204dc03f80810c9a0af435087b91e961e2c76281b88503241c113c08303ce07a40f280250292089c14083fd0f2e3f821fec0250ffe169c7bf43e196da2c7453d8b311fc6164468a437d8802118a140c0250ffe1dac39287b301a6326414085a705a61bdc3f28d5b0a521cea113c083004a1ffc0f381e90daa40c43c787b30e4a089c2d387af05a61f946ad873b09d23ad2113cb3f0fae372a041cc0d010609647ab82270daa3ec212ccc0d0f620a1a113cf57021f1b545bb4083981a0f84024800f181a0a1c3d88f570f7a20a43dc87bb0ffe07240f481d103822f141958c270dda043c1f385a10fe635fc12c8f8b044e0ff449d837506fa2f8c4ce8af901062bca12cc2591afd043e14387bb0b76043c3f98d7f05ba0db41fe825984b23f8c7e243fd88d2337c11343e7978a3acc1f280f487c31e745648abf10220efe56880d315a90e2e5638acb159234dc56042818f5e16ac37b4259850e1eec49d8be30fe635fc7ab8b6116da34d43768b1c844f06ac4088b571b262d6a0d5cafd1b262c02090c8231b1503ae0d580eb024108862d68568806320940db82590941003e0078280805702dc25d400f940a003c36a89fc801f0a041108281044e1e6c4f6879514221e744ed8e19139e00944fa87bb13e227e401889d300560bec19589d703c239f400788ad1cba27a2015c2810f2a284401289f50f7627c43cd89ed044e2fe43d789e90b56178c4f28d3517b200aa018c2810dde2812015c79b13da0a04113802b00622fe43d789e90ae638821a5cc9906562fe42bf4347865e0f5c6ef42ff8cb61dba14ac6470959089e113828180362822113c2270f2a2842113c81b140908863708a0484032ad42de8eee82cf36ac556408b8bfe36ba024c01b14a2012450c86ef14990226293800c810f18442674069904a0f5c65d89e280cf0e8447b4065864a1a1427b901d036e131a024c58f00920d1a026c5bb1bda33bc0c18fb880930124526404b816e16446334049840228a441a81670112089c50e82810dda28b40248e9b148a10ec6fe8289142a28c463580b71472319c5118cd480930194033804b00d2012402682011452089c50e88f91202000445a8a25010e288419886e107960bc460281f90441021e0328067009601a4024804d02ce294c045808705fe3362140c06500ce012c0348049009a059c52985731bb60a02113c06500ce012c0348049009a059c529822705031e745104227840228a40328067009601a4024804d02ce294c11383d70d65089e0328067009601a4024804d02ce294c370833d04323acc6048227191a03dc16642278f3628d2100c06500ce012c0348049009a059c5298219011602241f8834b0716287410082fb063a0c1450a8a210dda28b40198523146231ac51c82271bba25c44bb88fb10ae0fec1da8c8d07cd089e1828a21063a285417d816704320db41ba8cd7144a055c1f08a590f2e28d427e81c90e6908061c58a1d0696059c10c820107fe0ff41b68375076a28940ab8a21077e089a0abccd705023acc60481c9042e1594787829506d61f0c0ab801284030e2c47288fb115e222450e806500ce012c0348049009a059c529808b010e0224708822503a207e41008a2106562f1416f80db015203f450a86ed019a1cd45168a3107cf28d42bb847487170d2c10c82c506220e141ff88e5115e1b8473c4347868e29521a5c811100a1ada1a3c0d314990c0622d855c844f1ef452c422183c2022c0438220838f11ac4d141678036152452840918a3e19e2042c33b181d015e1a580cd1d8e3004305855902ce3e3a000c09101a2006c02b8001012202140f08b9716d50006048805700362e2400089b4829f2c6c5b58bc1165d000602b809106f6231416482cf0152000400d87c7119e12bc0a78a99062e29e46fc8c12829f024402b8d61029d) (ReplayFast.packedGroup 6 0x32545ae8539174a26b440d86ef151e326453786591fd600ec18e8c85122a02d438f872111fa013c7f64623956a339c31146f5821e197e3d8865e8cff197c08743a387462a1a32fc0d301a118ee08780d300a1164e41981c28a97246c74a4109866201442d0854b01e2392431d856902120f4c58b88950ec2357a084c5a101e218ec2b48fd506622f2c7a78593001a03546c68455120a3d9402d826f021118ee12d89851d6518b6027890c87c3144417a818f145d043e6dc8a4710be043a175c67f0f720f5c40f80250df10abe0e48216821f2e0c08786d51bdd07de01d86f4821f2e0c087875f11e21d7400686d5103600943fb86ef0dc2210470c80f117723024157410f9706043c36a87bd103600943dd86ef0dc218b43fc81f70cae386417587f3055e0f840e8834a85d72fe41758bb88c5b2e0c37786e1021e1b543de8829160e206c01287fd11e218b45b68a9b1c32083455c82af134a36945fc866f1192051e21d8146841b38641958c0917f208347f9462d97061b5442041f797061b540fb8b76848b03cc6b18e9483ef13b441d410f9706043c5c1881b1bfa1aec0fb85a105121b8432984470aa107de5c186e10f7600943f98b8310361bbc35d8dfd07c20abc0e8834b1075059e7458420805b07dc399802d0fce197c31d402d8dc21ccc0a487bb1b52053c016872b048a1bbc316853501321f1c6db84e712e224dc48981771b26059c0e8833d139a0b7c376857301523f92399c73303ee053c39581ff0daa267a399c6e103ed1cae3dc87bf0c751bae1ba8b948c6b2d640c28b3a8c5b2a3c0c28a8a848b2d6c59e81858c6a18b40a487bb0131053e3758245029e052437586350daa40a20a7c6eb029e00b43e387bb013218b42f386330c5e1ef4414872b0daa1bb437786e10f722cec5868a8b00662ce427381850f92351c4b889771642222442b84710f3a29ac2cb8575807639bc2ba85648e570914375cb371bf63e5a016c6eb005a053c4088b3701761e6c7d8402d8dd600b43f48148805b1bac3dd87b9013200b459b8b3f0daa2cec37686e1161a36dc0c28d3716421e740ff402d805a18ac39587870dd61eec04c862d16b91cae37587bb013218b47cb46f99c960cc437982a505e20bcc3b6902e805b0f5c3cf802c8dd7006c241459987b6166235bc843115612145cd45bd89021ce22bac881086905860b08099969e31bc5468099155615d457c831101322aac0698b530d6e1f9c63785bd151915d604c8aab18de2a342ba8a6d062e034c5a986b70fce16f62de8b490f7235045a685c9931a2f4c0bb45758d6e3abc2de8b490dda2c3c35b80551646112c01280d30fe631bc5468099155607845a385751669026635b881b0daa2d2c04c8a6d19321dfa04cc6d516961dfc35b80990dda2c3c2de8b4901a62d4c01280f70f722c8c3f98fe708961aa449d8bb117c625cc70687d501520db469640998daa2d2c2de8b4901a62d4c35b881b004a2d1c6378a8d13522be440886ed161e172441486eb158e309c37c8a6d0f362cd42d08b230fe6112c6038bfb01311c8e15383c08df32be42e4882918de1bb40198b0f0d6e00945a380d316a620442de8b49103611c464c8b230fe62cd42258d49180d1bae36a8ffa8b931adc1aa85c88d931e640a4449792ca149c2968497001917ee40185fa8d6f05247ff86b38daa0342344c0250d0915465d485511a511a1e40d86858f2a0522326c7970291188e05b8e1a8c171b9c3748033009a035a011c261004518060d08cf28b931f9c6a045bd8dc22d3a101c4351152080a2d6c0632045163e80488448b0b371436188a68acb068418e86f51926041a119c23f047a0bda0fbc24516b9009e069832b00ce20ac013823303ed15466128ea48a9715ac5e28c090ada063c67c45498b6620cc613452b80ee159471f444789d60b0e74082c2820334a45d480a902023a9201fc0cd10b61f8c01f433f8cb6111a0f2c1e51bd100fe19f803e8a530c9c76d452380ee155a290c78f004a3d5a122c245167d147e30d872f08b614aa285c1790fca216c15c802889ff033419485a3048511ce239890489db0f8c27644f18b3a2fd222fc45f09e109d613a801503e513a622d8e6289cf11a43e6432181da0c8478244e390463432241cb5f16821a2431687bb16a111e622e862b16be2e1c2cf8e630ad2279c2ac856b09061b8c375862508f22d442aa84ef1e1e18c435c8b8903d21ef455b8e9315da13fc07684db9b4e2a646a28ad2899710e411344bb9632034c58e43c187fa089a024c0490781003e00780490aa10266024800f0131067e0078049033d0bde024800f05ed1236024800f09190516007804902890dc60248370888701240078442894b01240078e2c80330124007801886370124007831a812b003c02480948943003c0248f148287003c02481428013003c02480088047003c011414b8092052a24ac0491ca90f1e024800f078d11d6024860088c7003c0248e1e888b01240078dd68007003c0014439801e2eb221bc00f00922e8221ac00f009221c21fec049001e21b21a8c04910950a4e0248868809f012402742618092218a113c049195d00be024802e837f003c0248c80829f2bec0df8af68233034c56840838e22138c21b404783d207943ff8083044e046402384c31b7a053c3ab85850b4a1be20d9c4650ad1))) (q (ReplayFast.packedGroup 6 0x244c46383a303c209145338ebb018e32fc1f58f02848b110435780931249080604c85ed0402139a0eec23b013217b4116804f0dde07540d8813b0cd6264c5578aa514be29fc22585910076150448a891311fa25c46ff84e71b12377426b87210932242c130837f03b908ee11685390ce508b611d81d5036204ec116423b827607540d885390f8e3f5c04c8a7716322ad42f680b70b221ad47f28469122625c4100cccb03bb1f0441441d583a6013c2c98db083a7013c01280d1009e00945f841b1809e00947bb416f8b8205ba09dc6ed00eb014402740738732013e03980751a221bb402740bb9022301a027c2970f720a5c03a80730f76026402786e108d20e2c3ce8b651a6e2c5203ac07500e61b5450540758dba1b3c14b80730c7201d436a881f0f7a1b6c29c80bb067a04ec3b287670d8623c400683db0ae2334c0bf81d3084904ee19e887d103e1b6c09d81b111e219741ec8f6d0d9506c619e881f0ffa15c41ed82448277121c2428961202a1ff205dc073052e1eec10040758f8e0a5c03986390daa17943dd857880e701cc31c807480e701d414b80bb01ca01cc09d81b1103e1ff209dc539052e01d405d803d0dba157c17287bb0132013c3de88290db63e940ea40738eca1d9c0068a0d00e500f67e488f104fa0cac36e8c091d6600f480140bb80ea0a5c02785f70a72077409d80bb0daa409a05dc1dd017504ee29c829700ea07743e3813b0daa148209dc539052e01d409d81dd8ca61b6c2e3413b809e17dc0168975125e01d436a814482232fec2544075827615cc03a8297009e17dc0888be703ba08ec2e190010d5e244c4b884a88477077414b813b0ae601d4016804f0bee14e42e382351c8e204467981a11ea629ca11ac6f305d5077603a829703ba08d423b867c846b0db419586eb1c8e0f5c40f84210d1630da0eec13b00ea170c800813b06da01d40888be7052e15cc02785f708961ef4414837b1a2a33ec33e4111827601d429c81110dce171a09dc1dd052e194c09d820d8dd62c0a0eec13b0f8e0a5c03a86530c3e00b43dd8099009e17dc6ee8975125e05163f68c29160504ee6ed82970f7a01d414b881b184e3a8401687bb0132013c29c87c70dde36fc71486ed0c86095c408814480eb0b9414b87bb0132013c2af82e7041a194c03a86ef10361ef4376813b184e07544144075852e083432982e703ba013c2fb85390f8e187c03a86f304760cac11a857e84772c0c14b87bb009e17dc168823a80eb0a5c10686530f8e187c17381dd0f76026402785f70a723e9458182fd06962ad41d78c3300e90d2e14b87bb0132013c2fb86eb1bba25c44898543015237a40f2822b178a3acc06a84ed07c6120434b42fd83ba1bda11ac1d116061bac3dc82fc845b3ea455a420d841a0a5c40f881b0b5607743dd8099009e17dc3e387b908d208d2106c5ab05ce077414b820d06960f5c37b869118ee03c411685bf1f3233f21a5c1dd0b560a5c3dc8469041a1eec04c804f0bee1f1c11a420d852e1ef441485ab0ae60b9c2af82e50f76026402786ef041a196c32e85630ff2214460481d4841b0a5c37787bd105216ac2b982e703ba157c17287bb0132013c1a58c6107c608340ea434b83ba16ac14b86ef0f7211a43de88290ae60b9c2af82e50f76026402785f70a721f1c19884f30eba138c0ea832b069607441578bc51fe6011c2738a1b12e225dc49b888910ae06ac355819914e22c4c2ba8a9083ab14e43e38e2903a90cc6276800d137603c410b8571002a119211ac23518210b9e14b8e191036070a0eec29703ba3abc30541dd8dce1ba40ee86e1052e1eec53b8b030f7a194c1738ab51dde0c5c54b41dd8dc207743748a7705830c7454b41dd8dc2013c16081dd0b1a1fb2160c04f0dc20a5c3dd80990a720cac01e87511d6620a41da8ce514ed08ee69e8ab483bb013c40886e1052e1eec04c8539156a255c53b41d584ae204429c859504761f1c12b8ea10bee3c844b8897512ee244c444892f10ae0514601854119620664317843d0aea297c1608e27111a12920a2c5f7028a388c67941458bee14e403a838519563d0c4b8896b0216297453380b1122622840ee81d5196205142a04297809e17dc29c8149100614d402c879506620a5c39586b318d61e8c57f8b4b15622a4c3188cab12ce29cc3058b648e571bbc02c429780b21bbc02c86e1009e05243ca853500b21b542fb83310f462d9419586d50a721bb458a80d70b12112c14b43318f2a14e46ed83310dc220d437785730dda1b545b28a93162a1e8c2258d311c3234544298ab085a30b444b846f992f21faa2a2c835163114d615a81490f321bea027c04f16b911de1bd8b94809f1bb402741ed8f761932027c04f16ba20d40f68dfd08ee3cac0a444778f721be429a8b370c9a2d5c29a8b3716221eec23b80988a6b07b40278b5d106a37f20f6cb5d009e151455685390cb22c443708835139a1b543778b57174a171c63585351a2a32140e881ed06961e9a2a2cb5d0dc229bc58886ef1e3d013e29c87c715f6013c556872b14de19645d987331b021cdc3e18c89119631ac5f186cf174a151239bc5391e860262399c313070a14e43dd85351c351cae29c8b5d0e56325436a8b588e571b5437780d70ca9013e02786f98dc22d72027cafb0a7237ec6358b59013214d43428b1116ae) (q (ReplayFast.packedGroup 6 0x55c4148af5164a3e245448c6b161635c4603897112ea25dc44488fb125e215c3ce811901ae29a432c831d00763b540cb85748203034c087804f006601440ab882902022bd45928f89151231ac5948b0b164e35c460389711112231c6d2879d154e04647d6832b02ea29a406d81f68203034c087803300a2055c41487a10b4204c47fb813b15fe2d645498a73162a0c742cb8101079e080440d83b7184e0462080c1a1063a055c4148c5502da23942f08889020104ee09d868717f10cde0968360827704ec098c45101a6043c02881571d4204c45568ab11da61eec0b0879d1036234408c8bf912e20cdc33788891d4a036c1cb413188a2034c087803300a2055c41481470002238c0988bf9103605241de87951b0e013448e413181a6043c0a384510f4211dc08c834d021a1e642f083cf0f3a206c3dc813088ef055c41480d3021e0004443814708a2014419b866f08763a9406d8477094e128c5498a7303ee2c52253ca9114e207dc58944a385ca034c08781571d4220a41148f67168a1ee446d4477951e3d9c5ab445181a6043c02881570ffe0a1c7d88bf90f3a046419587b908d211447da814688a32a8c4088aac82770cac221405180a218ec0278b2d00a218ec09d85a7004a1b5422882b4827711dc028c02500a21b5409d8549056904ee028863b0daa04ec0128d0302910b0616087ec821b16842ab8ba9021a1542134c827021d072e0e5826885871b1c5fc41ff8b4207fc16185588933275408c415782ae04643de86c888ef00940a4863b009e36ca221c79d02310ffe3cf8118869313bc25141ff8b42403a0b7c7990231055e3e187bd0cfe3ddc0ab844305ca03443e081fe82af110c0ab86b31eee1f1c0a483491bb22d7441f8dc10f821dac2d0816e86933ddc0ab81490d66058422182e50f820d243b585a11baa18c40b7c1490f2a2d945b881610bce1f1c43781491bca34244ba892f02de1e5457f8a73034219e42cb8b150eaa0cac8198ab0872f2a8c53f8a5f154a07de2cb81f682af1acc7bb8443136e04ec0ab8aaf0a922da20abc1570dde01420abc44308ee26dc09d814902ae15246814157888626dc23b813b0d4e16cc0a48ab50f2e2cfc37b832307fe100c1cb800b07ba055a23bc6d500a1110e3de844288a3013c41986d5184e04ec55344438f6e043c0a4804f165a1b547124439809e36d220ec68516e50fde3428b2887d7043c1edc04f16590f6623587a51ebe2cfa1e8c82915d90f3e0a48b88870712dc25884ca82a3135433c822702a20e0c165417585ea05d462643bf842225bc5ff80c0875f167c72c43a3991a13b4076865b0add0e6623d800c8717033465c43859726039a1a5cbbd11e10d0e19282f0867311a470042fd8a5e16947fe42eb818601dc1a942e790721c9c2d642d1814a0be214bc839052e018c30b852d0e5e1a8420c878a852f20e413f829702f21e0c6b742978a5a20e42d6878908a109fe41c81ab0fca2f440bc427d879a0f3a12bc2bb0672107a122c71f04c108ee6638b17132108b615d8c0e84371eec0b0420184fe2de20f5c3d30845046610d8ad702322b5446f81eb0401086e37d8d8684032b0c02783be8137174c2e8809b096e12c425241dd8f762d446068b5f13820ed420e83d109e62bb43d887b9170e2df46d181dd06da08045b58fbd0faa25ac4ba885911420d7c1ae812b025a04bc11e823f04820ff421b82f7044e110c2e8866d09b9080660683d70402140a0eec7b916fa1ec42aa8b870ff21fdc3dd8b51181a0f4457683d715a60f6c1ec841d16be07745ba86d716361b641008b6b1f7a34dc597821b109e1e7c5a084871e721b2c079821484372a6455b84db0b9108063d886cd0aa9077660683d7094d07563078c0c83a71f3c3ea84af0f7639d20d8ca3b06d501ce1f8807301a63ec45bb407380e618ea098cb65009e2ca41fb8ef306920d0c549821b156101960988064835b0c94296852712d227ca0d5c8a70e4905ee0db86130b6a021c5098f610aad05be3ca8a92828f013c57a81470b42391a0a3cb03028e2a140b7881b0dc21ebc57e82fb03c21ee40d5893d119a26345ca416f8d0a2bfa0a3c6ef160504ee0128149114a01ce01281491b0e1a2403981398dda2dca039c68902722d94012814900e616cc162813b0f2e2cec02888330dde1ebc7d78a930cde23240f0814682771f0401281490f2a00940a4813908d22ed44b88b6502763adc549413b8dde2dca09cc68900eb1b845b94073804a05240278e24802f0e144b888c71d560c4c49b8cc312ee215c3548d7b10c210fc0f181db087222f400b8226809f013c012814900e61a9c2d786cf00e7013c01280750d66013c09c804f00e600940a488050f1a1b54452407580ea013c012814900e620143ff813b02f61b540d6816f114906b60278025029204ec03a817b0daa1e54334417b82f62ad203ac6ef00e901ce039807482730094780876a813300343238ffc80e7026402786d5106604e42d38c2700e504e6027802519450496012876a81d306b40748124818f003429386470785026609d804f004a052429c87c70362074c0ea822d0dde08ec04c85ed03ba031c5898a7102722a4401d80b7062e3ac47f288291232244c44789710206292c06d89b915f9031e0ee823b013217b411681d3009e20cc37781d5036204ec29c820112e2) (ReplayFast.packedGroup 6 0x392c00586530db616ac11a40398dda4092016c01708ce052401686db1b0d00b62d5800b18be061200bc01717fa16dc00586db0ca604643768bc6802f005c0058b0d0b4200b4329811916321b542cd402d8292002c2a28017161a16840058bcb02dd005e1ff80170abe002c2db86db0ca61daa00bc7fb0daa2c62005c03d002e002c505401780a2005c005803d0f761ec40e180fa802f00f4581800b02321e7401e8b730d9e01bc01680170016046401e804d02ae20a40e187ed152e07fc0d0803901521484077402d802e002c08c803d005a01340ab88290432070c3f6834d03fe06845fc80a90ffe03ba00bc02d001600f4379801705861bcc00580510f7600f440a81c302d9005e37980510b56002c01e802d002e043c40a86c70f5d005e01e83da8017002c027810f002e00f409c4017807e01e401686dd1c52002c29c86db009a3e94027810f007a055c41487b502c2178c31187ec8017005c01e8b73165a016401f803d02ae1eec0728f5f17721ec424380f1021e002c2fa8f50802f00fc01e802d009a055c4148073014203443dd816116061fb455a8ce7137a2cb401c86e9021e14846bb8b69002e2342068c0a1066a00fc01e819716590286039848f0d7600fc016803d038604c45964073807a028401e8b1880df00f40168ab480af02542ec403f807e014601e8058807f1ec401e87bb005a01443a5403d8daa00f401f805702920ad43d18335032d015e01f81490dda04043d1403f903600f437686ef02021714016804d02763704039403d81a6043c0278af500a200b45538f8918d61fcc0ab8829180e25c446380d3021e013c0ab88290dc21bbc5f58b26805b00f401680d30dda043c01f804f16521e6c59086ef020100b60e1802c807f00b402884710b7600cc01f8056805b035c01e804d02ae20a408b802d043203440a2806f02223e0c0b0841d028e00e408785211aee2c0c2f383751fbe25c44b9897512ee24e44a4892f10ae29dc5bd87090e1632f425a8241047e2c640d085e70462165c5b98b690cf208a4319849104061b020a3c03d028a10743d883ea828b1bbc01641118dd200b2068c02d0dde053a016c03d022e034408085c5007a045c0688101028a043c0268051005a20447928fb0805b035c0a2810f01a2051c3708469007a045c02687bb02c2179c02881011036309c2b98175065609a410081c919ae0db43ea8971126e34944b588a1022224ac0ab82df019e0ec412a81c1005a20a433c84610cee347c11484d30ba2174c2168094828f00f408b80d102021daa068c03d16e60514087804d007a013c08b8b2d08860cac58187ed16322a5c16081a10076165c3cd8b3f01a2168447286f71112343c1214145807a034c09cc7b10839045e3738117007a04e208bc14502c2045c027810f0f621a120a2c03d00a21eec1b387b50292051c3aa411781ae013402881570b9a110c71b85b7184e1ffc3768685102a043c4d385e7041a1f4c4b8893716d21aac35481d10876335c5e789ea81f7043c0a2804f1f45035e01e811718d603ec02881ed040a034c08787f3009e05d459486ef01ad081601e87b9083907b608b87b3030b043c0278e3682eb01440278f8902ae20a457a8c0712ea24bc0268a690342190c0168678822f05d408b805106561ee43d9875482eb1ee429a41178f661ee408b414f807a1f2a08bc117029e03ec01e85a117f2309c1a081010f7e05b20a7c03d00a21ee441f814f02ea065c08041758f72045e01e876a81f71ee40a4803d01f6361a01fcef3007e045a07dc03d00a2055c102876a807b197c01e40d98e1608cc384403d81f63d5436d80510dba00cc0ba832b1f5a061401e80e50b422fe42b487f101b1061636a805102ea0cac087804f107e2fe459641758a6a1b540e187bb0dba1b540b6c5e500a2055c2ed4145821e013c028815710523c3428640fb81f60514087804f0da105162af80fb00a2034c24f81450ffe1b6c2e38c270931051636780fb01a607b40b0804d030a2cb42f18145125a244c36d8c10829f05240a3c32b02dd03ee0f681610f421e5c1e7815701f21b54414804d030a1ec408785210bce2c0c53b8375028d03e620d86dd01f101360288b5d02da013437686d5020101360288175009a0cac7db404d80a22cdc32686ed009a03ec57d86d5029d05d60288175029237540288dfa82eb01440ba8361050e2fe21b0c0511bf6014464e428790362d72134c96f0a5631320bac05102e908065e283e70a9505d6592804f02e9065e02880390b4240420bac9a1021d05b6377805116b90136205805102da01345ac86d50fd905b637787ec809b0144537810f009e2c9435d865502da00cc0268c9482db1bb43f6414f80a23274039c7bb02c201440ab8829029e18d459d8b15156229cc2be81a116e6034c039810f0bce39a20a7c79b15522c34535859703422cfc3dd805102ae20a4069810f1fea053c4088e68828f1604300413b9546051c13441318b423f6c75280db02620404028815710522d7454b87ed16322ad40fb888700021bd2098c10116050346080805101a20a1c3d8852081a30404068810116061fb40d08b1905822a5c195813102761ec41fc83eb076a2fe47598c0903f2036c0fb87b90fde222c03783d912821b0209dc15710520dd43d8810e82632dcc080c6e10201035e027855f00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x12961de84a512fa1fac381870106ba30f42e844a5914622e40df835c89471e6409d449f8d4e1ec4143434b868e138c192882300ca0d2a24ec7b10f72006c14384998d9a01ba248c3bb025a0d7a247c32d0576345c3c08424891b006c08b44838eba138a184c8f101e2371a182c30902760c140b343e181da2e6c1f08dea85371cd414d8c8c88f72bbc25643e98b4a0fa21dbc6d7076d06567c284f081c30654070434f869e08ba23cc647131d11de2e6862488e317343e244678b9a1992230c5cd0c4d11462e6862082b317340ac40138b9a004a227c5cd099104f62e6813c82c312fc0b04135826a0582223c60d02c1110e3228160887319040b0442d8c7e0582213c60902c110763038160883718140b044118c060582205c65102c10ffe25e816087ef1ed40b0409b8f86058200ec01d01350fae3bd8d6487d3208449343b780c21612071c7b101c50086010848c860f0c1c1db40e18c7a03821f3c05f084d00162d1800487b71c5472f415591e23ce2072c0e502a90f6619484fc873f01941cf401f803e129207cc65b01f10e5e41184f680cb2084032438b8bc634d21b3c61b09d10936325824c86c3006c0a74357973a043a1a9c1810ec50cce00d81668413177c0b040e7895a2bbc10480e6862b2ae409c8315160d074e2b88505093a1192073c0ed06660bd202cc0e700b1002e00581d283ab002c0ea41dd80160772175c00b05d50d3e00586b6869b002c23c43418016303219ec00b09b50cd600584828643002c190432b80163582024c00b00910c7e00583e8861f002c6e142cd8016160a161c00b2025031600580c48583002c2c542b58016366a152c00b1fa10a260058fcc850f002c7de428580162122134c00b0d390976005880684ab002c46e4243801626d211ac00b108508ce00588aa845f002c60942298016233a110c00b045d08360058284840b002c314420380163082100c00b0a7d07fe005880083db002c2aa41c5801613120e1c00b1465065e00584c2830b002c7384175801627da0b7c00b18c505b6005835282cf002c54c415780162d7a0a7c00b138105260058b04828f002c5be414580160d3a09dc00b15a504e60058b868263002c58d412980162d02092c00b171904660058b2e822f002c55b4111801629e2087c00b16e904360058b6a8203002c3dc8b5f165e04042c48c51163504060058b5f170e1ee4467810082131efc0b0410180162cbc2fb87b911561b5c58d81010fa225c448986af0d9a2daa080c3750f820f4207dc0770a46256c2ac40f988f6088207bc00b153229e418e80ef80162d7c5c38aed19ca29e206bc00b0a05034e7008d6b15c5034601d82aa817f002c1878ad31f9e2c12050c00b16822c6c5978cd116d501e600587bb02c2120c5c38da30ba101d6005890680e7006c037c00b1701016605f80a680ab208435040518016290a01fca3f05fe1d7c00640398c920cb415d83d7135e318417f8780805b002c4e08aed16fa04bc0958382804f069c275838b04ba0f246058ef0804b002c5af8b0514f22adc5c3831319c9005e00d83ce801700fc00b8b3f00161ee4326400b807200940058119007e005c4ea40258d9e00e2005c6dd00aa00b40128157007203e401f801700160cf43eb80271bce1f1403b881f186e0f5c7e48e3f02fe014202ac0170c3900e601c801716e500fe01c8017007e2dca027ce6d0e2100fe012802d0b42002c0ab80f910fa005c084853480731e543cd8017001600b4012833d0f420f3c40f8038807b1394227403997f22cfa013c00b005a00942708026802f002c016802501ee1b543b5800b005a1b540128017091e04a437780f709c20a942e24025801600b4012803901a620d436a810f1932013c78d40398386009601c804f021e1ec40168025001600e4027810f004e14d201ccb2d0daa2ca43428b2d0daa2ca4221800b005a1bbc370833d186e0b3450f4025801600b4012863b1e0210e2016c03d007200b41ed863a805b00b400b848f007200f4005803f0dba015462d8b2d0d9e3dd202ac03d1416002c01f803d002e123c01c867b18bd00fe01e803907d500f636a802c807300b436a800b007a00e44db8a0a807300e401680550dba055c41480590fda2ad454b8b69062e00fc0e2810e80b31ecc3dc898880ab00b436e802d0daa00e43d0831f079e1ec43d08157063e0f3c0128b5d0f7605840e1810f0bce0d5a028c1670849013601487e4807b002c2d0803d021e317c08c87b10d9100f601c800b005a168436a8157105200f43dc86dd13960bec54b8b69007f2ad42e48b7a807b1acc01640398d9e00b601687bb009a1dac635800b106a36ec00b848f0b420a245fc8ddb0822111c086402d805a00e4335803d154e055c414803f164e2bc408787f306f601443dc84690faa2cb44b8893719861bbc5444051805a00f41fb403f805a00f401f404d805a00f4596403f8dc22cb201ec03d007219ac3d0803f079e002c02a87cb0b8a002c37782a4807f1e8c01ec00b0b4200fc6ed8b73007a1a1201fc1190d9200f62d08017091e002c02a86531fb604642a884470f3a01d201cc02d00161e8401c803d164a2d642d08dd5079e1e743298118807b00b4005802502921a2437e8b288073049464e402d809e043c3d8804f0cfd005e00b802d1616013c25d402d801600b440f80390232) (ReplayFast.packedGroup 6 0x2b941928a1f06da1d7c15782da8173007c1bc83cf0f7a0f4410d81570bce051c38e8395021e00a4086814f0ba2174c0df8e51005a04b40e082f704f602e408b820512d607f41aa40b9821e1b9410b8a1f0709007e1ca807506f20f3c014801f072a1c4c05c4059834e11642d181a7180213ac23b899902b607a402c40b981ae086c08687b10f7a1b940ab81390bce05241e880bb12e222241ba8341021e059c05c8117030a042c0e886e30a4a04c407b8111004a05b477381f681ef33ac7a08dec8173059c0ab81390bce0f4405d897710ae25c447d888905ca157c27f8351022203dc0ba813100760eec76a8574803f0de41e7801f0f6204e200fc39500ea1c4c0148379079e0e540a3871b003e045c08681570682052437286e30262035c08c858902ce157c10d85e305ca1ef41e880bb12e225d44bb8913111224bc42b8541033210ec7e183d9022215d411884f91851007e0ab821b0232178c08682c50dca1b8c0b3813102ae16240a4834104d2061469e8e1b021625c405c80b11226390c00f43bf8d9a04321dbc79b02510eae11a822f065e33ac6f6825b00f50e56014849902190e163ce813a86f31f9c0378029126204321b2c149063a0d56372816686a3167c22e8e631f86279c27283ab00c211da167cdeb0ad63c441c242bf8af6243a154c5731bd6049213cce15046900a6353828700520fea131c19f0469094e41783948473055c2c4821e80531a9c143816f005107ee120804880531c4c0a387170e321a9c143806f093e00a429c84b1046a07ec08b822f02ca1b640a4853906820f3c11c835502ae053c11f811107ee178c614892b12520aa437c423f8652323414d873501da352c1df4165905e0e840338c5d07ee1b643f2816508a201840f98e130e6a272211cc3b5077a0afc6468149064a2fcc8018342843f1b5c09841fb846a08bc1fb81570bc6067c0888ec11232233463d835883eb04444b681668393178c1fb419f92da38540b38d31026105ae0f084a6825f0c5c088404d8bf24012014c6a700de05ac08c8287105e1c4c0a3849f0962067c3f2885b057200a408b884f009a0c9411a40298d4e01bc143816b105e1c4c0a3849f0962067c3f285e102321edc1e883f702de0f3c38c8717029e00a41bc8227025e1d1c38183c109420f1c491812d113e0d92097c6d9029e1edc1e88379044e0b1441787e510b60ae42f083f702de051c1e786a702ce07840e4812f11aa235c46c8949113a1c3c25a85d3025a00b41fe81fb10e5072641787e510b60ae411c827903ea07241178235043e0edc131412f828e04bc25a823e825f053c11383d1028e1a9c1e38365025e04b41fe827b04a607041c1823f8e1e252c2e84029858a20bc38987e510b60ae42f087b707a20fdc0b783cf0e321c5c0a786d902ce078401482c91186216445085d1096a1c14167402985f60cf420f802912d2141c6f6822e833f1edc1e883f702de0f3c38c871702ae053c1b687e10742045c11f87470e060b3c46c889d033d0b3e1b1835d02560f1a0cfc7010e921d1c38c8717033d08fe08c83cf0e321c5c0a786d70db204c40b381e1059e235448f8e51096625fc130812d06a211141ae87eb0ce2173c11f8241086e015c236850086a304b41e2835089670d8c38285d8859f24dc46386ad1d320b3a1a8c12b06b60d4417b887b0e1e251c46382c9059e0c5c74344b1893e08ca257c969096505ae353828702d60fda255c795021d12963cb812882d71a9c143811902d60fee3db83d086bf045c0c283598db2059a0b5c157093e0f3c31883410292051c38c8717029e0ef40b5897d0fd61d1c3a487030e02129419bc35d06ca0dc419b416b893e0f3c0ab81470e321c5c0a7816b055322e431887470e921c040cfc3c10bd20fea0b5c19f0d4e0a1c3ec89451172228c24f83cf02920ef41aa81570c620d040a3806f0e321c5c0a787eb12fe260c42b82a90e1e174411f85e90bb20a4c1ac88c102d60d7c0988a2b022230ac0d0831d1ef90aa63538287033e1f6c451849f079e05241de814700de1c1415485cf06c90aa61a08157079e18c40a483bd11461e6409d87eb130224bc1ae823306de1b5c08b81bd022205d44ae419f868205240a3849f079e1a9c03782870e321c5c0ab814f0e261edc0b783f707a20ef415487e50bc2216c0cf88a311720f043f5898310ae174438287990ba6394409d812d05ee0d741b781170a5206f40b38e6f02210f063a387490e021754096812b0781067e1e7814907a20ef41a0871902ae053c495897d04861fac11987470e921c0436b85d10db2067c48f816702ea231c0de8da5022d0aa61e781490f6e0f441de83f702de0d0438c871702ae053c1b687e102d62654154897d0fd61d1c3a487030e020d74252c8d9113a39441fdc5d904c20cde096843685530ef438c8717029e228c2548227066e0aa43f543378e060cdc25042a99306215c4bf8719029e1c5c1de84a9052623044a284a5026228ac28f8111095630ac0d0870f063a0fec11f82a8895322e472844a591460d7e38b871904c20d741af8705047e09040968095086e10fc236889282d70f3c0a483d106821c6438b8157029e045c3cb8129094a17a4113816b118a3694253c32b02cd05ae1e7814907a20ef41a0815711c625f452782430fd604441198ded094233ac0b5848708cd)) (q (ReplayFast.packedGroup 6 0x11ac2a0891511fa226c1ac40a3814604d63d88930814707f400f80a3001a1b34025823281c71a3c3c540a3803e1c4c0fe802b0146073403e80f10d9a038c23084eb046613b435c89bb0d220aba071c1a902b606441f282328147018402e8461043624c2015c1fd003e1c4c30986151d520a1c371802b1bda167467a86cd00c7119462085250ab207bc71a404b89da0b4a015c129045e13b40098757005500e6276801390421ff2008c1fd003e018c01c81190022184c75482870572004c09f804b03561b8c30a861108e616742b58cf51d261b3472b404b803e00e408c80111d52018c41c87130a4e0624748810f0a2633d41db4013802207f41eb81d2802300e408c8063003e20e40fe87131d0a0444008804b01460f4c4b48405081a149c4228965050e143c22f80128147007c02581af036a20e401c811900c6028c50982970eb61124071810e8147007c14386cd021e00e408c80631072028c34d80e38b3a0eda051c01f050e012c36688390072046403189bf0a4e1a640518e2b0365012e01c811900c6007c41c86a10d3e149c2ce80a28073018c00f883903fa1c4c29c80e300721f9409c804b0d421a7c0d6852d0a4e15cc08b89690846108415c82b305f60cbc02d800d0222004418783d101e2045409a81908097038c389801f107200e43f2828700c607f40db801107a21b3402583d70465012e29c88390096045c0d6825703d21b8c12a404b836e044441c87e502720004443804b0d3615cc3728167062e045410d8232809706dc08881b5032620e4297852d0262016c02582b909be059a01cc0e300c6007c01c87b103e206bc34a81cb04fd07c600f80390e4a0ae40fe87b101c620e421181d392d206241194039850e1b341438063003e07f4389803900e9073620d842700b5038e031801f03fa1c4c0d581cd20560a1c01c801f205604ca01cc23310720f5c3fe803f18c200e407182af137507360e681ab06da14e4031801f107207f438986cd0dca1b8c0b38033026223a408881d312d207a472d88cb182a012c0c986a10eea138c11941e99072045c19281ad0b0e0d0c0b482ae83a7120c11941cd80c6007c38982870f620b9c0d781b706a60a5c0e5c75b046506ae03180a303fa120c1174189803e149c3ac81ab02671b3414340a383fa25a4031822f0f0e01d2031c01f03fa1c4c05182870f6208bc41c8aef07a60acc0318de30fc9018e3d880630a5a3a3c119411d8f6208ba051c01f107207f4366810f014601f41e98931007e0eda051c01f15de0eda009c83900260f5c4b4852717a2016c74887590465004e1e88839002604cc104811d0146003208ec8390a4e143c5e8811c826720e43f28139026600342938bd10d3611cc02d8573022e0ae4748841f0eb20bec08781150f3604642ce8128826706bc0c880f10d9a0732009c0130266003409e852717a104ce41c80a3835e204a009c839002606bc09a85dc802720e4006852717a2016c6678ccd05723a4420f8759065a2772008c09b0e26094c0fe8287003e004437283910a5a094c0518117027220e40888167062e004c099816915de1a8434d81930ae616942ce8131023200ec05b8fdc82d30acc14e878a82670e4429683cb10723cdc17c8415099e158c3504013872214b409480131d1e00ae3cd810e8027028c08b811102ce0c5c1c8852d0f7a20e400986a1032606bc20a8419026603d4618401387220f2c41c801308261b3434940138a5a1e2c28386cd0ee1004600f81fd0e26094c14380a3022e0f2c41c81110022108c20f81b5035e0bec1968167002605641b58249049600ac01d86e30261004e1e58839083e0cb417d8423035e06d40c9813302d22594296805b048e0dac150801305da1a34366810f0f36074c09441698102322c14c82f906d6029600980a48267059c1298139079620e424b800d0eb2142428a810f042e1a6c37182f90ae604c406d879b007604a4082859d110e04645eb8f188023007c0fe871304a60a1c1e582bb05720acc0c48011049e1b341b58789042e2f4417c8aef147500460c481b50566028c1e581e9001a04cc1b581690396004435c854f040907a62938bd11e0e2bbc0e6c3b7021d0626051811702220aec0b3831705660ae41e5883900b614b43718131007607a4015836b02b20624229402b8dc604440e581cd11de1ae417c8119018a10ec06d802a83d307c412786cd0d720dac10b845705a1028e1e58839064a0e3c1468c470842107c16e81ef03d206bc159824f06d6026c00980a285b7149c21c86a0858b15cc65a80c484f73d9429683c283fb07f4037420590720ae43c48ea911de06d435241fd83fa04ec366879d021d07f614381f78f6208d20b6c79f025103de1f38994803f007c0374029864237b200fc379079e1ec4014810d0dc6007a05cc7bd07a1007e1bc83cf0172046400f8029072a043409c810f076e1b943de83d102ae04c42c4821b1046035c1eb8de10176044447887f5177a0d2c17d8115022d02e6014810d0dca0de41e780b903ba007c014810d0f620e5438980d70f7a1b8c03a882305fe02ec478865d0fea277c159834b0a62017c27a84ae81730de41e7801f005204343d88395017218ac19a834d0dca035c05dcc6109060cc205cc379079e086c0ab801f0f6204e42f3839500ea1ef405c889d12ea035c3e882050696) (q (ReplayFast.packedGroup 6 0x5c3db80c301ee00f400d8149022e04341e88157077a08bc1fb8631008625fc4c188c710ae369452781670222010411a404384861fac119873f1792344c23f8e1501e2331c36f846701aa010c0a040c3802e1edc117803d07ee006c0a48117021a030c02583110626059c088896d0465030e07b8235023a15cc0ba8b9b01da37ac28884670306063c08f8233069e3574061411d807a03dc0ab823507a2045c0a48233023a25fc4c188c710ae369452781f4823b00f407b814907a2055c11a82330c620ef408b87eb0f66055c318814907a20ef41b7814f0022051c62b816712da044411081a1149e04b447288e7094224dc463892f0ed2054208dc4930d5103de3d881f70c2601cc416822f09a2167419180f70236047470587290d9a064434f40f789a2184c36b80f70806056c0658178823b184c117859d0aa607dc19184d100e620b408d837d1c1610cc352813f0efa211208dc59d0c26154c26887b7105a2e6c14a80cb086611940bc811b108903de41686130b6214bc75a86a502ba155a01ec7b1007a0c7c117803d03aa09643ff859d01ee163a05fc6330c5e15d201ec01b0f6600f202bc11d025100f603780bf027a004401e85e10c26111c42d83a709ca04340de852902ce055c0a4811103421ec41e7863100fa04440ab813102ea00ec33c892d126e222408380a91a0100f602b860f00de015c09e87b1105a0f3c01e899507ce1674252403d905a211401e873102f21cbc067840105c23a0c13a405780ae033473081290f62047202bc06f00ae1ec403ec6d70465015e0a387b1079e055c0a481110342053c05f813102ea015c1b6839b132a0f4426683bd1856238c47088e7114625e4497863707ee18c425487eb04421d241ae812d07fa08f411340578f6208bc09a810d0f6204f40ba8131028e0f3c0ab814902220684008814f017e1edc1e883f702de0ef40d980a900fa059c01d8107110e222c44288891836228c45c887712f2239449687eb1cde135431b83370d521c1c120843f00ad01f61e78219064e01f20d9c17502620f3c08880111d06156c17081670876074401d86b1126624ec49e897911fe22d43f5889b0446071c119413d82761ec43cc83ce817f006c0a480bf027a06cc0b3831d0222136406681bd0b7209cc4ca885b060106ce17d80bf027a1ec41e781c310b606cc067805b06ce12920d9c2dd0ab6116c4ca413d8f62047409483f7017e052409e80cd008a1edc0d941c3874e14a20d9c149079e02fc09e80cd02220c740b382fb036601f603e81cb03860bc474f829f017a08ca0d9c149017e04f40668111063a059c1e782fb05b206cc0e5cbe5095506ce0b383cf01e206cc17881c38f2a070a0d9c2ef0da60fb209ec2fb05be0b74139839b132a0ea442d8e610aae156c0888455063a059c0f2829101aa3b0c09e80a6817f02fc0d983c9040106ce182830d029106ae0db85b5010d06a6108840882471f9c11986d706b20a9409881190dfe04340088219193e00cc49d8be30a8e15040548573018a23a407681490246315c194811683130a54142844c82b30044098810d02320a942e58c9e82670e3c1b58159013501f67a4807680970cf402586d901ad00d62d48aef006901563dc823480970c0c037402b86320cca008c01100dd007e2f7812b057e1502009cf4f1f4e0bca008c1fd003e1c4c008801300fa062401581a9095a04cc41081ab0b4a0154276803f01e2012c2b84055904201fc04085270eba01543c581b90dca017415e404b89da3104232804b05f21ae400a822b042d06ae41083231ba200fc29384ec8353192411941918c8e056a0c4c07d050e06063d8823282b720b43f2859d0aa604fc24d8c40827f13440b1859d105a15b44ac80f71d2504ce119807d80fa04ca08ec797079d028e006875b1c9d01f600f871300fa04640fe8011002620b43f280a30f6e047408dc59d0dae154c191800d0eb61b341098e4f017a0df4740829b1aa101f60098713003e20b43f2836d002201f41d386cd022e04341ac8113830a24d410f407d8e26004c00f882d00221f941b6807d0a5e14b40988995022e1b640b38185126a0efa04bc6cd02221104086407d8e26004c00f882d03fa01f43c5875b0d8a211c350818f146d01f6389801f002220b400987e5014607f403e82b1001a025c0c7818d0415025e350817f0302082a03ec713003e004441680130fca028c0fe87b1057a1ddc03e80970426044c42a82d71c9d044e350869b1a16046c08940a38102149c3ac878b04e21b6415e401383fa007c38980130a4e028c0ad882d0c26107439286170c3204fc3ac86cd0dae1e2c0868131056e09c41378167045e04640408aef1af2121c22780bd052a15c40888c1905da1104171811682b70a1c366813f8466028e00f80130a4e020400881fd0e26086c41087b1203a1d7414389e30f161b8c36686e50502018409f826f032a1494245844f0a2d004e00f80130d021a0c389802b0c922bbc32580a30e4a0ab40e5878a814724c4143402b80ea08bc3d88132802700ac00f80a3079e07f427680130eae01d209fc06100ba1182051c4a5005700ac0fe801f0e26028c14387b104660464392882d0bc21b5c09882a5095a04fc08880c5001a1d6c2a082ad122a1e2c47e85190db237fc0b3413f81e21b5c09881190bc212b42b882c50222) (ReplayFast.packedGroup 6 0x218421f84ca8043006c010806e80a71f0400840218042006c0bc811704661b640a48157021a04e40b390330142205a010c22f003601bc0bc801b079e055c08b810d0272053c059810f004200440a3896300b208d40b58d9300a624f45d8838d116a25cc2fd829311821b5c09883f100361b64789816701a2044202cc1790036045c086813907a20dec02c40218f82006c08680b3021e1b5c0bc811702720f441bd802100b305ac0294021803604e408b83d1000222b40988019021a02cc08783f102f2055c39086d902ce07841d581110042039a00bc01700b1064600b84708307005c18a4101802e0402077c01701dd01e600b8078804b005c0124005802e00120c0c01704ed05ee00b828680a3005c0284179802e08a20b7c017179d059600b84f482bb005c0ff415b802e07b20a8c017032d04e600b81388287005c1d840b38f2a0f3a010c0170272045c1e8837b029e02cc09a87cf056a014c4b880ad03c624dc01041358e420912059c37b0bfa02cc65441258aa615642f080a90281047627685270329039e01d8164816f192468940a1821211a201ac839036e103c01a403183c639ca00cc073002e00c400d8139021a045c08c81570bee006402580a1040605240c280e706262f6c0b3821b022225c4489838b026201041af80748143005c00c804b05ca006c09c81190062055c2fb8117029e0fc405087e704361ee43de8011028e0f441bd87d512e225ac489885911420da40888347066a01e40df81430ba613ec405812d05160c6a050c23300360464086803101420a9405b40a18032012c00d81170dbe059c18b81111c2a08ba00cc017003604e408c803102ae17dc08b810d0142080c0a482690202051c654810b00320f6a073c0170036052401881570272045c08c82030bee2f6c4b88e33022224dc0808011021a0f3c6a38cc30f2e08d40988167008204a2050c01b023200c40ab810d014204c42c48135046600c400d811901420a9408680b7802e055c0988589027217dc08b86d91fa6059a050c01b023200c405082c1024a02dc1a3811c816f006c018811901420b0409282790465028608b86d700fa035c00b821b02721ef41e88115012704441a380748063006c08b8119016e024c17d804b006204c406285770252039c036c839036e131c23d40318126006c08b8031030a1bc40b3403181260bec00d811700da1bc40b38317046600c40884093802e02dc036801b0232045c08681390126086c3dc85ed002205440b386f1018a02847c280d682a3005c3dc8011027234841bd80b882830b2c61a87d4826b005c09c821b0f7217b40088c84816f005c00d806d0232045c09c809304361ee4008813500961ef41e8837b19c602dc04bc097022104d609a8017043604e475880b8826b02dc08880d7012f3e1403a409380da08ca03dc5ff080d01b600b801b0272043408b811900da086c3dc87bd0dae17b400883d1054a0dec670406d8036046408b810d00da08bc36b8235002e16a409c896d01da059c019807b11d217b40cb8093029101ee216856a80db006c08881190dae04c408b810d0db211040b34067885a2e9a00bc01b00de0604366801703ee01b419281810f6208bc03383d50eb605e40ae815a80db06043d88017003601b41d586cd023204340fb806d003601ec0ab81170f6208bc0e4819e80db006c088806d026a0432036c01b07f6006c08b80170f6600440a081670f6208bc661893d119a22d449d88ff126622844a182330dae04c42af86bb079e01ec0b783f703c2055c0a3814f07e239440a8806d0e8e036203dc01b022e005c0fb814102ce1ec4119822f00f61b5c08c8033026223a404b4179802e0e8403381ad07a62bbc13f407b802e184c418859d00f605e43ef81b518e21a94577878303d501ee30980170b3a154c7668a1302f620c43f285ad074a0d9c0438449075a10541a9864700f631020b2c8bf0555019e00b832500ce0e8441781410686107c15c8e1282bb005c1d0882f109e367c285415b802e0c941f5816482a30c5c01d8377055622f445f88f5092a1474215414180e61ec4195413f835e0f54212413d92d2004a091c29b055e1cd208ec6d701ad044e29b86aa802f1ec403989310226005c00d8157079e046408e82c1024a162409882431c2a08ca08ec1130036055c00b811907ee178c1e78631021a052412e8235095608bc08e81171956098c088411d8226055c1e7863100e6097400b811d022225b43db823e823b055c08c85e30292341c36b82a482271ecc119811d003601cc00b8119046a1edc1e881230dae031409e896d022e059c08983be824704640948577043d0476119801b0f6e0f440398017023208d4091822f077e1b5c098814906de044c225816712da0472091c7b707ee006c1e881470022005c08c83cf0292053c11a80730cd6045c366810d0db2059c11786d7047e048c0988289022217bc2f58c9f127624f447f8f3b121609841b8823d03be0a9c132411382920dbc089413d8b52323419483e0823f17bc7b140e782920c4c0c2811101ce059a04fc095013d047608880b706263af207bc3dd050a1d84243823b1b0500f6221800c802f1ecc3d88017063e04d4119803d002e0c7c3db801b0292045c086801107a2315c1ac40178f6208cc00d8499002d030e0968f868087008421b40178f62)))) (q (q (ReplayFast.packedGroup 6 0x432780650eae192451f802b18c2055400680f3090e069436540258be60092051c001064a0bd45f9857107aa2612041c001064a06b412a84430872199a009c001085a20e419281ad0d4206bc3ad8083002627cc1ff89c48107096c794404f80021d3c2ce84791d120c8c33180a3090a03ec7a38083009d02660008c8d0e6a084451780c1030d025e41c81af08860c3a049c34101a635ac57d4087825617bc1b98ef480f31784273406f943e30dc00080cd18f2379a034c3a30001017e410811d00d10166324882100920fa2025c0010652086c00b80c880930bf42d283228083000401a85b5104219240d385690cae310201ac001019a13640de82730fb900ae000833b036e048404340298002208c1eb8a1f186e0d2c07882ff191500961bf87d48047000441c832500be06d421389f305b625a2010c839000216747448323004225a41e9864718b23724224861103ce2412010c001035a0c942ce8e89068627cc0308349089205a4577401d8002048c26c4001800201ca00ccd6b0f9a17b45924007885a12b2000c001000e008400380010db20ccc00c8809025e045a00cc0010096001c00e86d910720bec36681b70032131c36b85b5035600cc09380e901961d6c006805b0a4e0ae474886a513b2303a00ec00700020074010c01b06bd007600386d90666006c09c811702ae007410d87b90f7a179c0a3801107a20dec3ea8971126e1b340bb810c803b001c366801b0002001c36c8333022e0c5c08883ab0031001e000804b04661234003801d003605241898096803b001c119848d0002012c01a8079066600ac09740078002012c11987b90f7a123410d80070036060c1ab8185029209a41a0814f02ae051c00883d102ce0c4c46885e7022225c44b9896b1226252442c874301860074098879b02520c8401482a90232389c671811f0a820b1c06c843d0d7e1d14024824110e500760208074800f001c000804b04661234372833300560c5c049400784661234000804b0032001c00d81850292059c1898111005201d2003c001009608cc3dc87bd091a086c17d882307ae006c09c815700220f4408685e706f61f544b889371986059c15d85bf084a05940af8181000e06ec0bf82f2800f0aec4118347072e166428386608003001c366801b0042123410d800700ea035c3de809900022084324802d00de0162000c01b000e00842468099022204e43dc80d70f7a0f44000892b11c60dec03a8011029e086c0ab85e70faa25c44b58913118e22846fb82c9059635cc08c80a9075e04c40ba801d02920d0401281a104620ee46798cc5004500763dc814704361b940b380bb0c56007204cc0d700ea3e1400d80d700ea0d1c0a481390f721ef41e8800111c60dec0878011028e053c10d834102ae034c65385e71c0e25c44b9896b0152042c48988c712921d0c04c81191c0602c406c86bd0e8a10dc056816700820c8409882a90a8232c421e826103b20122056c435016214cc1c0800308c60bdc29e843081333cb46f686e319d6196c620405981120162011c51d004502262b980c506460bf2018c64918c2021c2b980c50ad200c41cc4087849a031a03cc397065e06dc090901c80df208c1eb80e5006a192401f8031017501a601f859d0645016609c83d1022e044408a811880870f7c29d40378c9606bc41c859d010e1a7c5318efc806306bc41c852f0c961694351402184661b34003c019000e006c08b810d00421ef41e8802d0f72051c09c86d9006d00b6410807501ae16747c28323007e0f5c1f1802c8043006c0868117029e04e4003866b003214e41178235079e08cc2ce84790dae0c8c098875b001a084c05e8021029209a40a8803107a200041de88e307f2064c36c816703c2369462b838702162324461871f0bc205345d888590d960e4c23a86ad082e2e442b3843b012a0bd42ae81c105d500860038233045e006c1e78839004100de2e48166806b20841eb848f0eba01a2018c47903120a147728012805b022404c4021800e006c08b810d027200642ce847900420f4413e86d902ce1b5c0f08131005a1f04008814702ee24f446682c906da00d408881450076107c1518112805b09f4191875b001a0acc72782130542121401b824b01a9008600c800708f2167400d8117021a04e436c816703c226344648bb11b26051c251832312d2028c0068485130a0acc17c820f01a9001e00c801b022e0084003815b0f7200440ab81390436179c086802d00ea1ef436c83d12032059a016c7b9028e004410d8139029e1ef41e8837b02821f54054897112d624dc46380311ce6228435481db08763cb409281110b3e35cc05681310706218421f80950bad001e00d81570272008410d85e7022e043400c8007029209a469e810b12d6078c0ed88a10f72010c19a80790ba61ef401640438272055c10d85e70216078c819816700861b640374043828e004409c81570436179c69e8973129225c446389372066059c08780d70e8600a43de811101de0f447558d7307720eec02140078036055c09c80210436179c08b810d00321ee4008814709ce258c4b8896b126e231c4508cc30d56059c0ed8059066a01d410080790ba6001c0164059822e1ee40088139028e258c08b86ab03b61aa421d8139029e1ef41e882b506f602a40928f2d0b3e04440988d73015a) (q (ReplayFast.packedGroup 6 0xa0c2f082f70bad009e00d805100021ee43de83d1000a00340a4837505ca004410d8111002e157c05686d90dae055c049834102ce04c40ba85e7034225c44bb8cf31112215c05f400d802e1d5c0aa84e3030203540b580d3031a084471f8124800308d4117801b00fa005c0008029004e001423c859d06460a140a6875b001a06e41098e4f017a0be42b380fb072605f405d8ea88003006c014802710720004094802d0f3e04ea016c0c3000a005c36c80d3079605940d4841f057207ca000c029002e1b5c0138005026611e42ce803704fa00340a6802d01f6092c000402d890a358c2b64029846a006c0288157000a04440138029029206840bc83cf002e1b5c0298175013635ac2f386311c7100a600b80050db2030c06983cb1862059404d808f008606c2013c01b079e090c117801b021a005c01480270dae05440a483d1009e167400880e90876154c0c884108053006c02883d1079e00140888157003a059c0138149077a0c7477480ef0141009e11a801d045e005c06980e7027a01fc3ac8487198e047c44b8077004e064433185bd09821154388808f0215009e205808302c215341044005804e1ef40138017000a1b5c01a82010b6a19240c180f10ad2184473f400580a2006c01387b90022051c10d8005021a024c4b8893700520804078843b0d5100a600d8051021a056c0e88d92804f006c1e784a500a2006c013800502a2043407880790f8210ec4b880111f35009e11a8005003a005c0c2822e803b1b6400b40058246026400e80050401007600d801702be1b64060806f01da015a00bc075003601441198017104200a40a4810f0f72051c008821b0c921ef41e88375004e007408c800b0bda25c44b9896b12ee244c44488af1292228406b86e51f0a01240448167022204c46718541063a00ec0438cb1015e10f4016812d02e2174a016c3610e86036401787450e46089200ec0270466005c41087bd0c9200a437180850b3a007402f805d0e5a15a432b8062804f014400d80290466005c41086490f72004410d810d004e04642f680d71f0a01240524027846600b400b401d8466005c41086490b3a053422487bd00520334126804101f20b3c08a8a2f007d005e03a80d70036014411987b90022086c0878147002e00a41a0801912e625243a1897710ae25d4497896b1142216408c801d02ae179c0a487bd0dca012c1e88167022201641ba831d1cde257c0d08199004e023200bc01b0466007410d80170222006c02880290292055c0d0801d06ca08cc10d85e70682043c3dc814700221ef437283d102ce3f7c1ba897312d625dc4a488591142215c3a18a571cde257c2488027854e0d8400d8027096e0bdc095815306c602ac0fd40278bae0d6c386401d81ae006c02882330f7200440868157003a04646a381310f7a0f44013806900e9009e00d805106c208cc3dc8011021e04340ab80290682007408c8d470436051c2f387cd12e625243a18975125e25c44898149022201640d0804d0116066404880d912121d141fe401d81ae01d400d80510052052411987b90f7a0f441ba82e50a72004410d810f028e055c2f383410f9a25cc4a4874312ee215c4b588a110b225c44448937021a157c0138167003a364c0888a0f063a0684737895f0876124421a821d110223cc2b285730b2e15640b980a90bae027407e402780360144014814904661ee43de83d106ea004410d81570bce0d043e68975125e25c44448937021a051c01380b30222068404b8131008a05d41188cf31b26046c31581d1023a03240b180a9028603fc11b80db040e1a442b88077090213b204bc0b30b3e025a014c075046600a406b417786da032a062c05107120312013c027030503a60288f5d1c0103160cd808c803b007406b40a58036046409880c5190902162ce814d0109010e06180e901a605941e58c310086023c1b58001014904ce069802080f3033473087c100f103b60ad817701da25b410881f2800304cc0004185847e00020c1c3f30001005e00b800083030d2c00040fb81f60002013c027000105fe0d6800082ef13fc000416b943e0002023c047000105a6200800082cb23dc000406580ca00020afc1bd000101de03b800082b713640004155873e00020a7cc8d000105367448000828b399400041419e16000209ccebf000104be61c8000824b3a54000412390f20002090cf3f0001047e6f38000823b3c8c0004117907a000208ac26b0001042e482800081e3069c00040ed8e6a0002074c28d0001039e6cf800081cb25bc00040d5986e0002069c3250001033e0678000819b033400040d185aa0002065c2e10001032616f800081870e3c00040c1873a000205dc1e7000102ce193800081470ca400040998676000202cc2c1018a0164106409780020cfc276867508fa0c24179406f80de0002002c005000101b60368000810b167461f406d9bbe0a6c74f8d4b01da2ffc04c4021800201b401086d9027a1d6424386470d9a331c7f980a280b71d4c331878a807b0004042802310720acc15c803d039a016c1878097083200341ff82091e620b72042c001035a20e40db84c7007a1a8420d81cd1eca0ae4042403d887200f2058c0010b5206dc1a2822d0162063c1f78f650a5a146c26740b1800209ec11640838816359a009c013010502b63ab83b28057) (ReplayFast.packedGroup 5 0x23fc4b9825f1e7622ec3164007843608bc00d800504360f3c00384a28013086c11a801b0002005c06980051072008c010817f025200f409f805b0dae05642f08012800b014400d800100060a9410d817902ae043408c83db0212051a001c6d7002d000600b86cd0036005c002811100021d5c001813b001e0024006879f02522fbc51f818b01e50036028801b0292009c10d40098036000c09d801700021b6401280510036000c00080171046003c3dc80110eae086c00281570402179c00489711ad61f540ee836d0f0e23c432e82b31b1e04e400a85610aad002600d8051002e000436c8167000a04443dc80030dae04c401d8175021a055c09d830b002224dc444800d0d561aa443080a9087e040c08380dd033a0022007c01b000604ec00080170eae0014007879f025202dc2ce8bef147e364407d400f80a2006c0018005001e052409d800104360444013c157060e02e2007c01b000604ec00080170db2003c012c02b02d9003e00d8051000a0444001813b002e000436c81670616208c3dc80110eae086c0ab85e704021b5c098803b001e02f40fc81a5042a0a3c3c38015001a24f45d888b512e6088c3ea81d102ed00560678d95084a0344211400f80a2006c000800504361ee4001801704021b5c0ab85e70db2208c008807701f600345d889731ad61f540ee836d0f0e032c2b181f31aaa35a4053400d803600043dc8017021a208c00887570d561aa40e8843b022e0484500855a8007006c00087b9002e1d5c10d80050f7a00340a48027001e005410881a9198e1b5c17d8137091201fc04080f51aba0ed407788210006011c0e7825104da099c3c5400f80360144000821b004e04a43dc87bd07a20014006814906ea00440a38111021a005c00186d902ce1b5c18e8131059a00ec0078429005202a401280df005a00bc3ea8971126e2224430810703360022017c0510be617c4004402d80a20c746c9811312760fd40384029801e0004002800d00060d0400b87ff0db21d5c0148ea9028a05043c586810a4e00e2012c05106c200ec18e8103110e222c4428c1b17f621dc3558861004a075c04f8008805303942ad84330d96393c17489e2801f0004002800d00060d0400b87ff0db21b5c3de875700ee03ec00781691d9605140a080e2801f01840b781f30195000e00d836100a2000410d80270252001400681490f721ef41e88011028e04440868017067225c44b9896b12ee24dc44488af11f6252445080e10db2059c36b831d10ee04c4166803b08de1aac354886103ae10ec04a802901be000c00485f3018a174c1dc800e80530d8418e81050206066c05480d90ab6))) (q (ReplayFast.packedGroup 4 0x6c001805502f5000e028801b0002046400285ed000e0524004800302620a9400681290aee1504489897100161f341ba80b902a10036028801b0002043400280070012000c098800d023217b400b80ad02a23fa43e6400d8036014408c815706820064619838a8013006c00381490002005c0bd849d0db204040b386d702620a940068009045d003600d805106c20434000817b020219ac38f8119000a17b400b811105860c7401d8541016a245409a88fd1e79002600d80a3029e03dc036400780a2006c0008119000a17b4086801701a6001c0018131001a25c43ea836d00120f3c3ab8065030207140974009801e034c00b87e70011003e028801b000e000408c80050bda005c3e68971043e003600d8937000e04340008c9f0231001e00d80d3002e12741e7800700130574010822e800f005c24e822f003601441b08001002e05ec36b82a502621b640b3849d079e043438f87210e2a034c1f88119000a17b435d8133027a1f040ab84f307a20e2c3188589121e24545eb8913003e052c4bc88a111fa24ac09a83c7120625443f585d10cf2226403584b9034610bc44d4005843608bc00d805106c20004002801700ce0a94098800705860444335821b001205440a483cf021a04640848011003a059c18e803b193e01ec49d8bb1182a) (q (ReplayFast.packedGroup 2 0x408c80050bda005c36b82a50a8224545d880070d51002600d8051000e000c0008119000a17b400b85730586026400488390dae00c40db82a5001a02a42a3891312e21f541b68c0f084208b41598033194a031a006c1b7002e1b5c04c812701d600cc0638345079a02c2004c01b0002046411c8016800f) (ReplayFast.packedGroup 1 0x73002e1b34028801b000a05240868001002e000c3dc87bd0dae00441e882a506ea3d740054003800608d2002c0030402014400d810d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h59 h116 h122 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3265,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z3969,Z907,Z907⟩,Z1614,Z2351⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4033,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2463⟩,⟨⟨Z550,Z3660,Z550,Z550⟩,⟨Z1378,Z4097,Z1378,Z1378⟩,Z1979,Z2703⟩,⟨⟨(R u71 Z720 71),Z3885,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1492,(R Z4162 u56 56),Z1492,Z1492⟩,Z2230,Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3298,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u52 52),Z3985,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1636,Z2377⟩,⟨⟨(R u65 Z396 65),Z3481,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z4049,Z1158,Z1158⟩,(R u116 Z1833 116),Z2485⟩,⟨⟨Z576,Z3739,Z576,Z576⟩,⟨Z1394,Z4113,Z1394,Z1394⟩,(R Z2035 u56 56),Z2771⟩,⟨⟨Z758,Z3916,Z758,Z758⟩,Z1520,Z2252,Z3052⟩⟩,⟨⟨⟨Z187,Z3316,Z187,Z187⟩,⟨Z1022,Z4001,Z1022,Z1022⟩,Z1698,Z2410⟩,⟨⟨Z450,Z3550,Z450,Z450⟩,⟨Z1213,Z4065,Z1213,Z1213⟩,Z1890,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,⟨Z1416,Z4129,Z1416,Z1416⟩,(R (R Z2138 u41 41) u58 58),Z2817⟩,⟨⟨Z792,Z3933,Z792,Z792⟩,Z1545,Z2268,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),Z4017,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,Z2430⟩,⟨⟨Z481,Z3614,Z481,Z481⟩,⟨(R (R Z1320 u89 89) u122 122),Z4081,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),(R u116 Z2684 116)⟩,⟨⟨(R u70 Z674 70),Z3862,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1452 u61 61),Z4145,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2201,Z2844⟩,⟨⟨Z860,Z3953,Z860,Z860⟩,Z1573,Z2329,(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3271,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z3973,Z929,Z929⟩,Z1619,Z2359⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4037,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1794,Z2467⟩,⟨⟨Z554,Z3689,Z554,Z554⟩,⟨Z1382,Z4101,Z1382,Z1382⟩,(R u71 Z1994 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3900,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1497,Z4166,Z1497,Z1497⟩,Z2234,(R u116 Z2904 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3302,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z3989,Z980,Z980⟩,Z1640,Z2381⟩,⟨⟨Z421,Z3501,Z421,Z421⟩,⟨(R Z1186 u56 56),Z4053,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1847,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z580,Z3758,Z580,Z580⟩,⟨Z1404,Z4117,Z1404,Z1404⟩,Z2048,Z2790⟩,⟨⟨Z769,Z3921,Z769,Z769⟩,Z1526,Z2256,(R u116 Z3095 116)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3320,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4005,Z1035,Z1035⟩,Z1705,Z2414⟩,⟨⟨Z459,Z3568,Z459,Z459⟩,⟨(R (R Z1291 u25 25) u58 58),Z4069,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1903 u69 69),Z2639⟩,⟨⟨(R u6 Z642 6),Z3806,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1420,Z4133,Z1420,Z1420⟩,(R Z2143 u58 58),Z2821⟩,⟨⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1559,Z2273,Z3172⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3378,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1089 70),Z4021,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1745,Z2434⟩,⟨⟨Z506,Z3619,Z506,Z506⟩,⟨Z1353,Z4085,Z1353,Z1353⟩,(R u70 Z1947 70),(R u116 Z2688 116)⟩,⟨⟨Z682,Z3868,Z682,Z682⟩,⟨(R u125 Z1470 125),(R Z4149 u56 56),(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R Z2217 u105 105) u123 123),Z2853⟩,⟨⟨Z880,Z3957,Z880,Z880⟩,Z1582,Z2333,(R u59 Z3217 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3280,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3977,Z939,Z939⟩,Z1623,Z2366⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3441,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4041,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2473⟩,⟨⟨Z559,Z3708,Z559,Z559⟩,⟨Z1386,Z4105,Z1386,Z1386⟩,(R u71 Z2002 71),(R Z2749 u113 113)⟩,⟨⟨Z735,Z3906,Z735,Z735⟩,Z1509,Z2238,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3306,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z987 116),Z3993,(R u116 Z987 116),(R u116 Z987 116)⟩,(R (R Z1661 u41 41) u49 49),Z2385⟩,⟨⟨Z431,Z3512,Z431,Z431⟩,⟨Z1196,Z4057,Z1196,Z1196⟩,Z1860,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1408,Z4121,Z1408,Z1408⟩,Z2059,Z2794⟩,⟨⟨Z777,Z3925,Z777,Z777⟩,Z1531,Z2260,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z4009,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1721,Z2419⟩,⟨⟨Z468,Z3589,Z468,Z468⟩,⟨(R Z1295 u58 58),(R Z4073 u56 56),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),(R u116 Z2676 116)⟩,⟨⟨(R u6 Z651 6),Z3818,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1426,Z4137,Z1426,Z1426⟩,Z2161,Z2834⟩,⟨⟨Z845,Z3944,Z845,Z845⟩,Z1564,(R (R Z2297 u41 41) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3385,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4025,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2449⟩,⟨⟨Z519,Z3627,Z519,Z519⟩,⟨(R (R Z1370 u89 89) u123 123),Z4089,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1952,(R u116 Z2692 116)⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1483,Z4153,Z1483,Z1483⟩,(R (R Z2222 u105 105) u123 123),Z2858⟩,⟨⟨Z892,Z3961,Z892,Z892⟩,Z1587,Z2337,(R u125 Z3241 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3293,Z35,Z35⟩,⟨Z951,Z3981,Z951,Z951⟩,Z1627,Z2371⟩,⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4045,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1825 u52 52),Z2479⟩,⟨⟨Z566,Z3715,Z566,Z566⟩,⟨Z1390,(R Z4109 u56 56),Z1390,Z1390⟩,Z2011,Z2760⟩,⟨⟨Z749,Z3910,Z749,Z749⟩,Z1513,Z2242,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3310,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z3997,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2393⟩,⟨⟨Z440,Z3531,Z440,Z440⟩,⟨Z1204,Z4061,Z1204,Z1204⟩,(R Z1875 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3780,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1412,Z4125,Z1412,Z1412⟩,Z2117,Z2801⟩,⟨⟨Z786,Z3929,Z786,Z786⟩,Z1536,Z2264,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3341,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1067 6),Z4013,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,Z2424⟩,⟨⟨Z473,Z3595,Z473,Z473⟩,⟨Z1312,Z4077,Z1312,Z1312⟩,(R u6 Z1924 6),(R u116 Z2680 116)⟩,⟨⟨(R u70 Z667 70),Z3854,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1436,Z4141,Z1436,Z1436⟩,(R (R Z2167 u105 105) u122 122),Z2838⟩,⟨⟨Z850,Z3948,Z850,Z850⟩,Z1569,(R (R Z2302 u41 41) u61 61),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,Z1774,Z2458⟩,⟨⟨Z526,Z3653,Z526,Z526⟩,⟨(R (R Z1374 u89 89) u123 123),Z4093,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1967 7),(R u116 Z2697 116)⟩,⟨⟨(R u7 Z706 7),Z3880,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1487,Z4157,Z1487,Z1487⟩,Z2226,Z2895⟩,⟨⟨Z898,Z3965,Z898,Z898⟩,Z1610,Z2342,(R u125 Z3253 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3267,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z3970,Z919,Z919⟩,Z1615,Z2356⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4034,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,Z2464⟩,⟨⟨Z551,Z3661,Z551,Z551⟩,⟨Z1379,(R Z4098 u56 56),Z1379,Z1379⟩,(R u71 Z1988 71),Z2704⟩,⟨⟨(R u71 Z721 71),Z3886,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1493,(R Z4163 u56 56),Z1493,Z1493⟩,Z2231,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3299,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z3986,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1637,Z2378⟩,⟨⟨(R u65 Z399 65),Z3485,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4050,Z1163,Z1163⟩,(R u116 Z1835 116),Z2486⟩,⟨⟨Z577,Z3741,Z577,Z577⟩,⟨Z1395,Z4114,Z1395,Z1395⟩,Z2040,(R Z2776 u56 56)⟩,⟨⟨Z760,Z3918,Z760,Z760⟩,Z1522,Z2253,(R u59 Z3058 59)⟩⟩,⟨⟨⟨Z188,Z3317,Z188,Z188⟩,⟨(R Z1027 u5 5),Z4002,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1699,Z2411⟩,⟨⟨Z451,Z3563,Z451,Z451⟩,⟨Z1214,Z4066,Z1214,Z1214⟩,(R Z1900 u69 69),(R u116 Z2626 116)⟩,⟨⟨(R u6 Z635 6),Z3801,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1417,Z4130,Z1417,Z1417⟩,(R (R Z2140 u41 41) u58 58),Z2818⟩,⟨⟨(R u1 Z795 1),Z3934,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1546,Z2269,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),Z4018,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,Z2431⟩,⟨⟨Z500,Z3615,Z500,Z500⟩,⟨(R Z1321 u122 122),Z4082,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R u116 Z2685 116)⟩,⟨⟨(R u70 Z676 70),Z3863,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4146,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2203,Z2845⟩,⟨⟨Z863,Z3954,Z863,Z863⟩,Z1578,Z2330,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z3974,Z933,Z933⟩,Z1620,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3436,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4038,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1795,Z2468⟩,⟨⟨Z555,Z3690,Z555,Z555⟩,⟨Z1383,Z4102,Z1383,Z1383⟩,(R u71 Z1997 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3901,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1499,Z4167,Z1499,Z1499⟩,Z2235,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3303,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z981 116),Z3990,(R u116 Z981 116),(R u116 Z981 116)⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z422,Z3505,Z422,Z422⟩,⟨(R Z1187 u56 56),Z4054,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1852,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z590,Z3759,Z590,Z590⟩,⟨Z1405,Z4118,Z1405,Z1405⟩,Z2049,Z2791⟩,⟨⟨Z771,Z3922,Z771,Z771⟩,Z1528,Z2257,(R u116 Z3096 116)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3321,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z4006,Z1041,Z1041⟩,Z1707,Z2415⟩,⟨⟨Z460,Z3569,Z460,Z460⟩,⟨(R (R Z1292 u25 25) u58 58),Z4070,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1904 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3808,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1421,Z4134,Z1421,Z1421⟩,Z2154,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1561,Z2275,Z3173⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),Z4022,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2435⟩,⟨⟨Z507,Z3620,Z507,Z507⟩,⟨Z1354,(R Z4086 u56 56),Z1354,Z1354⟩,(R u70 Z1949 70),(R u116 Z2689 116)⟩,⟨⟨Z686,Z3873,Z686,Z686⟩,⟨(R Z1475 u89 89),Z4150,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2219 u105 105) u123 123),Z2854⟩,⟨⟨Z882,Z3958,Z882,Z882⟩,Z1583,Z2334,(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3283,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3978,Z942,Z942⟩,Z1624,Z2367⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3458,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4042,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,Z2474⟩,⟨⟨Z560,Z3710,Z560,Z560⟩,⟨Z1387,Z4106,Z1387,Z1387⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨Z739,Z3907,Z739,Z739⟩,Z1510,Z2239,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3307,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 Z990 116),Z3994,(R u116 Z990 116),(R u116 Z990 116)⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z433,Z3514,Z433,Z433⟩,⟨Z1198,Z4058,Z1198,Z1198⟩,Z1863,(R u116 Z2579 116)⟩,⟨⟨Z609,Z3775,Z609,Z609⟩,⟨Z1409,Z4122,Z1409,Z1409⟩,Z2060,Z2796⟩,⟨⟨Z778,Z3926,Z778,Z778⟩,Z1532,Z2261,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z4010,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1722,Z2420⟩,⟨⟨Z469,Z3591,Z469,Z469⟩,⟨Z1306,Z4074,Z1306,Z1306⟩,(R u6 Z1918 6),(R u116 Z2677 116)⟩,⟨⟨Z656,Z3823,Z656,Z656⟩,⟨Z1427,Z4138,Z1427,Z1427⟩,(R (R Z2164 u105 105) u122 122),Z2835⟩,⟨⟨Z846,Z3945,Z846,Z846⟩,Z1565,(R (R Z2299 u41 41) u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3386,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2450⟩,⟨⟨Z521,Z3635,Z521,Z521⟩,⟨(R (R Z1371 u89 89) u123 123),Z4090,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1958,(R u116 Z2693 116)⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1484,(R Z4154 u56 56),Z1484,Z1484⟩,Z2223,(R u116 Z2886 116)⟩,⟨⟨Z894,Z3962,Z894,Z894⟩,Z1601,Z2339,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3295,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z3982,Z952,Z952⟩,Z1629,Z2372⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4046,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u116 Z1828 116),Z2482⟩,⟨⟨Z572,Z3733,Z572,Z572⟩,⟨Z1391,Z4110,Z1391,Z1391⟩,Z2016,Z2761⟩,⟨⟨Z751,Z3912,Z751,Z751⟩,Z1514,Z2243,(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨Z161,Z3312,Z161,Z161⟩,⟨Z1011,Z3998,Z1011,Z1011⟩,Z1693,Z2394⟩,⟨⟨Z443,Z3534,Z443,Z443⟩,⟨Z1207,Z4062,Z1207,Z1207⟩,Z1879,Z2594⟩,⟨⟨(R Z628 u69 69),Z3782,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1413,Z4126,Z1413,Z1413⟩,Z2128,Z2802⟩,⟨⟨Z787,Z3930,Z787,Z787⟩,Z1537,Z2265,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3351,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1069 6),Z4014,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,Z2425⟩,⟨⟨Z474,Z3596,Z474,Z474⟩,⟨(R (R Z1317 u89 89) u122 122),Z4078,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1925 6),(R u116 Z2681 116)⟩,⟨⟨(R u70 Z668 70),Z3859,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1442,Z4142,Z1442,Z1442⟩,(R (R Z2168 u105 105) u122 122),Z2839⟩,⟨⟨Z854,Z3949,Z854,Z854⟩,Z1570,(R u125 Z2305 125),(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,Z1777,Z2460⟩,⟨⟨Z527,Z3654,Z527,Z527⟩,⟨Z1375,Z4094,Z1375,Z1375⟩,(R u7 Z1974 7),(R u116 Z2698 116)⟩,⟨⟨Z709,Z3881,Z709,Z709⟩,⟨Z1488,(R Z4158 u56 56),Z1488,Z1488⟩,Z2227,(R u116 Z2896 116)⟩,⟨⟨Z899,Z3966,Z899,Z899⟩,Z1611,Z2343,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3268,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z3971 u56 56),Z924,Z924⟩,Z1616,Z2357⟩,⟨⟨Z315,Z3432,Z315,Z315⟩,⟨(R u7 Z1124 7),Z4035,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,Z2465⟩,⟨⟨Z552,Z3677,Z552,Z552⟩,⟨Z1380,Z4099,Z1380,Z1380⟩,(R u71 Z1991 71),Z2710⟩,⟨⟨(R u71 Z723 71),Z3897,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1494,(R Z4164 u56 56),Z1494,Z1494⟩,Z2232,(R u116 Z2902 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3300,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),Z3987,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1638,Z2379⟩,⟨⟨(R u65 Z405 65),Z3498,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1168,Z4051,Z1168,Z1168⟩,(R u116 Z1837 116),Z2487⟩,⟨⟨Z578,Z3746,Z578,Z578⟩,⟨Z1402,Z4115,Z1402,Z1402⟩,Z2042,Z2782⟩,⟨⟨Z761,Z3919,Z761,Z761⟩,Z1523,Z2254,(R u59 Z3059 59)⟩⟩,⟨⟨⟨Z189,Z3318,Z189,Z189⟩,⟨Z1031,Z4003,Z1031,Z1031⟩,Z1701,Z2412⟩,⟨⟨Z454,Z3564,Z454,Z454⟩,⟨Z1269,Z4067,Z1269,Z1269⟩,(R Z1901 u69 69),(R u116 Z2627 116)⟩,⟨⟨(R u6 Z638 6),Z3803,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1418,Z4131,Z1418,Z1418⟩,(R (R Z2141 u41 41) u58 58),Z2819⟩,⟨⟨(R u1 Z804 1),Z3936,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,Z2270,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3375,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1079,Z4019,Z1079,Z1079⟩,Z1743,Z2432⟩,⟨⟨Z503,Z3616,Z503,Z503⟩,⟨Z1322,Z4083,Z1322,Z1322⟩,(R u70 Z1944 70),(R u116 Z2686 116)⟩,⟨⟨(R u70 Z677 70),Z3864,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4147,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2205,Z2849⟩,⟨⟨Z873,Z3955,Z873,Z873⟩,Z1579,Z2331,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3276,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z3975,Z935,Z935⟩,Z1621,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3437,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4039,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1796,Z2470⟩,⟨⟨Z556,Z3696,Z556,Z556⟩,⟨Z1384,Z4103,Z1384,Z1384⟩,(R u71 Z1999 71),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u71 Z730 71),Z3902,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,Z2236,(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3304,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z984 116),Z3991,(R u116 Z984 116),(R u116 Z984 116)⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z424,Z3509,Z424,Z424⟩,⟨Z1193,Z4055,Z1193,Z1193⟩,Z1854,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z596,Z3760,Z596,Z596⟩,⟨Z1406,(R Z4119 u56 56),Z1406,Z1406⟩,Z2051,Z2792⟩,⟨⟨Z772,Z3923,Z772,Z772⟩,Z1529,Z2258,(R u116 Z3098 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3322,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,(R Z4007 u56 56),Z1043,Z1043⟩,Z1710,Z2416⟩,⟨⟨Z463,Z3570,Z463,Z463⟩,⟨(R (R Z1293 u25 25) u58 58),Z4071,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1905,(R u116 Z2674 116)⟩,⟨⟨(R u6 Z648 6),Z3816,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1422,Z4135,Z1422,Z1422⟩,Z2156,(R Z2831 u56 56)⟩,⟨⟨(R u65 Z830 65),Z3942,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1562,Z2276,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4023,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1747,Z2443⟩,⟨⟨Z510,Z3623,Z510,Z510⟩,⟨Z1356,Z4087,Z1356,Z1356⟩,(R u70 Z1950 70),(R u116 Z2690 116)⟩,⟨⟨(R u7 Z688 7),Z3874,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1481,Z4151,Z1481,Z1481⟩,(R (R Z2220 u105 105) u123 123),Z2855⟩,⟨⟨Z886,Z3959,Z886,Z886⟩,Z1584,Z2335,(R u125 Z3239 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3291,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z3979,Z945,Z945⟩,Z1625,Z2368⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3467,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4043,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1823 u52 52),Z2476⟩,⟨⟨Z563,Z3712,Z563,Z563⟩,⟨Z1388,Z4107,Z1388,Z1388⟩,(R u71 Z2004 71),Z2758⟩,⟨⟨Z745,Z3908,Z745,Z745⟩,Z1511,Z2240,(R u59 (R u57 Z3010 57) 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3308,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 Z992 116),Z3995,(R u116 Z992 116),(R u116 Z992 116)⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨Z434,Z3515,Z434,Z434⟩,⟨Z1200,(R Z4059 u56 56),Z1200,Z1200⟩,Z1866,(R u116 Z2583 116)⟩,⟨⟨Z610,Z3776,Z610,Z610⟩,⟨Z1410,Z4123,Z1410,Z1410⟩,Z2061,Z2797⟩,⟨⟨Z781,Z3927,Z781,Z781⟩,Z1534,Z2262,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3337,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4011,Z1057,Z1057⟩,Z1724,Z2421⟩,⟨⟨Z471,Z3593,Z471,Z471⟩,⟨Z1307,Z4075,Z1307,Z1307⟩,(R u6 Z1920 6),(R u116 Z2678 116)⟩,⟨⟨(R u70 Z661 70),Z3824,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1428,Z4139,Z1428,Z1428⟩,(R Z2165 u105 105),Z2836⟩,⟨⟨Z847,Z3946,Z847,Z847⟩,Z1566,(R Z2300 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3388,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2455⟩,⟨⟨Z522,Z3642,Z522,Z522⟩,⟨(R (R Z1372 u89 89) u123 123),Z4091,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1962 7),(R u116 Z2694 116)⟩,⟨⟨(R u7 Z703 7),Z3878,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1485,Z4155,Z1485,Z1485⟩,Z2224,(R u116 Z2891 116)⟩,⟨⟨Z895,Z3963,Z895,Z895⟩,Z1607,Z2340,(R u125 Z3251 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3296,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z3983,Z963,Z963⟩,Z1634,Z2374⟩,⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4047,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,Z2483⟩,⟨⟨Z574,Z3735,Z574,Z574⟩,⟨Z1392,Z4111,Z1392,Z1392⟩,Z2022,Z2762⟩,⟨⟨Z752,Z3913,Z752,Z752⟩,Z1518,Z2250,(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨Z162,Z3313,Z162,Z162⟩,⟨Z1013,Z3999,Z1013,Z1013⟩,Z1695,Z2395⟩,⟨⟨Z446,Z3545,Z446,Z446⟩,⟨Z1210,Z4063,Z1210,Z1210⟩,Z1880,(R u59 Z2611 59)⟩,⟨⟨(R Z630 u69 69),Z3783,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1414,Z4127,Z1414,Z1414⟩,Z2132,Z2804⟩,⟨⟨Z789,(R Z3931 u56 56),Z789,Z789⟩,Z1538,Z2266,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1733,Z2427⟩,⟨⟨Z477,Z3611,Z477,Z477⟩,⟨(R (R Z1318 u89 89) u122 122),Z4079,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1926,(R u116 Z2682 116)⟩,⟨⟨(R u70 Z670 70),Z3860,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4143 u56 56),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R Z2169 u122 122),Z2840⟩,⟨⟨Z856,Z3950,Z856,Z856⟩,Z1571,(R u125 Z2318 125),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4031,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,Z2461⟩,⟨⟨Z548,Z3656,Z548,Z548⟩,⟨Z1376,Z4095,Z1376,Z1376⟩,(R u7 Z1976 7),(R u116 Z2699 116)⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1490,Z4159,Z1490,Z1490⟩,Z2228,(R u116 Z2897 116)⟩,⟨⟨Z902,Z3967,Z902,Z902⟩,Z1612,Z2345,(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3270,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z3972 u56 56),Z926,Z926⟩,Z1617,Z2358⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3433,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4036,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,Z2466⟩,⟨⟨Z553,Z3683,Z553,Z553⟩,⟨Z1381,Z4100,Z1381,Z1381⟩,(R u71 Z1993 71),Z2716⟩,⟨⟨(R u71 Z726 71),Z3898,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1496,Z4165,Z1496,Z1496⟩,Z2233,(R u116 Z2903 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3301,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),Z3988,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1639,Z2380⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3500,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1174,Z4052,Z1174,Z1174⟩,(R u116 Z1839 116),Z2541⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,⟨Z1403,Z4116,Z1403,Z1403⟩,Z2045,Z2783⟩,⟨⟨Z768,Z3920,Z768,Z768⟩,Z1525,Z2255,(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨⟨Z190,Z3319,Z190,Z190⟩,⟨Z1032,Z4004,Z1032,Z1032⟩,Z1704,Z2413⟩,⟨⟨Z457,Z3566,Z457,Z457⟩,⟨Z1283,Z4068,Z1283,Z1283⟩,(R Z1902 u69 69),(R u116 Z2630 116)⟩,⟨⟨(R u6 Z641 6),Z3805,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1419,Z4132,Z1419,Z1419⟩,(R (R Z2142 u41 41) u58 58),Z2820⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3937,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1550,Z2271,Z3158⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3376,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1086 70),Z4020,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1744,Z2433⟩,⟨⟨Z504,Z3618,Z504,Z504⟩,⟨(R Z1343 u25 25),Z4084,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1946 70),(R u116 Z2687 116)⟩,⟨⟨(R u70 Z679 70),Z3866,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u125 Z1458 125),Z4148,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2214,Z2850⟩,⟨⟨Z876,Z3956,Z876,Z876⟩,Z1581,Z2332,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3277,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3976,Z937,Z937⟩,Z1622,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3439,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4040,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2472⟩,⟨⟨Z557,Z3707,Z557,Z557⟩,⟨Z1385,Z4104,Z1385,Z1385⟩,(R u71 Z2000 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,Z2237,(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3305,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z986 116),Z3992,(R u116 Z986 116),(R u116 Z986 116)⟩,(R u1 Z1653 1),Z2384⟩,⟨⟨Z425,Z3510,Z425,Z425⟩,⟨Z1194,Z4056,Z1194,Z1194⟩,Z1857,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z599,Z3762,Z599,Z599⟩,⟨Z1407,Z4120,Z1407,Z1407⟩,Z2054,Z2793⟩,⟨⟨Z775,Z3924,Z775,Z775⟩,Z1530,Z2259,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3331,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),(R Z4008 u56 56),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,Z2418⟩,⟨⟨Z466,Z3575,Z466,Z466⟩,⟨(R (R Z1294 u25 25) u58 58),Z4072,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1909 6),(R u116 Z2675 116)⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1425,(R Z4136 u56 56),Z1425,Z1425⟩,Z2158,Z2833⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3943,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1563,Z2285,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3384,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z4024,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,Z2445⟩,⟨⟨Z516,Z3625,Z516,Z516⟩,⟨Z1365,Z4088,Z1365,Z1365⟩,(R u70 Z1951 70),(R u116 Z2691 116)⟩,⟨⟨(R u7 Z691 7),Z3875,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1482,Z4152,Z1482,Z1482⟩,(R Z2221 u123 123),Z2856⟩,⟨⟨Z889,Z3960,Z889,Z889⟩,Z1586,Z2336,(R u125 Z3240 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3292,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z3980,Z947,Z947⟩,Z1626,Z2369⟩,⟨⟨Z368,Z3469,Z368,Z368⟩,⟨(R u71 Z1150 71),(R Z4044 u56 56),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1824 u52 52),Z2477⟩,⟨⟨Z565,Z3713,Z565,Z565⟩,⟨Z1389,Z4108,Z1389,Z1389⟩,Z2005,Z2759⟩,⟨⟨Z746,Z3909,Z746,Z746⟩,Z1512,Z2241,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3309,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z3996,Z998,Z998⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z437,Z3524,Z437,Z437⟩,⟨Z1202,Z4060,Z1202,Z1202⟩,Z1869,Z2586⟩,⟨⟨Z612,Z3778,Z612,Z612⟩,⟨Z1411,Z4124,Z1411,Z1411⟩,Z2063,Z2800⟩,⟨⟨Z784,Z3928,Z784,Z784⟩,Z1535,Z2263,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3339,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z4012,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1725,Z2422⟩,⟨⟨Z472,Z3594,Z472,Z472⟩,⟨Z1309,Z4076,Z1309,Z1309⟩,(R u6 Z1921 6),(R u116 Z2679 116)⟩,⟨⟨(R u70 Z664 70),Z3830,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1430,Z4140,Z1430,Z1430⟩,(R (R Z2166 u105 105) u122 122),Z2837⟩,⟨⟨Z849,Z3947,Z849,Z849⟩,Z1567,(R (R Z2301 u41 41) u61 61),(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3401,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),(R Z4028 u56 56),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1772,Z2456⟩,⟨⟨Z524,Z3645,Z524,Z524⟩,⟨(R Z1373 u123 123),Z4092,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1965 7),(R u116 Z2696 116)⟩,⟨⟨(R u7 Z704 7),Z3879,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1486,Z4156,Z1486,Z1486⟩,Z2225,(R u116 Z2892 116)⟩,⟨⟨Z897,Z3964,Z897,Z897⟩,Z1609,Z2341,(R u125 Z3252 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3297,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z3984,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1635,Z2376⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3479,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1156 71),Z4048,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u116 Z1831 116),Z2484⟩,⟨⟨Z575,Z3737,Z575,Z575⟩,⟨Z1393,Z4112,Z1393,Z1393⟩,(R Z2034 u56 56),Z2770⟩,⟨⟨Z755,Z3914,Z755,Z755⟩,Z1519,Z2251,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨Z163,Z3314,Z163,Z163⟩,⟨Z1019,Z4000,Z1019,Z1019⟩,Z1696,Z2409⟩,⟨⟨Z448,Z3546,Z448,Z448⟩,⟨Z1212,Z4064,Z1212,Z1212⟩,Z1889,(R u59 Z2612 59)⟩,⟨⟨(R Z631 u69 69),Z3787,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1415,(R Z4128 u56 56),Z1415,Z1415⟩,Z2135,Z2806⟩,⟨⟨Z790,(R Z3932 u56 56),Z790,Z790⟩,Z1541,Z2267,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4016,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,Z2429⟩,⟨⟨Z478,Z3613,Z478,Z478⟩,⟨(R (R Z1319 u89 89) u122 122),Z4080,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1935 70),(R u116 Z2683 116)⟩,⟨⟨(R u70 Z673 70),Z3861,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4144,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2170,Z2841⟩,⟨⟨Z858,Z3952,Z858,Z858⟩,Z1572,(R Z2324 u105 105),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,Z2462⟩,⟨⟨Z549,Z3658,Z549,Z549⟩,⟨Z1377,Z4096,Z1377,Z1377⟩,(R u7 Z1977 7),Z2700⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1491,Z4161,Z1491,Z1491⟩,Z2229,(R u116 Z2898 116)⟩,⟨⟨Z905,Z3968,Z905,Z905⟩,Z1613,Z2346,Z3264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
