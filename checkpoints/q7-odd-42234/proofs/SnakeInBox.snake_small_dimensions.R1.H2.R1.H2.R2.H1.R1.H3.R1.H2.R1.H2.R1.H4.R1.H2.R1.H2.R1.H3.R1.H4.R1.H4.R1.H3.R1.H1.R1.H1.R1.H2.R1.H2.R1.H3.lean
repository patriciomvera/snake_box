import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 70926621089889) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 16912449541) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138589) (lf 6913040483)) (node (node (lf 663569) (lf 3490073) (lf 663569) (lf 663569)) (node (lf 90673421238059478307651620) (lf 16643981329) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115691421873) (lf 61030211084363)) (node (node (lf 50029859659795) (lf 3277119) (lf 50029859659795) (lf 50029859659795)) (node (lf 3691405331) (lf 12483067962) (lf 3691405331) (lf 3691405331)) (lf 7449862223) (lf 140203907735787)) (node (node (lf 87046200935750735069642768) (lf 3457387) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136901614297241) (lf 14899962010) (lf 1892535))) (node (node (node (lf 188423) (lf 141304224686305) (lf 188423) (lf 188423)) (node (lf 89464347790445215167578120) (lf 12885426183) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956091) (lf 1603338648727339044)) (node (node (lf 1253523) (lf 3227941) (lf 1253523) (lf 1253523)) (node (lf 7449485359) (lf 128653061865496) (lf 7449485359) (lf 7449485359)) (lf 9445602263833815416992) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058213) (lf 139650862661696) (lf 12685058213) (lf 12685058213)) (lf 15101206735) (lf 9372026984762365821102)) (node (node (lf 3422855203) (lf 3359091) (lf 3422855203) (lf 3422855203)) (lf 34638710399027) (lf 69825498701855) (lf 68726792364093))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 16643981319) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405487) (lf 13208364209366475784230)) (node (node (lf 47832446984211) (lf 3326251) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (lf 1630345) (lf 68726792429645)) (node (node (lf 1302559) (lf 3391835) (lf 1302559) (lf 1302559)) (node (lf 12819292327) (lf 138553095848026) (lf 12819292327) (lf 12819292327)) (lf 6376054807) (lf 141303419363565)) (node (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (lf 103366643761306) (lf 140202833862815) (lf 1720445434923434078))) (node (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 12885426193) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751483038) (lf 62129454227497)) (node (node (lf 18143619768329) (lf 3408183) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 102266795671606) (lf 132503030849705) (lf 132503030849705)) (lf 5436448843) (lf 69826572574823)) (node (node (lf 10671579287) (lf 3342691) (lf 10671579287) (lf 10671579287)) (node (lf 31339638497305) (lf 131956831289446) (lf 31339638497305) (lf 31339638497305)) (lf 1794139) (lf 8892402629997261095088)) (node (node (lf 56627600613411) (lf 139269) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311901) (lf 53332689952801) (lf 70927023841401)))) (node (node (node (node (lf 286739) (lf 141304359002361) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 1105937) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139100905971885) (lf 7181492323)) (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 17046683665) (lf 15906218155) (lf 15906218155)) (lf 106115691323553) (lf 61030076801067)) (node (node (lf 10404368998033204142098) (lf 3408193) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 132507192058063)) (node (node (lf 123705863954585) (lf 3309933) (lf 123705863954585) (lf 123705863954585)) (lf 101716973658265) (lf 68725987057755) (lf 8658034793))) (node (node (node (lf 1237127) (lf 141303956250817) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 14630469639) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956079) (lf 61029942616163)) (node (node (lf 12147990681) (lf 3227943) (lf 12147990681) (lf 12147990681)) (node (lf 4228243495) (lf 139648178307096) (lf 4228243495) (lf 4228243495)) (lf 5570650179) (lf 62129722712165)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (lf 1080987069898670224) (lf 62129856946281)) (node (node (lf 6644097059) (lf 3506547) (lf 6644097059) (lf 6644097059)) (lf 34638576115739) (lf 69825364451359) (lf 1711436585126035516))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 58827026554915) (lf 17046683655) (lf 58827026554915) (lf 58827026554915)) (lf 106115691372703) (lf 16040911015)) (node (node (lf 87421443301523) (lf 3244337) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (lf 127557309087880) (lf 139104396091627)) (node (node (lf 6375612447) (lf 3195229) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813353) (lf 128657893703776) (lf 31339772813353) (lf 31339772813353)) (lf 47834326425623) (lf 132507192074417)) (node (node (lf 88253503491431971867082756) (lf 3473789) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026797) (lf 140202699612367) (lf 14093889002892771967038))) (node (node (node (lf 1695889) (lf 3326221) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 14630469649) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356260913) (lf 136905372803303)) (node (node (lf 10330428900450345598984) (lf 3277113) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 123157516910646) (lf 132504104607917) (lf 132504104607917)) (lf 7315529805) (lf 69826572574767)) (node (node (lf 14966579351) (lf 3457381) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023593) (lf 131957099724906) (lf 66524816023593) (lf 66524816023593)) (lf 51133398278171) (lf 811091)) (node (node (lf 56628003266595) (lf 12080021509) (lf 56628003266595) (lf 56628003266595)) (lf 95509714830349899919622172) (lf 53332555735073) (lf 70927023808625)))) (node (node (node (node (lf 1204359) (lf 141304358969569) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 11274616839) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697948) (lf 7181459491)) (node (node (lf 3422773267) (lf 3178785) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 100065759117336) (lf 12684992677) (lf 12684992677)) (lf 141300197728441) (lf 13355929156955920744490)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 119859653066816) (lf 33538930286629) (lf 33538930286629)) (lf 16040714439) (lf 140203773485287)) (node (node (lf 123708011454621) (lf 3285391) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184553) (lf 68725987057741) (lf 17249018041))) (node (node (node (lf 9739988966106397196292) (lf 9482770506747171700928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 819207) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705591) (lf 61029808365639)) (node (node (lf 98966516727954) (lf 3408169) (lf 98966516727954) (lf 98966516727954)) (node (lf 11879702695) (lf 105564391079976) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 59930565189677)) (node (node (lf 6241624093) (lf 3408215) (lf 6241624093) (lf 6241624093)) (node (lf 34638307581975) (lf 138552827412566) (lf 34638307581975) (lf 34638307581975)) (lf 6107586627) (lf 62129856913457)) (node (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (lf 11584825526706189451290) (lf 123710025195735) (lf 140754468831420))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 11274616849) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309487) (lf 1908841)) (node (node (lf 118208171548823) (lf 3277107) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 123157382692916) (lf 62126769446953) (lf 62126769446953)) (lf 50033081278531) (lf 138554573168874)) (node (node (lf 4228112407) (lf 3342687) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558553) (lf 139653010145376) (lf 35737953558553) (lf 35737953558553)) (lf 122060220711062) (lf 132507057856721)) (node (node (lf 99517145063587) (lf 3383707) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 9371954918370892693662) (lf 17249067199))) (node (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 819217) (lf 4094009387) (lf 4094009387)) (lf 35738222010417) (lf 136904835915945)) (node (node (lf 12416458905) (lf 3522875) (lf 12416458905) (lf 12416458905)) (node (lf 8855301943827497320592) (lf 131953610063926) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436465223) (lf 69826438324303)) (node (node (lf 35736342749209) (lf 3424615) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719541) (lf 136355548954736) (lf 106115288719541) (lf 106115288719541)) (lf 50033349713947) (lf 2089209)) (node (node (lf 88859811084653856798556166) (lf 14362001413) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187741) (lf 141302345490593) (lf 70927023743041)))) (node (node (node (node (lf 73733) (lf 141304358772929) (lf 73733) (lf 73733)) (node (lf 57727649128485) (lf 12214255623) (lf 57727649128485) (lf 57727649128485)) (lf 1564735) (lf 59930162520101)) (node (node (lf 1269907) (lf 3424547) (lf 1269907) (lf 1269907)) (node (lf 1433647) (lf 119856968712216) (lf 1433647) (lf 1433647)) (lf 9445602264933595545776) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (node (lf 1387141674136125476) (lf 128655746220096) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 62128917192783) (lf 140203773485231)) (node (node (lf 8265006124671624773776) (lf 3408241) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9150449853405433594024) (lf 53332690034775) (lf 2072701))) (node (node (node (lf 237585) (lf 9482761497348356702400) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 15704342535) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216672799) (lf 13208364209916567371846)) (node (node (lf 47830836387863) (lf 3162411) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 11275108392) (lf 12819226795) (lf 12819226795)) (lf 15503843527) (lf 62129722662989)) (node (node (lf 12684861595) (lf 3539287) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 126458467762266) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6376054867) (lf 111225898279995991998988336)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 123710025162959) (lf 2089087))) (node (node (node (lf 385031) (lf 3211529) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 12214255633) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866527) (lf 66528037642343)) (node (node (lf 7895918115861830975622) (lf 3473717) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494649641645356941328) (lf 131953475846196) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 12175328513094859710530) (lf 1957999)) (node (node (lf 10805829787) (lf 3490145) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136281) (lf 16643981412) (lf 66524279136281) (lf 66524279136281)) (lf 8120967193) (lf 141303419314353)) (node (node (lf 98967590576290) (lf 3506559) (lf 98967590576290) (lf 98967590576290)) (lf 35738221977645) (lf 53332690051153) (lf 17114718399))) (node (node (node (lf 1187857) (lf 3162391) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 15704342545) (lf 7315267629) (lf 7315267629)) (lf 96718788228421268288176160) (lf 16175145129)) (node (node (lf 1269787) (lf 3309885) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 105565599039546) (lf 3557187619) (lf 3557187619)) (lf 6375989323) (lf 110620845065368920025317422)) (node (node (lf 53328528777241) (lf 3211625) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719529) (lf 139654620758136) (lf 106115288719529) (lf 106115288719529)) (lf 12765570287405265141786) (lf 2089191)) (node (node (lf 127004935774371) (lf 15435874309) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021045) (lf 140752589668512) (lf 70926889590849))))) (node (node (node (node (node (lf 155655) (lf 70926621089857) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 17046683653) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472885) (lf 7181475939)) (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 16644186232) (lf 11879686315) (lf 11879686315)) (lf 106115691389105) (lf 61030211084331)) (node (node (lf 50031738740763) (lf 3309887) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (lf 14027448523) (lf 132507192090831)) (node (node (lf 106113677910173) (lf 3539307) (lf 106113677910173) (lf 106113677910173)) (lf 106115288703145) (lf 14698496154) (lf 1761463))) (node (node (node (lf 319495) (lf 141304224686273) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 12886007872) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356211759) (lf 1603340847750594596)) (node (node (lf 12147990675) (lf 3309861) (lf 12147990675) (lf 12147990675)) (node (lf 3154468903) (lf 131951596797976) (lf 3154468903) (lf 3154468903)) (lf 5033746499) (lf 129758144315562)) (node (node (lf 981886983818403986) (lf 3178833) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366442524836) (lf 119861129461846) (lf 103366442524836) (lf 103366442524836)) (lf 16174948559) (lf 9372026984762097385646)) (node (node (lf 6644080675) (lf 3391859) (lf 6644080675) (lf 6644080675)) (lf 33539064487979) (lf 69825364451415) (lf 1711438235534458972))) (node (node (node (lf 630813) (lf 3227907) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 16644104312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405471) (lf 16040927463)) (node (node (lf 47832447049751) (lf 3522861) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 138549740404776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1908945) (lf 68726792429613)) (node (node (lf 2214846491) (lf 3440987) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 139652607492186) (lf 855785096552431766) (lf 855785096552431766)) (lf 5839052823) (lf 132507192107217)) (node (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (lf 104466155389082) (lf 122610245099727) (lf 1720445434923434046))) (node (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 12886089792) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588483047582) (lf 66527500738601)) (node (node (lf 2214797335) (lf 3424567) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607919) (lf 105565330604086) (lf 132504104607919) (lf 132504104607919)) (lf 6241755211) (lf 62129856897103)) (node (node (lf 12819095707) (lf 3375461) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119913) (lf 136354877866086) (lf 66524279119913) (lf 66524279119913)) (lf 52233044189259) (lf 9445818464107209818288)) (node (node (lf 30239724216359) (lf 1187845) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 6510321745) (lf 70927023841393)))) (node (node (node (node (lf 548883) (lf 141304359002353) (lf 548883) (lf 548883)) (node (lf 8486322024707362447494) (lf 1187975) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100905971869) (lf 6913024067)) (node (node (lf 1204243) (lf 3440925) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 141300197744817) (lf 13355938164705535475786)) (node (node (lf 10404369013426501156891) (lf 3440961) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538930286643) (lf 138550948364346) (lf 33538930286643) (lf 33538930286643)) (lf 14966972619) (lf 132507192058031)) (node (node (lf 123708011454623) (lf 3342701) (lf 123708011454623) (lf 123708011454623)) (lf 136901614280873) (lf 53332555816989) (lf 8121032761))) (node (node (node (lf 1368199) (lf 141303956119745) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 14630838362) (lf 101716168335525) (lf 101716168335525)) (lf 69823350956063) (lf 61029942616135)) (node (node (lf 1286297) (lf 3309863) (lf 1286297) (lf 1286297)) (node (lf 7449468967) (lf 98967321215016) (lf 7449468967) (lf 7449468967)) (lf 6644392003) (lf 68727060930667)) (node (node (lf 6241361947) (lf 3227987) (lf 6241361947) (lf 6241361947)) (node (lf 31339772698647) (lf 128657222615126) (lf 31339772698647) (lf 31339772698647)) (lf 6107619411) (lf 70926084202605)) (node (node (lf 3422904355) (lf 3539315) (lf 3422904355) (lf 3422904355)) (lf 11584834534455804051498) (lf 69825364418639) (lf 14020102025498287898684))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 17046757502) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117047) (lf 131407143297191)) (node (node (lf 100615582834835) (lf 3309873) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446959) (lf 105565196386356) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 132507057873069)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813337) (lf 131956428636256) (lf 31339772813337) (lf 31339772813337)) (lf 52232641372183) (lf 141303419363537)) (node (node (lf 88255274378863047984037892) (lf 3506557) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026781) (lf 140202699612319) (lf 1720444884026638398))) (node (node (node (lf 1302663) (lf 3162383) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 70922862583869) (lf 16175145191)) (node (node (lf 10268893321) (lf 3359035) (lf 10268893321) (lf 10268893321)) (node (lf 132504104607913) (lf 12214632502) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109) (lf 69826438324327)) (node (node (lf 14966841503) (lf 3539301) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023577) (lf 136355146301546) (lf 66524816023577) (lf 66524816023577)) (lf 51133398212635) (lf 811059)) (node (node (lf 56628540137507) (lf 12214255621) (lf 56628540137507) (lf 56628540137507)) (lf 95509714816837451367415836) (lf 106390194929471084095471648) (lf 70927023808609)))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 11275395112) (lf 31338833174565) (lf 31338833174565)) (lf 9298023808194401632412) (lf 106993846205060452603936802)) (node (node (lf 5570256915) (lf 3211553) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 102264782405656) (lf 15906218149) (lf 15906218149)) (lf 106115557105825) (lf 13355938164155175485482)) (node (node (lf 120407060603027) (lf 3211591) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 123158187999296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040845519) (lf 131407411994831)) (node (node (lf 123708011454617) (lf 3309935) (lf 123708011454617) (lf 123708011454617)) (lf 136902151184537) (lf 68725987057693) (lf 16712016057))) (node (node (node (lf 9740061023700435124228) (lf 9482770506747171569856) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 1106020) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705583) (lf 61029808365607)) (node (node (lf 1237015) (lf 3424553) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 117659019165736) (lf 12819243183) (lf 12819243183)) (lf 12027664488512300269574) (lf 68726792478797)) (node (node (lf 10478164998020239958042) (lf 3424599) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11437260579666835947558) (lf 139652339056726) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6107586579) (lf 70926084202545)) (node (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (lf 11584834533905444192282) (lf 123710025195727) (lf 17181941948))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 10994736881380318609451) (lf 11275477032) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 105015911309471) (lf 62129454243941)) (node (node (lf 118209782161559) (lf 3375413) (lf 118209782161559) (lf 118209782161559)) (node (lf 91880723694654925561987088) (lf 12080414772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 58829979639883) (lf 131957302050988)) (node (node (lf 6375596055) (lf 3375457) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023607) (lf 15435874404) (lf 66524816023607) (lf 66524816023607)) (lf 8120967255) (lf 132507057856689)) (node (node (lf 99517413499043) (lf 3408255) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 9371950412022486253726) (lf 141304358887647))) (node (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 1187940) (lf 7315234859) (lf 7315234859)) (lf 35738221944865) (lf 15638257833)) (node (node (lf 12416393353) (lf 3178813) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827497287824) (lf 136351656640566) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6376005711) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 3457383) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974313) (lf 138554572243056) (lf 101717107974313) (lf 101717107974313)) (lf 12765570287955625001034) (lf 2040039)) (node (node (lf 88859811120685952352403462) (lf 14630469637) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472891) (lf 141302345375905) (lf 70927023611969)))) (node (node (node (node (lf 303109) (lf 141304224751857) (lf 303109) (lf 303109)) (node (lf 57728185999397) (lf 12214919222) (lf 57728185999397) (lf 57728185999397)) (lf 35738356244535) (lf 59930430971941)) (node (node (lf 10403111059) (lf 3457315) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 123155503644696) (lf 3288719403) (lf 3288719403)) (lf 9445602264933595545760) (lf 131407411765419)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (node (lf 1387141674337476644) (lf 131954281152576) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 62128917192781) (lf 9372026984762366017742)) (node (node (lf 1335331) (lf 3441009) (lf 1335331) (lf 1335331)) (lf 9150449853405433594008) (lf 69825498701915) (lf 70926889492573))) (node (node (node (lf 368657) (lf 3162371) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 15704580202) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96111964126363120197550110) (lf 13208364209916567371814)) (node (node (lf 47832447000599) (lf 3195179) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 126455112319016) (lf 16040452267) (lf 16040452267)) (lf 15503909063) (lf 62129722662957)) (node (node (lf 1319069) (lf 3178841) (lf 1319069) (lf 1319069)) (node (lf 11437260579116744491030) (lf 128657491050586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5839151175) (lf 111225898279995991730552880)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (lf 104466222637226) (lf 140202833862871) (lf 70927023726655))) (node (node (node (lf 647175) (lf 3227913) (lf 647175) (lf 647175)) (node (lf 129204227498147) (lf 12215001142) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833775) (lf 62129454243881)) (node (node (lf 7896026202252887867526) (lf 3506485) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751783085) (lf 136351522422836) (lf 106114751783085) (lf 106114751783085)) (lf 129207314800843) (lf 62129856929895)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542185) (lf 16912449636) (lf 35737953542185) (lf 35737953542185)) (lf 189122443132952) (lf 141303419117745)) (node (node (lf 98967590600869) (lf 3539327) (lf 98967590600869) (lf 98967590600869)) (lf 35738221977629) (lf 53332690051105) (lf 17114587327))) (node (node (node (lf 139273) (lf 3211543) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 15704662122) (lf 4094009381) (lf 4094009381)) (lf 96718788228421268019740704) (lf 16712016041)) (node (node (lf 32437673631771) (lf 3162431) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187603) (lf 117660227125306) (lf 3557187603) (lf 3557187603)) (lf 7449731147) (lf 110621361578709332567638062)) (node (node (lf 53330676293661) (lf 3359083) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288719513) (lf 139654889193596) (lf 106115288719513) (lf 106115288719513)) (lf 122610245001371) (lf 2089175)) (node (node (lf 100617059377319) (lf 15704342533) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 1153045214564843680) (lf 70926889525345))))) (node (node (node (node (node (lf 286727) (lf 70926620958785) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 139271) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472877) (lf 6778806339)) (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 106115691389089) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 128655343566906) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 132507192090799)) (node (node (lf 123705863954589) (lf 3178861) (lf 123705863954589) (lf 123705863954589)) (lf 106115288703129) (lf 122060489179290) (lf 1144050660230742198))) (node (node (node (lf 581639) (lf 141304224555201) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 14362001415) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356211743) (lf 1603340847951945764)) (node (node (lf 1286291) (lf 3162407) (lf 1286291) (lf 1286291)) (node (lf 4228243499) (lf 136349643374616) (lf 4228243499) (lf 4228243499)) (lf 5570617411) (lf 130857655943338)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (lf 132506252353743) (lf 9372022478413690945710)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 33539064422427) (lf 52232909938719) (lf 1711438235534458940))) (node (node (node (lf 630829) (lf 3260675) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 16912449543) (lf 1400875) (lf 1400875)) (lf 140200686117051) (lf 15638257831)) (node (node (lf 84022336846697872777953286) (lf 3178801) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 139649252048936) (lf 1450033) (lf 1450033)) (lf 1712265) (lf 110016382146554406048989228)) (node (node (lf 2214846487) (lf 3490139) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 15033204832) (lf 1515577) (lf 1515577)) (lf 52232641470535) (lf 132507192107185)) (node (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 140202699612375) (lf 1720445434923302974))) (node (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 14362001425) (lf 129205167022243) (lf 129205167022243)) (lf 9371806279240076607646) (lf 66528037642281)) (node (node (lf 1677910025) (lf 3473719) (lf 1677910025) (lf 1677910025)) (node (lf 106114751766697) (lf 117659958689846) (lf 106114751766697) (lf 106114751766697)) (lf 7315497035) (lf 62129856897071)) (node (node (lf 14966579355) (lf 3391845) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119897) (lf 138553901154406) (lf 66524279119897) (lf 66524279119897)) (lf 52233044189211) (lf 9445818464106941382832)) (node (node (lf 56628003282983) (lf 10200743941) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810909) (lf 8657838173) (lf 70927023841377)))) (node (node (node (node (lf 548899) (lf 141304359002337) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 10200743943) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7084401006900703232156) (lf 6913024035)) (node (node (lf 1812127763) (lf 3490079) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 92369177608216) (lf 12685025453) (lf 12685025453)) (lf 141300197744801) (lf 13355938164705535475754)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638579237) (lf 139650460008506) (lf 31339638579237) (lf 31339638579237)) (lf 16040714443) (lf 140203907735759)) (node (node (lf 106113677893785) (lf 3162479) (lf 106113677893785) (lf 106113677893785)) (lf 136901614280857) (lf 68725718605901) (lf 1693423836756508728))) (node (node (node (lf 1630343) (lf 141303419248833) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 15033171975) (lf 128104984289447) (lf 128104984289447)) (lf 34638576148527) (lf 61029942616103)) (node (node (lf 1482905) (lf 3326247) (lf 1482905) (lf 1482905)) (node (lf 7449600047) (lf 100066832859176) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 68726792478821)) (node (node (lf 4093911069) (lf 3277139) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680295) (lf 131955757547606) (lf 34638307680295) (lf 34638307680295)) (lf 5839151171) (lf 62129856946257)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051482) (lf 69825364418591) (lf 141304224653501))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 10200743953) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117039) (lf 15503777959)) (node (node (lf 118207768879251) (lf 3326257) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 117659824472116) (lf 62125695672361) (lf 62125695672361)) (lf 50032947060803) (lf 139104127639725)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136309) (lf 136354475212896) (lf 66524279136309) (lf 66524279136309)) (lf 12617996332616565440534) (lf 132507191877809)) (node (node (lf 88255274414894044026257412) (lf 3539325) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311931) (lf 8265145767599913156766) (lf 17249067247))) (node (node (node (lf 1433735) (lf 3211535) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 15033171985) (lf 3288703019) (lf 3288703019)) (lf 35738356228129) (lf 132506789404841)) (node (node (lf 12416393367) (lf 3391803) (lf 12416393367) (lf 12416393367)) (node (lf 7084346957107568115856) (lf 126456051843126) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1695823) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 3359079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279021593) (lf 138554169589866) (lf 66524279021593) (lf 66524279021593)) (lf 52232909905995) (lf 679987)) (node (node (lf 56628540203047) (lf 12482723845) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187765) (lf 141302345490641) (lf 70927023808577)))) (node (node (node (node (lf 1335443) (lf 141304358904033) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 12080021511) (lf 31339370061863) (lf 31339370061863)) (lf 9298010295745849426076) (lf 59930430972003)) (node (node (lf 10109185075051814371347) (lf 3277089) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 15906349229) (lf 105563317338136) (lf 15906349229) (lf 15906349229)) (lf 141300197728433) (lf 131407546245323)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (node (lf 1387141674337476658) (lf 12885721152) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 8781650092566125297862) (lf 131407411994799)) (node (node (lf 7084274890716363292816) (lf 3342703) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 136901614182553) (lf 12839366271999406604316) (lf 141303956185273))) (node (node (node (lf 11342651529) (lf 9482770506746634698944) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289445) (lf 15435874311) (lf 128104984289445) (lf 128104984289445)) (lf 69823216705567) (lf 56631493189671)) (node (node (lf 30238247673875) (lf 3457321) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 119858042454056) (lf 16040468655) (lf 16040468655)) (lf 12027736546106338197510) (lf 68726792478765)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 123159932829786) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12470404365078690807826) (lf 111225898279995991999184976)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 140202833862875) (lf 16980476092))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 12080021521) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866551) (lf 66527500755045)) (node (node (lf 118209782145171) (lf 3391797) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494582086001678942224) (lf 126455917625396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979607107) (lf 138554371817644)) (node (node (lf 6375858207) (lf 3408225) (lf 6375858207) (lf 6375858207)) (node (lf 31339772715033) (lf 15704342628) (lf 31339772715033) (lf 31339772715033)) (lf 6510272537) (lf 141303419347121)) (node (node (lf 99517413531813) (lf 3441023) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 1843297) (lf 141304358756543))) (node (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 15435874321) (lf 3288703013) (lf 3288703013)) (lf 96718788228421268288241712) (lf 16712081641)) (node (node (lf 101715631349897) (lf 3195197) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691421747) (lf 138550679928886) (lf 3691421747) (lf 3691421747)) (lf 7449747535) (lf 69826438291535)) (node (node (lf 53330676293663) (lf 3506535) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107974297) (lf 139654083887216) (lf 101717107974297) (lf 101717107974297)) (lf 12765570287955625000986) (lf 2040023)) (node (node (lf 96218610196643) (lf 15033171973) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 140752589668560) (lf 70926889590897)))) (node (node (node (node (lf 1105927) (lf 141304224751841) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 12482723847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356244527) (lf 1603340847951945826)) (node (node (lf 10537345171) (lf 3178789) (lf 10537345171) (lf 10537345171)) (node (lf 3288719399) (lf 10201366552) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595480224) (lf 130857723322570)) (node (node (lf 120409073868947) (lf 3244363) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685090997) (lf 136352327729216) (lf 12685090997) (lf 12685090997)) (lf 12396644407632502292496) (lf 9372026984762366017710)) (node (node (lf 2617548835) (lf 3457393) (lf 2617548835) (lf 2617548835)) (lf 9150449853405433495704) (lf 69825498701911) (lf 70926889492541))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 16107044871) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96114251527134608856825886) (lf 13208337187768711561254)) (node (node (lf 30238650327059) (lf 3244331) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226791) (lf 128654135607336) (lf 12819226791) (lf 12819226791)) (lf 1035945575865442438) (lf 68727060930637)) (node (node (lf 12684894365) (lf 3227993) (lf 12684894365) (lf 12684894365)) (node (lf 12819308727) (lf 131956025983066) (lf 12819308727) (lf 12819308727)) (lf 5839151127) (lf 111225898279994892218925104)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 104466222637210) (lf 123710025162911) (lf 70927023595583))) (node (node (node (lf 385055) (lf 3293449) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548590) (lf 66527500754985)) (node (node (lf 7896026205551422750854) (lf 3522869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 138550545711156) (lf 132503030849709) (lf 132503030849709)) (lf 14631420107) (lf 69826572574827)) (node (node (lf 12819112095) (lf 3195235) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542169) (lf 17046683748) (lf 35737953542169) (lf 35737953542169)) (lf 189124053745688) (lf 9445818464107210014928)) (node (node (lf 1368103) (lf 57349) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 6510338129) (lf 1153061708313116862))) (node (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 16107044881) (lf 7315234853) (lf 7315234853)) (lf 96718788228420168508112928) (lf 1117024664621465768)) (node (node (lf 50029859676187) (lf 3211583) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (lf 6375989319) (lf 110621361574202983892762670)) (node (node (lf 53330676293657) (lf 3391851) (lf 53330676293657) (lf 53330676293657)) (lf 136902151184567) (lf 14899962058) (lf 2089143)) (node (node (lf 127005338443943) (lf 16107044869) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021021) (lf 1153045214564843680) (lf 70926889525313))))) (node (node (node (node (node (lf 548871) (lf 70926084087873) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 1187847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139101174472861) (lf 6778806307)) (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 141300197744825) (lf 59930564976683)) (node (node (lf 10404224882845128286226) (lf 3375425) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 92484965266054652776169490) (lf 131953878499386) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16040730831) (lf 140203907735783)) (node (node (lf 106113677910169) (lf 3195245) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184565) (lf 53332555817037) (lf 2039929))) (node (node (node (lf 1122439) (lf 141303956250849) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 14362402902) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956087) (lf 1892455)) (node (node (lf 1482899) (lf 3211559) (lf 1482899) (lf 1482899)) (node (lf 7449468971) (lf 138548666662936) (lf 7449468971) (lf 7449468971)) (lf 6644359235) (lf 1941613)) (node (node (lf 2214830107) (lf 3244369) (lf 2214830107) (lf 2214830107)) (node (lf 34638441930791) (lf 14362116182) (lf 34638441930791) (lf 34638441930791)) (lf 16175079633) (lf 1974385)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 34638576115755) (lf 69825364451407) (lf 1711438235534327868))) (node (node (node (lf 9887797121271134814212) (lf 3293443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 16912539772) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372719) (lf 16040911047)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 100067638165556) (lf 35737416622121) (lf 35737416622121)) (lf 1908873) (lf 110016824881924623630434348)) (node (node (lf 4228128799) (lf 3178845) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558581) (lf 126458870415456) (lf 35737953558581) (lf 35737953558581)) (lf 52232641470487) (lf 141303419363561)) (node (node (lf 55528894341157) (lf 3441021) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026805) (lf 122610245099679) (lf 14093889002892771967038))) (node (node (node (lf 1433745) (lf 3293453) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 14362484822) (lf 837765199746654370) (lf 837765199746654370)) (lf 1581121) (lf 13282160193960349040680)) (node (node (lf 3825410071) (lf 3522871) (lf 3825410071) (lf 3825410071)) (node (lf 132503030833321) (lf 119858981978166) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 69826572574799)) (node (node (lf 12819095703) (lf 3424613) (lf 12819095703) (lf 12819095703)) (node (lf 35737953443865) (lf 139653412798566) (lf 35737953443865) (lf 35737953443865)) (lf 51133398278219) (lf 9445818463007429755056)) (node (node (lf 56628540153895) (lf 11274616837) (lf 56628540153895) (lf 56628540153895)) (lf 95507501207548606221221916) (lf 6510321697) (lf 70927023841345)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 10201653272) (lf 1384489) (lf 1384489)) (lf 9298023808194401697964) (lf 7181459523)) (node (node (lf 5570224147) (lf 3522847) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 98966247473176) (lf 15906250925) (lf 15906250925)) (lf 106115557171361) (lf 13355938164705535279146)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 117660629778496) (lf 33538661834789) (lf 33538661834789)) (lf 14966972615) (lf 140203907735727)) (node (node (lf 123705863938201) (lf 3211631) (lf 123705863938201) (lf 123705863938201)) (lf 106115288604825) (lf 68725718605853) (lf 17249018089))) (node (node (node (lf 1122313) (lf 9482770506747171700960) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 15033491552) (lf 101716168335497) (lf 101716168335497)) (lf 34638576148511) (lf 57731273252903)) (node (node (lf 1482909) (lf 3375401) (lf 1482909) (lf 1482909)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 59930565189709)) (node (node (lf 6241394717) (lf 3359063) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 136353804124246) (lf 30239992635415) (lf 30239992635415)) (lf 5839151123) (lf 62129856946225)) (node (node (lf 87650737709102135901454371) (lf 3375481) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584834534455803985946) (lf 105784551419033653416149022) (lf 17181941996))) (node (node (node (lf 11544002704) (lf 3449251) (lf 11544002704) (lf 11544002704)) (node (lf 10994520702001000833058) (lf 10201735192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200686117023) (lf 1071984270166769830)) (node (node (lf 100615985504407) (lf 3195187) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (lf 58829979623499) (lf 139104396091565)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558569) (lf 138553498501216) (lf 35737953558569) (lf 35737953558569)) (lf 14967038151) (lf 141303419347177)) (node (node (lf 95119098552483) (lf 3359103) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 9371954918371161129118) (lf 17249067231))) (node (node (node (lf 1695879) (lf 3244303) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 15033573472) (lf 3020251173) (lf 3020251173)) (lf 70922862583857) (lf 16712016103)) (node (node (lf 10805780617) (lf 3440955) (lf 10805780617) (lf 10805780617)) (node (lf 8855234388183685070992) (lf 128655075131446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436465227) (lf 61030076833839)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (node (lf 94300641436780481776779288) (lf 139653681234026) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 52232909905947) (lf 203416228479026)) (node (node (lf 88858040197222780681601030) (lf 12885426181) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187757) (lf 123710025113761) (lf 70927023743073)))) (node (node (node (node (lf 10872832134) (lf 141304358904001) (lf 10872832134) (lf 10872832134)) (node (lf 31339370061861) (lf 12080701492) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808193998979228) (lf 57731139264549)) (node (node (lf 1237139) (lf 3391779) (lf 1237139) (lf 1237139)) (node (lf 8707709976289488486564) (lf 117657945423896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7121298999747529801888) (lf 131407546245291)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387139475112869924) (lf 126456722931776) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1712209) (lf 140203773485263)) (node (node (lf 8264866511433774596240) (lf 3375473) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7084382990303170461848) (lf 1826911) (lf 140754200363192))) (node (node (node (lf 756688309946753158) (lf 9482770504547611443392) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 101716705222793) (lf 15436144742) (lf 101716705222793) (lf 101716705222793)) (lf 69823216672815) (lf 61029808136231)) (node (node (lf 30238650343447) (lf 3522857) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 123156577386536) (lf 11745452199) (lf 11745452199)) (lf 14430101703) (lf 68727060930661)) (node (node (lf 1286299) (lf 3490135) (lf 1286299) (lf 1286299)) (node (lf 11437233557518980268054) (lf 14630551642) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1761367) (lf 111225898279995991999184944)) (node (node (lf 93469629776035) (lf 3473785) (lf 93469629776035) (lf 93469629776035)) (lf 103916399583387) (lf 123710025195679) (lf 140754468831420))) (node (node (node (lf 253959) (lf 3178761) (lf 253959) (lf 253959)) (node (lf 129204361732267) (lf 12080783412) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866543) (lf 57731273498665)) (node (node (lf 6715326495144419672198) (lf 3424565) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91882494649641645491191824) (lf 128654940913716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12175256455500821782594) (lf 138554573168812)) (node (node (lf 86441664369572614550798358) (lf 3440993) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279136297) (lf 16107044964) (lf 66524279136297) (lf 66524279136297)) (lf 8120885273) (lf 132507057660081)) (node (node (lf 94569275629730) (lf 3473791) (lf 94569275629730) (lf 94569275629730)) (lf 68723570860061) (lf 6510338141) (lf 17114718431))) (node (node (node (lf 927837191354318982) (lf 3391763) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 15436226662) (lf 4094042157) (lf 4094042157)) (lf 96718788228421268288241696) (lf 136905372803241)) (node (node (lf 828750302635278472) (lf 3277117) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959857203) (lf 139650191573046) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 69826438291503)) (node (node (lf 35736342732825) (lf 3539303) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (lf 12765570287955624935450) (lf 2039991)) (node (node (lf 100616656707747) (lf 819205) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665309) (lf 123709957996704) (lf 70926889590881)))) (node (node (node (node (lf 73735) (lf 141304224751809) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 12483354682) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356244511) (lf 13134568226422340206628)) (node (node (lf 12147957907) (lf 3195173) (lf 12147957907) (lf 12147957907)) (node (lf 4228259887) (lf 126454038577176) (lf 4228259887) (lf 4228259887)) (lf 9445602264933327044768) (lf 130857723322538)) (node (node (lf 837756402579759250) (lf 3293515) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622757) (lf 138551351017536) (lf 12416622757) (lf 12416622757)) (lf 12396716465226540220432) (lf 8855513644349823500462)) (node (node (lf 2885984291) (lf 3482023) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 69825498701903) (lf 70926889361469))) (node (node (node (lf 368645) (lf 3195139) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 16107233392) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405495) (lf 13208364209916567142438)) (node (node (lf 47830836371475) (lf 3309867) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 131952670539816) (lf 16040452263) (lf 16040452263)) (lf 1908935) (lf 68727060930605)) (node (node (lf 1548445) (lf 3359067) (lf 1548445) (lf 1548445)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (lf 6376054855) (lf 132507192107241)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 140202833862863) (lf 69826438225983))) (node (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548574) (lf 66528037642341)) (node (node (lf 1253401) (lf 3359031) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 139650057355316) (lf 106114751783081) (lf 106114751783081)) (lf 15705161931) (lf 62129856929839)) (node (node (lf 14966595743) (lf 3309923) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023605) (lf 128658296356966) (lf 66524816023605) (lf 66524816023605)) (lf 189124053827608) (lf 9445818464107210014896)) (node (node (lf 30239321546787) (lf 1105925) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311917) (lf 6510338081) (lf 2105473))) (node (node (node (lf 401425) (lf 3277079) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 16107315312) (lf 7315365933) (lf 7315365933)) (lf 106115691421881) (lf 1925227)) (node (node (lf 50031738724379) (lf 3244351) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405347) (lf 123157785346106) (lf 3691405347) (lf 3691405347)) (lf 7449731143) (lf 132507192090855)) (node (node (lf 87045020344130017658339344) (lf 3441003) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 101717107875993) (lf 122060489179290) (lf 1892567)) (node (node (lf 127005875314855) (lf 16643981317) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138605) (lf 140752589553824) (lf 70926889394241))))))
set_option maxRecDepth 524288 in
private def p2474032 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be4439894f13252466123824d0aea15cc07f810509aa133c5da47c78fe210843e34411937a2462207c411009a103a661c823198330b43d94cbf86f207fc1204c2d880e30b265ec1910bf132ce5938653165132c653f87ef151532be28685030ec9329e38685230ec931e61c78c59832603da628c5970f8931062dc85f49867064c61948dd91ba31e43c6485588623242409c9fb0d5a27da195c4270f85039e4ff881301ce0cac3bb89eb196227a41a4867b13cd213e42a89cf0f950cae1a2879681cf1f7c40989ff01ce1ddc3ba87730ee227ac4f889f914060cac194834713de20ac41489f513fa324437089d5109e25c44fc85430c7e194c4fb49698f46214661189c081cf039c4f280ad13d1204e4ff8813196227a407389e5003631043bb877313d627e417a831711b221444b487970ca2329a620c38107260e544f589ef13ce1dcc3b889f91406079c2138c4090271f7c4ff8cb113d2314440989f510562074413881113de28044fe8a03195e3162409c7df196227a465989ef102620a450189fd0b3a006c3bb877313d627e417a86e1062e310c3e04cbb90aa273c6484cb399361f7c65889e900360bd418b88d310aa273c6598cb98b3a32d265bc9d112c532d621387c4926726d4499492f93a224ba659c771140532c607380ad13c932be2138c9a995b2ffc4b14cab994e27e2654c5df08f53216031843b120321c44c8890091eb26fc47a4c7d89e631f263fc383186531e642989ba989b0fb4191495187060bac24b487592a2212e031884b10e931161e983ac981b32943e049658a5616642ba484d8dea1f02073cc0d01cd0cc61fc87b481cf27c40738c4d13fe1dec501896513de0cc462287830efe27ac4fc843113da21343f08a0118ef0fcc3d9484d98ee2132622c3310ef6280c2ac89f501ce1e0c3bf89eb13f2311462089e918f21f846318a0098f331dc00d801918fe1f0c642878d13ce32a44dd4c4581ce3112198c0b30ef6280c2ac89f501ce1f7c41689fd0f061dfc63c89eb13f20cc45c786590dc226bc42a896d139e18fc3e084ad0b2e15424b2cc4d13fe27c43bd8a0301ce2592654c223116f214c45b49658efe27e463b87ed109b1e344d8884d12ca329e64f89f6916726d44594ca59846258a651cc990f4d32862018322993f006c60b4c9d887e0ef264dc77713d532665c988d6992f1b8464ac6010c71324e300863c992316743e24c0d817627ac2ab8c0c991f320c4584c8d8f82308c4a94c8b857a01da644c8d5121131f627a87c091ab271446a4c45988a278c3ba89ff0ab227d43bf89f903ce279c6428c7d0fc21fa450089fd0a4e17fc3d98191185931f663e8c8798461f0a642c6d90dc227f4293867905d61d92641c9c512c93206367804e98ff273c42a8c7d935e31dc3c64c7b975e22ba440c95b110131e63ef877f0eea27e44ff855913ea20944168a0113fa2e3c37089b3181e2fba63bc65513ed31d61e283bc98e71bac3204c7191be27444834c6f909e26ca441c9bd110531b64d989b5121531ae3d987af178704fc5e14c6982d6118a633c7c50a021f0a442c9bf1109319661287c498c7100c3d94c618dce1f0262fc855139e1f1262ec2eb093d316e1fc83bc98b3006c1ee831b11a6235446b8855109a213c4e78909138e1f0c23a872f0f49315e4db89730c7531561e687a6916b214445a4c538ede234c4e889a098a331344ff4c4f8b86136c2c24c4d8eea27c2625c7a7189326c4623c9c5138531163bd8a029887308c4694c4180360bd418b8333187f2ebc4694c3d888a2e8261dc84d12dd30e63f58c378b361f1261ac5270bf9305660a88b498670bac2504c3187060c8a617c85311b930b6202804e985726c44e288d5062d30a65e788d8984f1f0c612c9af184727444e74c218d6e27da60fcbff135d307639d8c1b936626d44cd4c198b121e9a60bc6010c4130564cf89b6915326b44544c13875623ae42a88ea98231e0c4f84c0f936a275248ac9ad122930363bb89fe981720843d74c098f0627aa603c8190b7617f25eecbdd11a9301625886090dda18e2601c2f707a60c4a600c7e10f192ffe4e8896c97fb180430f4bfb85ea2fe64e7885517ef234c18a4bf58536093a5f9c2650d492fc630186a90d192fbe3f087c297db180c356868a97d7180c3568be70d162fa64e0897b93a225ea5f3c3dd0fce1e925f2c6030d252f8e144804e97c31b6c5a34bdf92ca2f764e289b097b7030c0608bd497b30ccc31d8bd791ca25ce4cf897297ab07ac0f68b999732003a5e9c3bd02d616025e8c11d0b012f3e4288968979b02ec19a4bcb83ce0cca5e4c45707852f1e1fe8ba6978b1a7c5e1c295009d2f0615e81b6977f1c6434f4bbd90da2eee0238841908221825dcc6db0c752ede41d800e976b003c023883b137a217a5d9c333176326bc5d7c9d111bd2eb632f861e975724644de892297530a241dd4ba78d9a013a5d2c4db174717242be4ba187da0ef25cfc4310f852e7635b8b9b87ba1e925ccc063107e26fc4364b9790da018a5cac7a31727213c4e34b9186fe03da5c7c6590f192e3632f878c97172b5432c8ad897130d7c5714b8795c60da45564b8597062b8c1af8ac697070d341a98aca97032e045ac8b630ca62dc25c0cb8116a619645ab4b818caa197c5b04b7f964e154c5a24b7d813204dc08f8065009d) (ReplayFast.packedGroup 6 0x12d601284b48063020428e4019803200c228fc0810a3d00ce00c80329c0b0a147024e51870e3132726c0871c9912f601684bc8a53022429442ef810e0bba176c08705d90bce04382f2832b02140ca4037804e00da5fac26d17e9065e042819681af00a406b40d98052036206dc02901b5082e015820a81bb00a406e42f1810e0bc20ccc085033108260158208841b00ac10642078056081a6f6c0851bd920ee300860b0c1a003c0e5883b137a2272727c76b05fe072430f4e4d85060bc2725c17d06ba11da723c6e11c8d392626d857c9c8f309c5c74e45905219dc3cb4e43832617fa720c9cf0f8538fe36487b09c7b136c34e4e3b8a2614143b24e398ebe141c3b34e3789b61c4c34e4e35806a132228ac4db0a2938ce1a58bcc9303267c4c04e218b2e17da4bec31311af26d446b486d938a25f2430ce250de2018c43689bf10c2388435a86b3008d38c671383ba9387270c4d84e2f82ca0ef2716c6cb009d38ae5d387b09c5309741dd486b90d6018a713c28904d138962c98e2387ca1e9a710c7a50f460f941f18591008d387e15682ab0665387621c8e1b8b421f1270cc3e50629385e284869c90cf011c4a788669c2b1aac3d24de59bca1cd2709cd1710a235b2708c4a50c71383e0c8849c907f20fc007484185a6011c42088c69c1b0a7c14e83329c17098c1dd4e09878a0eea703c67b0f2d38160d981d89c0713d439e4e018a2e12b42644dff836a0eea6fec9cf0e6d37ee01a80f69bf316243d14df790a21e924e1c9c513861e926fac1eb0c1a18ea480c6e30dca018c480843c9be706e41214df18dd61f026f7c265077537b60ac8135032d265e01a8c7892db265c4b64deb905a37a629387649bcf1cdc6f2c7a5188e26626f1c3c3077604e45e24911937a24426f0c6010dc218ea4b8c9b512e218ea6efc6611a35377617e84310759376e5cf87c31bb310845714dd7809a1b4a22fc581052a04e4027445d88be01c422e4dd58872374e2d687c49ba31fa43c64d998ed636643e14dcf92e226d44ea87c29b9b2adc5a58b5115fe0b44210847497bb2f741894dcb8caa1e3460f863c9b932c141e68b189b8f1ffc6be4dc5869e370e17e841b0665268e4d1876e97b3079c5ec4c8b8056322a6e0c2e10e1e1d926dfc28d081936f617b82f515c136ee0e28db3196d36e652180769b6f1dc43bd8b2e9b6b18043018b5e90d726f44354db398520c4a6d8c6391b5f32b430e4dad827e32024c6c9bd131936ae03180c510e2264443f4da985ee0c4a6d3c6751b21369635687a29b471a9c5cac2d10e79259e30e8b9512cd3686329861c9b3f26d44b34d999b32275a6a0c6010cae35026cec6090dd634da6cdc9c711c60cd2473c90f11cd36664b986389b2f0de42504d958db21a7a6c9c1c5062d36460448083141601a425e84c89b1f30943e04d8d9af61f12689c089010e1b6437587630d9229ea67dc087010a106467d8d13093d33ee043808519f5303e3b787c1181e26926c5c67b099136263298c971a621f126c3cd310f813616416882714c62a0c6afc35f1abd360e04480870d4e1ab43b086ff14f5360662a8d7f98921e32695cd551a56296a6bec3dd0f4d348620c84211a4135ee612878c9af3275c39d899d933e26726afcd5f14ad35de21087c29aeb1aa46b74d73878e35c617b83149adf180c30f4bdb866a2f6c199486f90de018a666c36d199a294a4acc95b12b135b635587a29acf359c5374be997d21a326b5c6b70c3935a62ac8a4e9acf1dec6b2c55314cd358e2ab8d529ac30f4c3d34d5f86d6354a6aec66b14ee180453949b3971a1adc4d94ce98c0233a26adc9cd185e0c4a4e7c9cf132f27444cb4d598cc629ca6abc419078a125a6aac34d06b2295c6a9c0ad149d354642887a69a9f1e8c6a6c8510f81352e4d9878c9a93311c4aa4d478db6182431c4d4585ea0c4a693c08501060d141a9836b1a4e296a6a1c399015a0e7265bc1c517f9237e65b88de9a8307143104d3f84221cda69ec6a70c3934ee3bf8a769a73194433d8a7314a6180469bc1e70c7530ee0f3876f0c7630ec4d14d35866634ce4ea88e3936a238a698c9d51a5f26d44b84d2d81a60dec07b4d2b810a020c1a283651a4d34a634e8a7a9a4f293c692c0d301ed348e62d8a5e9a430ef452f4d1f8c0207ac31d4d1d838a0c6a60bc1c5182d346e16887369a3330fc19a4d178dba1f0265cc7f31971303630186a90dba1fbc606861e9a2b329430f4d1386fa296a688c3c50f6933360438083068a0d646664d0f97be187a61bc421186d343640587b09a17202c3d74d09810e020c32886630486294a683c77514cd34164ed890d88ee214e429890c9a071bac31c4d018b3a1f0267fc0bb19fb0bf419a4b939726259a67dc419086212741f98a5e99f31bac31d4cf78a5a20f267ac5970af933ce05d841b066933c63fc8cea99df20843db4ced8d4e1ed2675c6ad0f4933a60f3863c99cf1f7c3d94ce58ee629da671c6030d52197c30e4ce1801e229c41fc9bf107d2ef65de806299bf1dfc5334cdd85ea0cd266dc6930d1a139426b4cd98dd60caa66bc3c708ed33563c18a5a99a70d7c17b83c7062533461dd8a5e999f165c2c0485f90be011a4d9cb951365333612081ff14b5332e339836d14a52ede20c83ba907b20f45db4cc988320f1424e4cc787ba1fe43d34cc580c6)) (q (ReplayFast.packedGroup 6 0x3b1c4d88b490c0624b2752ce971d4a2ccc5598acd038a0bdc75589d511ae1ddc7598ae49d57397c3bb8ae49d4b3aac5a18ab5159e071417b8ea513aa235c3bb8ae71d670d2418b4eab8a563aac56e8b7b05ee1ddc3b98af51d662d92755c52b1d561dcc56a86010eee2b7c5638ecf05fa3aba755c52b05ee3aac2aa8ed1158a3ae449689d30eee3b3a768c2f71dc63b445908a1311a622643008ed58ee62d9a768caa908ce3b441c98ed50eee225c3cb877315ee25cc328867516ce079c5dc8b749dc70bdc62187771d9e275444d86011da23b863b98b169d9f1f1472f87c11d9e1bac76fc77315d93aae17b8b5114de2adc6218b131d8e2d24301892d13a61f043758eaa9dbb10c47644edb820a2ed276ccd17157d3b46300877314ee3b4276bc77316c93b565458b6f1d8e2c82767c4311ce23b3c5774ed3811a15e2768cec71b693b3e52d8ec6929329ac0088013129128261688a089d9b18043018b390e222cea765c2f712593a7674e81069d931ddc5634ec78f5e1ecc762c407174d3b0e30684b49d8310cc6d54ebf90fa21ba75ece5f1d771ddc5754eb98c023ade3b98aba9d6b1ddc5564eb38c023ac672f8eaf925a274a756c77715d13aae3b98b469d5305fc42488949d4f009427b84b5001e245a752ce5f1d471ddc573491d90862472750c60112593a7e56785991599310e2108a1318861f1274ec885172d3a6e74d836906be2aaa74dcab106c62b2a74cce9906ae0d8c5634e9995560d345564a13878e284a74bce971d322cd42d18b249d33166c2ce8b229d2f2d44599859916853a5617e83329d272d342c48b3e9d23141428784c89d1f106c1e684749d1b09946f14e8b8f1a2dfc3318ab70aa62aca744c51b0a322ef2743ce87155a0db45484e8786b20d5c5464e8595de1ab45754e8396a216245a14e8196ba198c5624e7f82be065a73ec2bb057e06da73dcaf31612397c5bc4e7984ca38b434f4e779c5a1a7273ac17d0bd539ce28784bc99f3182467c4e639bb2398a738c42108622b8a6ecc7c51cbe3762734ce691cdf2dbc3568b5c9cdb397c5788d1715dd39ae36d868a9cd32dbc7308b5c9ccf01a403285d09ccb36d4356861c9cc72be465a8ae09cc3180c30e4e4d9c9a2da43568b569cbf10c43e24ce996ba2b145b38ce915ed397628987231cb701c42e84e5980de01ac2e84a37947e28da72bc16901b92f865f08b489cab19843328b589c9f393c55683511519393e1b3834f1521393635586b716a936ee5608b0915b628bc5ac4d01968a156454e4c97968a162459b4b9d95d6286c5634a4b953202ec5734a3f947e2c942ab8a9a93bf277c3d187a507a62b442c48ace948f0bbc1478a4385061a7a51fc5530ab22a5a51dc9a30aa626aa51bcb4d165e15545524a3395a22b342a98ada945f0f4c35b8a1b19321e92515c92d0c7a152419b4a278d3a282c36b4a238cca1e3250fca8f07022b1a50dc1c51805285e3298aba93bf277c3d14a1385ee0d6c0e28312941f106c1a7847494171a7414486a494130bf420d834f03ce0ccc638847493bf2bfc2c48afc93a3070c5fe49c585ea393a4dfc6571b7526f63fe8b9c936b1f9468049ad8ca6325a03bc2af1c99006603d8018806701ec0194019803e0062019c01f0065004e00980768023004403b4017947e005a4d5ca27002d26a65118016934f286c00b49a5948e005a4d1ca2f002d26865218016933f292c00b49919476005a4c3ca17002d2586507801692bf28dc00b495d9466005a4adca13002d253e50f8016929328ac00b49459416005a4a0ca09002d01b6036801680d701ac00b402d805a005a015c02b002d009e0138016803b007400b490593be005a037c06f002d00a60148016808f2414023400f920a003a466c9051199230648288c0915b24144564063929e018a423c94f108d247e4a7891e90bb253c42e486593222192424c991109121164c88844911726b44454843935a210a49ec9ad127922864d688a090fb26b443e485b935a216a309c9bf0c2521de4df8876927f26fc4c34937937e252248dc9bf123522ee4df88ba913f26fc44f48fb937a23ea45cc9bd117122964de88a490f326f443c489b936a226a438c9b510e124b64e289a290e727144394095938a0252495c9c5128123b64e288ec9133274444c490f93a224fa140c90f0501055e487815691e3243c478486992b621a2468c95b1289233e4ad8936835f267c0d7476f93561dba461c9a90edd226e4d2876e913326843b74897934e1dba309c95d0c25223e4b08612911b257c3094535925a14d2445c92b0a690c1e468830690ef233c183428191860a020d7c89b035d21ce44b81ae90e322640d74157911e055a434c88d02ad04ce4458132812b21dc04a406390e6018a432c87100c5011e434804690c7218c023484990ca011a007c849001d211e423800e908b211400748439086003a5fdc34b17f5240637089009b6318046d84bd580462f524d9c7f5136520ee00d883a9b9718046e54cd98fda3362639c60918e5394e1ca8e069bc3194c6f04cbd872a37ea65bc657196d14764128cbc818f008406342d780fe0b5a16ac07f05a90b6603f82d882ff01f40bf418180fa0602169c07f05a5073600d81cc8393006c0e441cb8036072a062c021018907c601181f083df008c0f741f3804607ca259c0250965) (ReplayFast.packedGroup 6 0x3e8644c89630c3d3e7e3c18af69f3b16747cdc78315653e6603d807f044d3e5e7c58af29f2b2bcc7c9c59d1f153e4615082ab043d3e3e1538bbc9f1b177c23b4ebf866a387c75f80c69f171e0c5974f89878a1eca7c3c0f90b013df66408ba71ef93e163708b169f071dd45964f818eee398a7bfcb570dba2d527becb190dba2c6a7bdc77715c53de63bb8e709eef1dd45874f758eee28627b9c59d1ee31dd45594f6f99120c5278bcba71ccf096c34f4c43868e3ad2606cc431cce303478b8b7a9ed7057c24e4f63802200aa78bcf1715862ddc2ce83631ece26bc5d782f71ed61efc5988ac316ee0d8c7b1878316613d8e57a833303ce3d8a7b5cb3115862ddc1b18f6b1ecd3db634684e50d253dae4d78c23173e3ca278bcac316b62ddc1b18f67135e308c72f8af51362198c78b8f698f022d927b3c78d0cba154c5b28f658efe2cc27b1c77f16c930366068ac516f20d8c3d983c51eb723745ae4ed98d72146c39a4ecf8c061abc3464c0d9db23b3c1b1835b15062c74759845f1986165c5ac8b71038a39546064ecf8f661ebc14a839f1eb63b3c2cb8b7d0b013b3e76c87b3078a0e7c7b18ecf11ba29cc7638cc316aa345c5ab48dd838a198c46e8da89ec71ecc3d782951ec304fc2064f5f99063d760e286249eb71ecc1e28f5985ee2fe276cc7b3078a0bdc5298ac11db227547a98c2d1d353b66529845f0b2e1f142108ab11d8e330c76c8abc9ea7235c18a4e679886399c5bd8f530b3a3d5e3ba8b309eab275446b8d729ea73c145614e679cce3d465458c6a88bf1ecc22f87ae9ccf0bdc63587751ccd3d2e28584de9ccf1ecc3d78295078a0e7c0248a671cce10342c08cfb01f232447a1cf2707593cf63c18ae89e731b745cf4f2791e2276a792cb470dc22d2a78ac2f71e2932ee3708b9e988732ec6218b4f14de2adc5a28ad1038a1dd45a683630cc61e344d888d514262c4c7638b491e3f180c79d4c4399763ce46218aab15a6295c56e8acf0b363c7c56b8ec715961dd456d86631b193c7e2cd8aab0eea2b6c3318f250cc636345658a57135e308c68b8cc315b13b9e799892d1d7314cc4214d8d88420da46c64c439e7232ec17b8eb91dce310c1b18f2716b629cc59b8b550b363b1c58a8421078e1f144ea89db11ae31bc42983131e3e1e32793c1c506c60bdc615c66318553c5e0e286011e75310e7a18f4b1e7a310c3ba8f169dcf3ae479c8cbb15862ae45298ab5157a166c7638ab108421f144ea8c6f0eea2b0474d8f270f193ae679c8cbb1d722ae455a8ee70eea2b04793c6551e4d3b9e7738f4f8eea2b02773cee71e4f1dfc55d4c259d322ab43c68c251cbd3b9e2cd8f269d733ce465d8eb916822d6c2cd8ee70cc63cf2773ca01150a29147738f3d8eea2dda773c1c50c060d8c3c689b1135e320c46a8c230c3e3b9c6d44eb99e7a3ae47a5c59b0eea2cfa75ccf3d1e961dd45ac8e5518863ae27a6ca75146a2ef27a5cf3d1e8607146068c430eea3ae65418eb916393d267518b3e9e871dd45ac4f3d86c63d0c2cd8b370c0607143318f3c9e873d0c331865d1e8f1dfc5a94f4386c61e344d889af18461f1468b84211e86180c7a2c1c51e753d0e5398b571e83330c58a4f3f8f062baa79ccf3919753cf63c68f3b13613ce656f8f390eea2de279dcc830c413ce617b8b5d158a07147408363185730ac3c64f378efe2ce279ac78315cd3cce3078f318a6224b20d7c97305ee182449685330a623cbc31d86ef10de210c12681bb035d3cbe0f281e117313cb61e383149e571bac6c7cd8f0f193ca63c18af49e4f1bac3e089d518de3c963c687831d313c8e3c18af29e330f1c5b18abb1e320d7c790ccd31e3f086423a4f1d95823bcc5b84f1b85a211d278ccb6315760d8c3c64f179d662c7278ac3cf03820c4a789c227044a06740f94f118a6614c40818b989e1f006c18b4f0d8eee2bd2785c78115a93c263c08ae69e0f23bc4a1891907553c163bb8af51dfe3b5a781cc911c963c0642989da9dff397c218834903ce3bea77ec8e31d293bee6998e949df30b1c5de4ef78ee62b5277ac43117953bce168835b08e93bc61c987969ddf10c419a4c0f8c121bac6074eed93a61f02775cb791dd32d442a98b329da31e0459c4ebd8f022d8a65dce9719762d6c55c8ad316ba2c9c59b82f70a562dfc5ac8ebd13aa276c46b88e31136214c7688b1508420d6c1e38da908ea08441998eba9da329cc7638b550c121dcc5a94ea585921cea65dcea519762d3c5bb8eab8aa62cc265dce9719762cbc5998ab313e2299c5328a25159a0d8c3318e8b038a310c17b89b1135e2c3c64188d518463b1c18987c50f822cac1e883cf086a10cc30186f10c3e2e5c3578bba997728cc74b82f71d5632ec7688b4313e628a45348ab514d62cfc0e28c4306c6198c7458b11136226bc7638c8311aa308c59d861f06263b9e3e287c10de21abc35883d11dcb10d42198bbc9da30bdc2958899135e3b445bc8e8b15893b46768855315813b8e3c08aba9da30bdc295892d13a61f142108899135e3a2c58e8ecf95063acc68b8eb999862dc2745c3631d1532ee7558e971976154c5bc4cbb8c063ae45298ac1157a3b1c74d8ab11d16108465d89ae9d73310c75c855316393ae630185531d672a0c7638b6a9d570bdc74b8b5114de2adc59a8b4d188614ac1b18b131d16))) (q (q (ReplayFast.packedGroup 6 0x3e4e1e68f4982fa11da761ca570022004c4c34ea39f6a2b42309cc0d0c263a8c56290091d0635847e789c69d832aa42aa8fa69d47184c6068f931fba184c606834906c63a8c7f9900b1e913a8e7ee836306923fcc7ee83490c260bdc6068ec11d4616246b089c70eee3f0c295877311362bb43008aea9d833f741a4836306c230343098fed086610d417b8b3f1d2627fc5208a8115e635844e389c11266243c61187c10f062cbc295889b0ae615d427d84ab020a2e5c4378ec1107e2454761854c9fbb184c6068ff51f272adc55a900b08622ab47ee8f93156d3fd630982f7181a0f4c8098b351fea314c4698c2f11d6308c4e683ad0f8a15946b0501b8f8a40663ba8e96a02f26c44d788ed18460eb42b287c4a027184c606901320163f8480a8b3f2016405c4e08c2319221dd45915017a0163d6280acc010aa6197479b8b22a02710c48098c53185e27346b085891d45404e17b83d3201b40342c49011911e3582807caeb0f022d4a806cb3f08622b9c2a987831645402e2c4859b1ac221443e2400f89b224840238a05001d401e2188ea28c27184c562900720130d241b18af70eee2de20a5c14b011a0422803c613181a40165628ffb16f20f4c6b888d9179e1dcc5ae8d4116cd400e30086570c413fee1e98f5a8c2715846068613156e3fec800834906c63fce7f98ae8a00329b44fa82f707a6223c6094fff862a3ff646b88ee98270bdc1e98d610f4a13ac6098f531e9e23bc09583ac9ff710c45748ff506c63fca7fac43115d23ad47f9c77716993d3e2ca884912953ad61e988dd1689184e17b8c0d07a6184c7fa8fe51e9e1f144ea89d311ae23b41d683ab01f209147fc8ac11fe62a341a58eb49fe71dcc3bb8775014216042c1895b1fe60c627fccf931d313fde009895a9e9f16745598f9d1e9d3e3e17b89b1135e23544768c231b520eac3e1827d1f1d3fd617b83d31fca0d241b183611fda1f144ea89d311ae23b41d683ab048a03e417b83d31faa1ddc3b98775152202842c085830632269c7f9c50b037217447f8c1b700e2082a7f7c01313413fb62ce8fc31f293fae4478f5985ee0f4c7f38c118f0e0bdc2ce8c111a323fb47ac4d1981ce3c3c68c89ea9eb316841e987a5182635842c88fe305ee3d6442480030042286444483350212238447683ac982316746088feb1fdb1dd45324feb8b3a3f8c7ac8fe98f0628927f1c2f707a63f8a7f2c2f707a6223c17b83d31fca3f9e5fc87c49fcb175c6b04fe3911e38927acc59f0b420f4c6b087a50b22304c5dd8867172e26247f18f590f853f8e17b83d30de60a9c37483ab0d8a23bc46b8a1a98270bdc6094fe187a63f7e4d888d51ae1184e2188613155a3f6c7eec77715813f6e2188aad1f27154c7cd46138862303430983451f263dd43bb87970ee61dd45768ae51fb616744e08c230cea1f043708af09fb719442ce843114b227ac219843505ee0f4c6b08e250b223f6c3e089d511ae34bc18c81c104262eec31f84b1172d3f6e370867515e13f665c987a49f273034309836305ee0f4c7c98fd7938e235c7eacb59038a0c627e9c6eb16c53e4e2188af31f262a0452089ff086610d417b83d31ac238943d2859116b207143618bbb172e221c4ea88d706313f460e083188c2710c410e8f23043a184c7e7c3d305ee3d4a76fc4311dbd184e47789c713aa314c6b088d911a6175c45a8431193610c47ba86130f813c8e3bb8a589dbf16747e146138ac2184c42686298eee3b7a309c433086a21945cb88891ac216441e987a51c4a10cc21a82f7177621840e082730d8609e41d881090126002400588990c2618a4319821e98a70f4c6b84c098f0229d210ec3d305ee0874447cf53138d222e3c08a34843b0bdc1e9888b1ea60872445c3d315022374538421d843a10c406f85591e4628da10ec21d111a222c2a989fe911b154c520488b93aa16746b0859107a61e947128433086210d42a98af316b21b0c5dd8b97110f213475e421d87a6087459788dd164d08762188c09043a21763c18a18843b27544778d610b220f4c3d28e25086610d42b082f71116175c3e08861043a0ec41398bbb10ce2e5c45f89890dce094436281ad18a6286a10ec7c1084210cc218843505ee0f4c6b888d911a622d444c8fcf03821b0c13c8887021200240058fd1109a2234447885d115a07cc10e4fd180c621bc446885b0c660872443c8871112216c4548865109a08740d481f29f9f2eec4338849114e231c5cb898911122134373810905ae1b1400481c50c2a07cc10f488b93aa23bc6b0859107a61e947128433086a0bdc2eb87c110c2222c1d8827310ce212445f82511f9b00240068534911710cc218843501260424443888910b622a444588651092003442681c11e2a09e40f988d9116a087600c821c9f970d247564c139e2a09cc60988d28d131a241284fc98eea28927cecf9d1d313f1e2188eb49f8b1ddc5484fc38eee1dd45724c0d981a295c6358adc9f6f3edc5654fc18dc23bda7dfc60315ad3ef656c86e115a93eee36686cf1f732b5c36e8ad89f6f0d3c7644fb58b3a1dd45664fb38efe2b527d8c6070c0a20fa606cc0d169e29bc6354faf8dd62d227d6cb4b0dba2d2277dc6e103ce3bec3e14ec1886a3b027abcc911ead3eae2188f0c9f5322c410f4fa78eea2cca7d2cb2108362bda7d1c77715ed) (ReplayFast.packedGroup 6 0x18a437085e30e753f461e987a50d7e38942198431086a0f4c17b83150632006c10b8f9d04363e0439d4f9d81023a227cac2f7062a3e3e1a48f729efb397c3e088291efa3e0637086289efb397c7b9c77715e13a2e10e8e8b1ee63a2c309821d1586207c558842118861f127b4c3470629310e6218f549ecf07746f04f579cbe1f0478ccaf50dc23da2786c34906693b5e1a48f7a896b129c25a4e8b843a3a2c76b8b410b363c1276bc21d0c26207c40d8ed713aa276c46b88531e1a3c642108ef3878e3bca78cc81f1622166c78bc77715c63bfc7704f0d85ee2c6c1e3835b06293b5e10e8ed70842406a76bc613043a207c1cf8b110b363e0275ac4210f893a2e10e82f71d6a3a2c7ab89d511c61ddc57a83490666079c76b4e8b9d6a087417b8613103e206c78687c313aa275c77a88d711c6267458d8e8b0eee2b8c1a48333062e0c5410883c519da1cda786c613043a207c17b839f0db23c343bb8f1713aa3bd446b8a63152a2b8c1a480ab062a3df46884f178f8a165c2be858120b202ac0508b7d023e012c039806b1e2e137a786c613043a206c40f8f0d16361b847704f0d9dea414c3e280f9199d0f3e17b83ce9d6b184c10e84311d6a3c3277ec3c506293ad640f8f789d17198458a4c0d8a12137a443d0510af908767458c0d158208741e989d511ae0bdc7ea421d9d162b0460683d305ee08747eb8d60843b3a2c5608c0d043a0d245a68f950f8a2bcc1e982f70b22164c7eb8b59150229044ff87a50d862eec4439024843b2d3456083d305ee087474990109d1730347458ab706c63ad2745ce8b06c63fe2745cc0d07a63a2c4ea89d311ae31bc6238c0318021e9430d8ab9181a3a2c4e98c471ac216244ea8c6f043a4052745cc0d1d1628444f38a511fb632443e187c518ce2acc2d08f191802175c3c1877f1ac22ab455d89c70c5a3bf278ccfe307a626c46238d610f4a16447c74e8b981a3a2c2cd821d1fc2405210ec21d1fc93a2e1e982f70f8a08748064c0d9d1627546378c0d156e2d341b1878d0cc62d12606c2f7073e30348278e8b13aa31bc7b38e8b13aa30342cd859711ae0bdc1cf8f191f3a411c55a43cf879e3f42834c8b904a1415e49690498c022d62822c58b209140fe5b5860316b1403e2108e4b878e392a7b3cf6715853c6674589d518de276c42988d70c260d8c3c685530cba199480787830efe2bb45b0843110463c6458b500f8cca0d8c82b903f1e430f1c7904c0d9d1627546378c0d15862ddc7b3c3631ecd303674589d511ae0bdc3098c0d158241145798349201d41163098e8b181a2b0477a8b1d10462dc44ea8d9f0f022d8c32d903b982e2d62807cd9316b13bd61ad8f54984b10c45e64c0d981a154c55987831d3230947aa8ab110461dfc5c04c0d93aa31bc2ac82f706c63d547a9878d078a198c33287b5181a02ac6ac8c8116ad3a2e309900f169e2adc5a68363207641a455b8b4f0ac23a2c29b90449d172d3c55b856106c63bd474550699d2e1e0c57484310efe412c5a3503ba076184a824c0ff0ae9409e2ba84e30af1403e309839f20921f143e08421201e2ddc8138e7aa05712d42a6500fa092397c8078af50f063aaa807d0490f821f142108e5f0c26403c8158aaca0a305942c1500fa092403c82850678f062962807c3630cca1e344d888d50f821b8472f82f7062e071480750518c264124828506582fe418e4328894a0c3296482fc78320a941763c18aeca0b7132c34e5059826e02640585057961e208c59650558aa62992828c7c50aa640fa824c2f7073e4124827cac116ee413c828505385ee0f1c72583ad11da2422828c59b167e167459785971f2a0d2482388d3175e0ccc3bf81e716c5413e2188f94a09316748248ac316620d8c3c1877f15ea2d94826c431209719740f3878d17623a52824c59d0b36165c17b8613073e411455a8f9d1566411c3c1877f11a630bc5568abb175e26ec2188b9f066618b43c650458b2e0d8c77a878d0cba199481f90451e6e3a5a822c2f7073e411c2c088d301f204dc5d788eb075a2df41e2804b0f6a3204822503f884240fa77ac59705ee0e7c4d889af11aa2ebc8238e970f061dfc5738ef51671411e2c0857d026e026408f831500e601941e284df174e1ed281fc431207e208c58787831ce1411681f8b2d1d2a1dfc0f38b60a0872b8c820c783161d40fe578903d8f062cb281dce5f0f8a1f042108b1310462d2c3708ae90f022d1a81cc781155940de2758bbaa06b2e5c819c8bb04a140c63c18a64a05f09441d9502d85ee0f4418a502b9562208c55f8ee38dc23b8a814c9b712e618fa813cb1d10462dc475ec6e11d79408e1d88ea3848a1a7a606caa7152a208c55146138c262b7c5558c0d1d4627544e988e3204509ce1ea87a504e60eaa752c6e91d49409621a8433172d408e3bb8775158e2b343b982fd08622b540f3833b0a7a24b43008ad29d47184c56f8ea31819408636189d09ddf0bf47774fa788423e4a751c777158e3a8c72f4c0d8c26303456f8fa71fbb27546378fdca03f15645474fdd95b62aac7ee901d98023fb67f68e989f4f184c6068fa715bd404e1d583af060a0422804c65d1f653fd674a81e71f653e9e56d8ad11f4e397c7f9cac71fdb1e0c5194fdd8cc62b4a7d3caab0b3a2b343c18ac71d320bf4218877f15aa19740f38bb31801)) (q (ReplayFast.packedGroup 6 0x3acc5ac8e5520a3180c827c6a90c393af62188ebd15e5410e1b09033944626bc6118d17203a3e267c488dca03b2d545398ec6a0372dc45b9836320361f144ea8c6f0f1a198c5ab501b94fe10642188af120362a8c0c9837b185a126a80dc557165a10c47be501994fe330280ac78315c53ed621090091e021f121e4c1cd07923ed44188ff5201a40448028b7d985e23544dd890916f940461b1835b163940167fa900d200a405437090111376214c8049006a02b1f0c4ea89db18de214c5beca2316f940162d1859705ee0e7c8239004a023288c58e8a1316b140362108e71163a0d8c33290410f1a26c446a84210b2e0bdc1cf85a3208e2c42621c90b1212241c46b88ed18463c546d483ad18860eaa804c3c71e35401e58b877f161d40165888a13166d40063c68fff93623fee46a83149feb2dc41b18b1b078e3fce46e8b569fbb1dfc5964a0f90a6283a7dac82516ee184c78e89b09e43155c7b24f1d91aa0d8c17b8f199b262d6a1e4c3c90f8a27544ed88d718de214c309882516fa0d8c3c683630cca283a5becb1d078e3c72507cb711e422c6a1e4c421079227546378613104a2c7474d8a231635184e5bb8b7306c6288a1e4c42105ee0f2458e8e9b163619943c689b111aa364c58a43c98f8210c44128f1916e507363098a0f15be2b441e48b7d039a3ed44148acb08422b4455587c510522b2c4e98c4718aa16441e687a51dba276c42989d51a5e367c2108a5513d22b4c3618bbb1fba1dcc56a86570c02400c31d8211042611d27eec42114aa28543b98ad50dea1bdc8018b9702ea11dc10b8478839b2df45078adf15a23ed40e64fc19a7e3b7442f85910d7a1e8a76ec59307ae1e9a0e6c3c9141e2b645be8adf039a2aaa69fc3d504431afc3d241cd94aa28544f48edd0f8a27544eb8d9f1166238c697899d1f823fec7f28777158e0bf43b98ad51e16079c69f863f0c763a5419d84a706aa1dd456680c3018212c4423883f114621645cb81cd00320b241104fb78efe2b3269fcde10d6e34fc5fe4b7d8792283c56f8ad116fa3f742ce8fb715993fb615082ab04493ede56d8aab1fda3edc4d78baf0f062b1c74c8ff49fdb40245554fdd96fa3f743e24fb7a03a2b6a77bc7811d313a261ea87a496fb10c47f943c9941e2b7c568861315ba2df440f881b15b23ed41e44d799af21f0a1e4caab15962b447db84210f8a276c4298aab05a211ec0ba847507920f2c7f589d7133a27544598a55142a27a47f68ffb0e76146c7448bbb10b2006411281e51ded3fee32d8ef69fdb295450a89e915561ba43738b971f3a2b4c5dd86610d721cf27f5c36702fa11ea5beca0f16fa2b727ddc1e71d293c2e30681e10c752df65078adb15562b4c3318b7d1fda1e325beca0f0c262b6c5558ad30cc62df44118ad915a22b7c4d78c231e161674566877f0f062b5465d8ac69eb73d6c5dd4f0b95be397c3e08ac70dc23c2a7adc1c30c492df65078adf15a22aac1cf8acb1d3610846c6878d0b2e166c2ce89af159e2b3461185810efe1f0c56a86d916fa1bac82c80a11f762b5c73389869e9315645684dcd88423d22507c21d158a283c6e68b79200a0d247d14d499a9217aa6e6c3631ff5283e10e861316f63734562881f1642206c5ba82d1078e2d7450988d51212283c7d14dcd843a2b145bc836316f6184c6e6882316420f1c7ad4dcd843a2de46e68b749fcf18045b34fd583720c5a7b8c29f04493ab646a8d929b9b087456283630cca1e344d888d505ee364c5ae43cf8ab22d4210ec613043a0f3c55b8dcd169e3ab44148f7116253f1e83181809ee30d6c2108f7106b610841e98ef585ee3f9a756c3cf0c2608746e68b4f156e2d2c7568fcb1dea3dc6800856120313d6617b85651ffe0eb277ac3d30f8a274c62387a50d6e2d12756c21d079e10c47564e8b8d7a1cd26e6cab714da28b417b839f103e206c5898b4b08420f1c1ad8dcd1216242448388d711da308c78a8da9075a0eac3e28c4398ce1f0c0dd814f054e30465cb86dd20650f3e1e78e8b043a184c6088ef5157e3d644148c4315613bd68058ef51eb332447b84ef593ce29441e982f713aa274c46b8c4711da358471287a5075a0eac13985910d561adc431884910ce228444488bf1dea04240048f0d83960c6277ac05d04a23b7e0cf8318982308741e78fc693bf1dfc51243cf9d160f4c10e82f7079e277c2cd859d1ef23fac1ad83492085277e7bc900b0f8a274c77a8c471dae3d621e7c21d1d16184c4ef859b10520f4c17b8edf1e1a0f3c1a48c10879f16742cf85a10b360f4c17b8fd11faa401c6b089c71382235c4758c23075a0eac3e186e90dba018c43288bf11120f3c084804104a206ec18c43cf80120f3c12850079fae0f4c17b85d91f021f0c4ea89d711ae267418a8319042e1cea7f2c2cd0d7e1cda7edc01b06313f5e32d86289fab3fa450c4fd1a06229627bec78315e130464478c109e1b16747c149df9d160f4c10e82f7073e3df47e88fd513aa274c4718c4711da358471289df0b22162435f89f314d2217c4418fd7075a052c3bb8f0d15cd3f5e2c490069fab3f443e086e11cbe18a410e4fd18c2608747458f7d10522cf48058f9588623dca7bec21d0c2620a474583d31efa27544e989d711ae311c4ce87a51f2a1adc51883d31ac2158417b8fd11eb20d2418c821b042e) (ReplayFast.packedGroup 6 0x31bc5c68ab8894f0f4c3d282178d6e2ae20ddc1af039a129c10b8c111b7606ea2afcc87138106ee0dd8349193634642af86289a333dd42ea8c1313a63e043e14c1387a60bdc62388ed1ac21e9469f906d075a1af40958f4e8377346460981ba9a331e1c17b8d19064a326a609c55f0ee629d22afc65b0dc239047fa41bb87a60bdc2ea8c130abe271c4e088d711c623ac6118c031e2a0eac1d68f890f8606ec0a786dd04a222fc0318021066a3dd2609c5a718ce21446094dbb842e36ec21883611f8a165c7bc882b1e0936ee10b8c1107a60bdc44784311e463dd464d87bf08660f4c17b85d51ac21e9469f86bd0d5636ec816812b11b2234c4b988eb07623b9c2d59025117609440d681a51132151432086289dcf10c47e14dbb9e9e169c7724c11842e3e547c783d305ee17544478a7d13fa157e1e98d611eb2304a10bc3d305ee304410b87c513aa274c46b8c4711da3f6c6b087a51a7e0eb435e8fcf06923dd40958dbb10be34bc17b85d50c523d3c32d86e11e16157a6ddc05100a601547918eff0ee63d3210bcc11042e270461187c10dc210c43144217886610c41e982f71ac21e9469f86bd0d563dd464d8f23042e163c811886710be1b9c45f87c11fae18a44ea89d31a5e23b478582510762157e0828569107a086e305889a842f10c41e987a50d561af469f8d610abe10cc21a8f2319363dd417b85d51e9e04ac7eb86290dc21f044ea89d311ae34bc47683191e160ec481a82170426086c37387c113aa275c697899d0e7613c431f86288abf10c41e982f71e46223c1e987a50d561af46b08d3f0862326c7ba82f70abe3b943738bf90f81157e2198431086a0bdc816812b11b2234c45a88eb18460ec43e086e10dce1cbc3948dbb04a222fc45e855f00c536ee0dd8c43834a087a608c3d305ee175451e89fd14fa3e543e289d513a6311c4768d610f4a09cc1d583ad1f1e04ac27588671312218c46b82f71436300c36281bb0d0a3b9c7a744a7835e07342538c431e2636ec608834915e63e2c6218f130b2e0f4c17b8b3f1f2e27044758f879f0e0eb2608cdbb18863c4c5408a4113fe0f4c17b90530b4e16a483689c71382235c4758c2318063c541d58f890f8606ec608506d8b52169c1e982f71ac234fc2b2858d0b1e0eb45dd88f1172e276c7c4505387a60bdc4478c431e262a044ff85d5182536ee6dd8c431e260d845528f97139226742108b1d03261efc2cb85f70a2e2d6472a8fe18d6e1cd27cbc3d320a536ee6218f13073e36ea7c5c5a31f153c4e1b18fe114453bee46a8c52894f06bc62184a71df61f144ea8c6f1e260d8c1a48f969e270e7c5118dba9df710c477d83631f2d157e454801f1e25129e0e681af18860f4c17b85d51df60d8c1b0834913fe2904540855f0f8a27544e98c4711da35843d28d3f07560eb435e812b1776217c43d8f4f126614ac0818105113603140d6854d094e20f22afcefb06c60d845408a4107a617542af89d3188e414e3d290338d6e2d622afc433086a1f04373886f127a157a811c58d0b1e3b9280ec1c516b13bee77d8c529fe7270448785729f6b23c44e64efb87a60bdc4698c2f11d6308c4e689bb0f8a1f0468b8d610f4a34fc51186d90dce2dac35386bd13fe29045408ee50256408a621cb7106c60f4c7f941af839a06bc6218efb15853c160c985f89deb108477a4efb903a294c6354c43835e0bdc0e68f051df63ed45228a8516e62c7c21083c706b6310a7dac81d0b2e0e7c2fc87af0f6604f47aac29508193bee43a8b730eee1dcc57a8b6508620d2477d4f178cc235d243ac82b1e2d16be43a85ae9e2f101c6604f05835e3c147aa8f1706b63ed27aacb1b08420f1c1ad87c513aa276c46b88e310a636a423a82111d2a3dca782c1af039a3d5480e8f049aeb07146ba501d90561dcc2038777203a07143308ec7203236d44ea8d9f0c3e1aa45af8eff15dd40765a98eff15d540663e08d170dc22d7a7aacb73105640620d7c1af14a228445608abf203a2ac474d84211eaa1f147c487c318ce1b7455c83c705ee2e344d888d511da334c1d583ad037e071c0a790349dc73b8c3e0501d835e2b0c0e6882514a63304561500999c6329468b4c439886402280dcbcf112d403600f8023146240160e282229feb020403f873a9f1310cc78ec6e90f852df67cc8a6b838a29c2507c19306f6126a309c13b0bfd101e04280890bfd0f260c98d2c835f0f240d79011080e2dcc58f8613084231b48044407a022101c7fa9005201a2df2203d011080e2dc47da8b1c880f40442038fb51f122c52203d011163610846c687c513aa276c46b8a0e835f0f240e684070b2e406c0d78b7716b2395475990530bea1b743548c830a2e266439a41af86c6288c4d88f1d20660d8c51189b7136219947c482f711aa3c3c2cb839f146229c4593877f14d640745a985a70b5206ba819c5970b4640ca831c86b208f215c00c503386c6288c4d888d505ee0e7c535d04714d6330280dd01916e53d5e1138223053a0b5a75ec6091259101e1e481cd2036101c30989af18463d5a203c1cd073e3af48198aa50326418c203506b8a4217f273dc5b10bf1101e54187c50f82345c73d84190db22dac1bd849b093e101c5e282af148d410e0188047125140ce1b190329d7b410c75e90630f893af68218ebd0f82418e4ea8d9f20a7)))) (q (q (q (ReplayFast.packedGroup 6 0x235c471885306260ccc10890e387ba1f9c23a4cd7868e106c66b50e18dba1f0a86fc7c518ce16ba86ec7a7078a433286dc82921b319d43cb50d7911e1e9286ac6f110d5434e21c833502a61f12868c6c11eb908861f18220a19f10e405b8334a19b166c3e28575083203e41de50cb8ab22582864c4850bf1431e42488f707cd43162e5857ca187046c2c04d758cc235d2860c7f50f1a42fe44c89ae98af079c1ab8c57144542f61f983baa1770fb41dd50b98db6182461d50b7856a0bba85ac4351c3542ce37385ab0f9142c623d812d08e942be1658e1f0e6d42b60fe90ab85be0b0a854c8250f65429e0fd84470685429634c83bea14710dc70f87c2a143098c34f509f884e0cca84ec52b0ae5426e0c9849ea133198c0e28d0f9a1e1e3284bc165077d425644e81c8a11f1814303883ca11b1adc00b508b913227027a8c50b0b05366e0af81989adf071c6b7488183ce182c19b80c11085215e02686d4826712bc2588b9881d31024205804e805f00bc3c88f5080670fec1fe804e805f2d745bd877715ee0bd43b9877516661e4c3c88345151229248458391072a2c8455483dd017604cc0e3831511a62ebc4408b7501d200cc017885720de13b42aa84bd16a2236e29384c880670d143bb87730eea2ccc845820f006603a2440c6b71b3503a63bb8af7068a1dcc3ba8b3321160e445908395155202ec17a83dd062a234c5d78335084a3adc46d88810f261e445448a4914064234074816f02fa2d4484a86a70d6e1b048478b74a12b1e446cd8dbb16e9424e5a1852b1135424649688e082672ccc05d8b7b16420f741078b670c020bd41a28a891492280c18988d911a6236c46a88d7179e2ebc44089090c463adc19a86a70d6e1b0c3608419083610945ba8b0d026600cc846908f97762e5c276834501d205f45a885270ece12f411b84c8a11b05dc074413387ba0c2442c885b17762324092817705aa421423e80f90f3604ca845cb670c022bdc17a8a8914922b140f381c50cae400c4b1896b17fe2ebc45b8ce90c760cdc11184b11c3e030c05d9062a11302ec554508785120f02842c3bd07860a1c20b5083877a0a1c1e14d9b8eee2bdc17a877316ce194c3008345151229246cd8901158a0e4459083dd0c3a25ac840cc2f0629240617a86530c0232dc4df81e712c60f745ff8baf0c760cdc19981511201366e3b98b670eee2bdc6cd8adf070e0e2c5908ac50ffa41fe1e68a089b371ddc57b82fd0ee62d9c3ba8b33068a0f4c4df8ac507220e545908aa9083626f405d8d9aa0fb1cd460d878ca0f705642fb507985460694127507787ba0d6c0e29052a0eb109c17a8d9b17cd41b633086b705a2274c4eb8c47133a41b439e50738cc2180c36e861d20e3377c80dcc83133135d6301901b1ae93d6e0188f5b124941be19a8eb7084a21aa836c7fd0d6e1e941ef83e1079a1e8c82184e700be13bc27884f509e63d3c42f8ddf0a56220c4cd8999126624ac2bc8107011a1532821c7a50f460f841ef84e72085414e6cf88d72077187c81ac76b06253f6e0af81949faf11541dd4fcfa03618727e2ca6f002600444d14fc38c0e0be444d4fab87c61b0c3d24f8f8c0e0be44964f418d6e194c3708db10ca6180435b8f411f02266a7acc0251eb13d063f186e11f1e1f0427e80250f863d040aa86530c021adc7fa873510d6248c30e8bcf13921e8c7cac4e70bb200c27c7c6530c021adc7c5c9d51f03367c30e4f798eea2a027accbbb1e253d0637086530fc61adc154829f1bc225b439b4f1582c2035a789c4fd1e1b05545cb4eb7866a0aa419b4d6185f60c525dcc6091771314e331878c9827004c0144a0f835a07341cf8c130f32283c207882d07a6314c75b8d6098a70e7c6098799141e314c2074eff8b4e21326b0caa5153a23761b188dc941f304c1e98421141e404458e88dd1629283e0d681cd105a304c1e98421086210646298d611dfe23745074c53839a06b4609852706c220b41e985f50b2e314c46c88d3185e2f3c61189cd13761f043d286d90d4e1d74328866b180240ec5b14c5386c2314a507caf3141e2a9277fc34506c6126c0c98aa4988314946204c13835a07346098fab1ef2209c2038cc29def169c3e04ee78b462c9a771c89911a60c5a75bc1931b77149c2ff4d61962a2bac5078a9c982710840d68c1315062ddc6618b1c985707146154d1980f22a146618a60982706b40e68c1306c6237421081ad039a34641b188dd16b5346641084071e81321e174876298270f141b18c870f1a198c6094c87936223541e2836305ee0c5c0e28c13835e2d6a10bc5b108bd06be41087b2835b07340d781bb157e085c0d644a798220eaa0d6ca1113ce29442ea84a7158206b460989d30f861b8475b4c11833e09bc12841ad93ce29441e982f7035a1f12253ca1113ce29441e982f70baa30443e28f890f86319c60986e113622aec25389c71382235c47583ab075a053c43788a11dee2e34189819f04de072a608c3d305ee06b64ea89d311ae311c4768d610f4a34fc1d583ad0d7a1adc09588671e9e228c2b4889b035a3c3210bc431155a1ddc5608c870f7e165c2108ab1157e0f4c6088365151a064c55f85f70a2e085c3d289c9133a1cd464dc65f1571085e10b8abe8347068c0e54c8788622ab464389c118463b8c55f4c87894e2afa608c4a7138e) (ReplayFast.packedGroup 6 0xbd48a681dd1faa08f22f0c7750ee6369a2a7ca5b084e101c53787f30112020c2a785e115061dd43b98a6714ee16743e489d51a5e26b42568d8a8bc31c9c213840714de1fcc23387b90f0e0d4c5c6865f106e26bc4dd8c2310a62fbc3e48a870f5e1ecc35383c520fa178423b454f880e29bc3708a770ee61dfc6b28a82880f335454384070a9e2a0c4088827151629fc5398f4119c9153e04280890bee101c041806500d2357c5458cbf0ba629cc2a78d271aaa298c52d9197079229dc5278ccb1999153e04280890bee357c0348065151632fc2e9854f080e34ec53f80891abe01a45458cbf14e633545438083099213743288d5d0e9e1d1c60089b1190618743568d289a77021404485f71abe01a40328a8b197e174c5398cd5150e3d0469d4d5f880e20645318d5f102a29fc04280890bee16d43e991c519aa01a426e8a73144e454c53d51d1825e11da8cec3152339473e1ee91cd85ea0c528e5c58f0b1a2eea8e4c2670e461a7a8e3c35306711afe35f82cf0e6d47163ef8406a3871ba421b8beea3831bdc5f751bf879a1e92710c4f30a021cd266ac089010a101c3ef881d104220345418e2119a946f636e8d76a37706e45fe51b9884e2f328dbc4cb0af933565458cd514e532fe04480850bee16c465f8a6699ab29fc4128a630cbe32fc5338d271ba226bc6118cb519a946d613c8474a36720343d951b18d5236c28d7c17108ed46b6356861ea357249428f51a98d6e259a8d3d10b08ed468e08e8582a3230d244df4d8385ee0d844df4d59925a23845e64d218a563abc8894cbf8a6e022404291911a4229dc2ab8553149e29bc2038a73197e17dc328865f0f16356453f8a5322ba20845318a871b06468c8d380971cad469e0438083234b07fc1bf8240a3470214041806700ca01a407b838906fe3b0c52d82f523430f7486b519f886e1ba43e44307908a0c1a8cdc0f7012e03726b1c1c51b0934862a98a6f14e634842034cbf8f7214dc0348065010a02242fb85d30ac2165c8c88cbf135e308c4d88c471906155c5278d63233646760568a56a337298c4d888d51906021c041835f014225146c281b9038a294c339919983f208f26c2c6210ed60c5a6b1c557149e1754043808500f2019c03289e300d2358c412882d1d862a1c53f86b71f561f143d287a308320f141f284971e9e0e3c8688a52997f14dc04380850106019c03280690f1a0d142ab8a4f01ee02b40508ec301ba0d7c1b18a6314a619cc65f4d219b0a46443c386551a42358c52b513b897a1322690c9af184626dc4b989b11906465c53186010a6e022404280831a422a1c41085f714fe165c37089ad0f9212b421384c90c4206fc89d4d21861226bc61189b1188e298c3dc8089010a0194025804900d21e641ee8be719d6105c3538a7b0bee165c2e987c10f8a1b64690857b0d39465e412882d150e3d0453f513b935e308c4db89730c4e281c044808500f220842fb8a7f0cfa165c3708de1135a083c3e4913b096210a48cac063232722ac0f74d85a3221954033806500d21e342a98a6f080e361453f8f410aae2a1c527882514c602b41af8ec2a3231f7c3f5840714dd463e1e68ae0a31b0bac3af518b87f20eea8c4c6a90d15461e3f487c0a30b2b845868d9d1609460e13286a297872f0c1915181864645fe1fa83f7009d45f6425899497831a541498bc11bc52efe1318bbea2f7098c1dd82c10d3d45e61e0857b0d4545de14f8f1ca2eb1e8c3d386bd07ae217a8b9c38b071a00da8b8c7fd1bcd3ae62988eb8a2df15e42b9814d02563a728b6c7b30f5e0ff4640440b974e102c3d9516b9b3e235c81a8620a2d3149c2fa516794b6004c00889a6a2cb0bac3b34f8d9f1a175c3d34f8d939a214c7c651638f86319c0a482a1172d45868af8b1f0fda2dea8afc7e10ff22c828aec527105a17fa8adc01b0c4945664f28a4d10cd455e023898b0d89455630c9034a2a72e345ef8ce2a2a3029c05781209ea33d442c0514f949e004c0088960a29b0bd41a38332a2971b6c56b4fbb96523eec57d5149878a11f2480c3491201451e2d187c0a28b1adc5fe4e278aa21e125dbcc63101e267c40f89a1228a100c3da8e27176e25728a2c82318c544fe09d849c97bb0d3417a8bdd0f193c362798f0c976f005c4c886a70c06197c368913f176e37448a1c9b12283320c30e4bb793221b743f487c3083200ac01483450686269c2188427129e26a41f98bb6a27f197c7c54e27928a02bc5d34bb780da389c5db87c2a27b1e044d3513b8b5a10ac3e45139901a1eba89bc1e51f2218ea89ac8251d8d44ce17a877d134d44c60df82f9062d44be38a90a0a25b168c68b512b8e8617ea1ecc3d9038e0c6a894c103083e055a893c3c705ee26fa892c3e10b1e1e9a891c5a90f8944861f2831aa23f16ac426511d9e82005a88dc6eb0f8544661628760a22f14943ae511588562ef2889c5a30f8944462be85130d3905260a381490f89443e23a910d8f4a442e6238908a2130dec0c98496a20f05546425105831617da881c6db0e6d440645381eea1fb0aa487e50ff834e067418950fd853a11d287dc8a9119143e60ee8338a1ef02ec19c50f587b20c4c879c27508e943c62a989a0a1df098c1e150ed9142072a875c4fd0c7143a645481f0a1cf0b042314bc984c62f22872c3dd084e0bd41a389d513b6)) (q (ReplayFast.packedGroup 6 0x2f040365145a37e449e4288eb4a173308c48787c50f8215cc15684fb1989429e02487e70fc62b2c56c867521b637ac1c9839105c600dc7488ec2a1332b2417e8ac6a0eb422c3d15073960e2c045578b0314ba2b8450e8900a0db2c040e28aae973b2e745565065960e1adc580503b8136047a6c8c35108363642609c0490022304a807c601201d36863008da0a0432b648a58ad4a01f18e432b8653157d402e2818528a0130124009801113493f5601a82429f8300d41204fa7857e344e0248d1292031adc4804a0f8612283a7c9c65b217106ee10781ba9df31aa477c41ad8f7206b27b1c7e520150876184821c9eb70d448dc4e658cfe399266fc7ef19bd3d3632991449adf1ac46b7471d809204dc027471b8e3601d438e4f2f81023d6a78ac7fd20d9283e1078a0e9e271fec7e041bb8f7206ea786c6b722e1315e32e8c56826700940994ef98fe241ca0d6c309035908763dc821c9d4f008c7974e41868e41d2719c363213137363f98dcc9b4f1ffc7d34d918ffe3e4a6c5c07d20c935a64fc8f4c9acf1fa480446bf8ffa1afa6b2c6032311357e1ad91269abb1fcc80749d18cae27426adc4a31d4d340e3048d029aaf195c8104d5381023c326a2c0251e2534ee3f38d7c9a730de4853402f8ee200ba695c09b1e29349e02480130022257a691c049002600444d44c8b8092322a689c0131ec5342617e833694e710c474a4049809229ca683c3dd19fb0d1c6a24cfb884e079c8a64cdf8b3a345a66ac015016133462cf86e7230d33365dd8f0c997f1f943d146318c6226d2658c3d321ad31d620c8c749517167c4264a8787a61e92541c427229929fe13d8277043d101e4148ef0809301245458771080d29de1a481c51eba075e6148da8836706cc0eb4a6f84ca1a7a533c3dd20ee298e4e387a494b72f3c529c9b70f19101e2038a82949f106c67e49719906235481d440780922a2c2038d66810f1dc451b408588ee11f414f82d48107203c631406985ea0cda033c607033a187a032d17d0df9012653b8a83080e29bc0248d6880971bdc5f782a9140d012602589af175e26c446a806900ce019453f8ec314ee2a0c0248a63080e29bc04280830aa6299c6968d2b14b60bd4043838f1b26294a043c087010a020c07b80b3233a355c19a404b80d2019c0328a7f1d8629dc541840714de1fac2ac8a4f00961e342a98d2b14cd012e53f8a7715060124531804b0ca2198c529838f12e2342253fca771506101c53785591aa529ee17a8e3294ef012453187b9080e29bc3b98a7714f629fc6588f410dc22a1c40f8cfb0eee296c3ba8a77080e29bc5338d910b3a34e469887c894f71dd46d34a5f9aa21f0a52bc27904fe11f24f1c27705a925c669d81d88093101c53789e31506154c4b88048940f180431d49e38eee01224b8c78314cd19a6356860319d6187c1e281b90645153e2c48da481130da46294049880e29bc3f98a5b0a9e294c1a7804900f229dc3b98a8318a626bc61180888bc31aec42f4079884e180432b81e71b9e18ea024c07914b6153c529834f080e29bc3f9804913aa31bc6298a830cd2178453b46698dc229fc40d8d128bc3101c53787f314b6153c529834f009227546378c530ee62a0a024c04914ee022452d45db8d921ed2044c40714de32e466f404980ca019c034840714de296c672894900f21b642a78a53069e109c3dc846708c61fcc37086eb03ce29fc53d8d130d92206c34f8a83199a01244d78baf229a3a546918a5680f3296c2a78a53084e101c53787f308ce1ee40448087150e01e42f086b70d5a29fc2ed8a7a8bc301e4543854f14a6296c21380670f7201942338463080e29bc3f985e114f6180c2f48a7f0cd21f0c4e98c4710da1e9434683c5079a091466846698f72101c04480870db21bac3b0876314ee19a441945e98dba25c22f0c06500ce01a42038a6f14b62a1c6aa894900f2153c529834f084e1fcc2f08a7f0cc225c436c869f0092349c16887f313a6275c4ed8c47133a214c3d18b950bd211ea4b8ce411bbd17862038a6f14b6153c5298079084e1fcc23387b90112021c2edc9710ec21d8c3c7883280f32a1c52d854f14a60d3c213840714de1fcc50380790096278c35386d50bc22a0c66689b1135e26ec6238c2310a61e8c3d28e1d196a319c09885910bb60f7c77c847a8bc3296c2a78a530d4e297c52b806500ce1ee423384630bc1297e1a781c505ea0f746ad8be68bc3101c53786a70fe6178452f87a51382308c65c8d0694bf0f141e68def14bd25c636c86ff0f8629dc4ea86010cae25160f389708bc3029c4a2454f94b60224043808300ce153c53f85e10db2335454186770eca1d8440d86a7150e32fc52b838b048234ec3b9820c9aab1fcc2c4896919c932fe2138cbf138e2f9a69dc0870106090c0d882409a53090c12081b103b133562038a6f0aa6153c53f85e10db21e1c23387b914ce1dfc53b86eb14f619e466a4d278b02165c65a404980ca0124693801504ca047a693c0670096251408e826699cb1fcc2cd8cb499ab101c04480870eca1d843648832999b101c537878d0caa154c66f8a768bc3296c2038a6f0fe6022404185e115060d4c66689d518de1e3432886550aa629dc26484bb14cd333652d8427080e29bc3f987c299971b243d745e18a9e178453f4cbf91c6235c0438083068e) (ReplayFast.packedGroup 6 0x180c71952df80ea01cc3bf87830cfa118c0e782e5052d395e7a883b50f6a04541dc92c900ea460c2be85970b8616cc263804f25a248a472b822d845a19f272bce4d0b2e10643288673146e395c0dc8eeb25bb1f144ea8d9f0c4a4b6e5bf8b589caf00540db8297040a0bcc24184891cae03da969c1d325a54b667c587c4a5af1ed43d783f3106d4b562ce8b44a5a719140db52d196e62dec5bb8b6d1ace2d6a967cb451692454c5a652cd965e2c9c5968ce316554b263b892c8a59700cc3da52c9a5920ed47a852c98ef219f47a883b9022a013c116c1cf052e08b40db5229a4522dcc5bb8801169d4b0e9618adaa58f2dcc58f8b6d16b64b161af9152a5872b1c56c8ad715a62e0c8a952c18b020ed43da878f10614afe13b8f4ea57b1f8c3d187352577139c7a752b9822a04fc1e052b7a2d2149c41692070bed4ad65ea8332a3ff04543ba85810b62171c0088fc51fde02ac2ac914ea23b44744ae40dd8d3e38b48bf91fe8137058404d80dca56720b48f64c1f8caa281c60f878ca56310b42178b96a55f0794956c6ef0c754aae2de85b9250f004c94352a985be4a9e223849ea54b0bac3368240a5473d4426f8582a5431c0c3828c12a2bf457c58e87e716f135fe1af8d7f13794a7e548855715c93b6e07f8eda9e37200c1b48f1aa4e712ec939529d8d4e1a7c742529b901645d2838cf170d5241c294ccab70cca2d2a94bc3d3150e4a567da83aca5270f4c70a529191960212947c0cf06854a361ee8476a5171fd45ba528985661d8a0d7c0e9035d4a1e008899ea50b2c844018b74a5071d943ae828f05d94a064508862a4ff1c1c40b87dca4fb004400989aaa4f72c3c4028b24a4f31fe45b242f1848208fc14582f0a4ef311c6fc527585160bba939c6730c9d12de25b8550a41716dc90552718e0a0b843b04c8d991a17aa86ac6f321a949be03a8073009e048426d926f05e61b4414b526f8eb21d3c14b43ff88020ffc02752658156013a8f9c581022a013a81bc3dd21fa11d418990f5042207c48f981ca8c671f9c213863324c909e61ee87e71216271c4ea90e308ee2f9c6be827922c604bc81b526d91c6226c3058bdaa4d711d46448312a4d30fec7145267a4ce2a541a98a90a4cf0dac1ac8ae29fb717fc7ed85f4a4cb0f741a382f517f21f0a931c7f50cca41f27f5c8071fd5361e3758d8719f13fae1688feaa3970744191517581d21eca1d1c9d513a621b444d83a30d19408e4d889af188e308c7c491cb20461b9c2d39186a04710d469f902310d645d28e5c9af18463e244d88c471a7e1f1463385a910d62e5c8e59174a0d3106c834426184c2004a85fc609217d49861e081630241497e1f8925d87de013a92dc3fb009d49662678bbca4af202c8b652559a860c8a929c82122d92fa63018ceb0d5a2fa2928c8d3062533163e18c67198946d613f91b4a1e709ec879524f869e0bfc0ef909ea49b0484027816307f6492e12c83baa4931c0c3828010a48f1a7435182bb0e063fda922d245157219745a952458caa198c55d4ec596b6198c561404980923b125e0c049178145ce0249172978701245e15181809246028b6c04922d944d602491348067012401940e9809203a2715c0491c55085e024821688bf012422f4c6b809231aa660c04919813b1e0248ec69cf3012473c4e8d80923a3273bc0491ced004e0248012802301240084de38092378a716c0491c5936b60248dac990301246404c2d809230b2661c04919852f8e0248be2806f012401b404f8092013a5e2c04917892e9e0248ba6978f01245e3524384fe431a5d9c65d03ce2ecc3c652418caa071c5fe923f84fe0c4a91ec66b0e1212e4327523b8c02195430e4d2586fe349291cc80306be2e3a85fd0bf171d46b630191aca46f0a440ec523586ba35827f7c0491fdd36e602485c90b9636e2919c5991b6d48c65ba8427163548be57481e7168d41a61a987fd20d21e328bfc04922fd48b66d3910b237d48ae0248ba70d3d44ae3a0912a9fef01247fb5229a4521fd43fb8b4aa4532d343fd8b70a44f1fd43fc8b1a9c5f05ac71752258692195c30081c50c42488e4b58c2f062d48863e4921f9a62281a90ec7f1084e1f22687c65f1a1d486e02480130022253a90cc35317b5485e15c82668817012420587aea42b2c643f68b6aa2c345845bb521395f21fb458452118092207c763520f872239143b88ad915be1dcc56a867b0f2e207c56e8f4115a539161c88e44a41b142426e520b8092013c0878580a077058481d520983720a5a903c13b032948163558ad6a40705ac900c1630b0147fe08a83c0a3fb1bac56b4fc18cf23f028fdc035233547e61ac8ac6a3ef149c2fb51f5905a46328f9c8a511392476126891ca3e3079c0f581c8a3df211c45151ed832617f2834c9bb10a626bc5d789b111da311c1e682fd18aa46fc69f8e95075a0eac275812b0d56217c87e81a520d147ae33c8766a3d3113c2268ec2a3cf012461687b6a3cb06242fe4237809208dc01b51e393a62e7a8f0c43105fa0cea064c0c900d5477e3d188511969477638a87190e0a2b5456f91db9e822b628ecc28305d9475e02485ef032238b43b151d5848a1a328e9cd7710a246fa8e2c92d13a61f2a8dccd4d1b4946762878c8aa32f0a441dd518990be22e4127517d8b5a1f140a8854ca297012408a811d009e))) (q (q (ReplayFast.packedGroup 6 0x4da657b834d15bd4d9e804895d1fde26443f092d98c061ab496c4dc98dba37229b2cb6d0dd62d929b1cb0516022c248a98b06a6c34a8c0b19316a6bf004400b535d8fc226829adc1e717714d665c48af3068e2c725c4cb8317114d5e3f58b4aa6ab2dd45a8880116f14c565ae8b6f16ea338c5bc50a78fc64c54853528ba5162de43f18b70a6972de49a78adea673121c99c531781324c5a99cc4850bfd4cce9608b7b16e61fbc5a7504f96b62db48278b72a64b39343d252099e822dc206bc0d72406004c995934b01ae480c009845725460ed43da84df0afa165c08a845108820acc15c84190ca248243b99325266619d499c935396f62dcc3f88b1ea6734cfc99c5333a59e1944999867726a62d6c5bd8b6d16e61f143548f8aa6a7393499c87c513aa274c6cf8c470c3a1e949a4cb1507ba2b4a99ccb5d15be2dd45908e69172626f2999d2f526661f1499a89d51b3e4bb2999cb5d15be2bdc5628b67164239bc17a834907ba26fa992c04f25a7074c14b5209a6964a8c1da87b501ae137c2be8597022a480c009845108ae110415982b9083219448b092d325fe4c9405692092666013c0e78296a5e30d4c6bd52098ca2458433c804f24124bc2992d161264a4d545bd5325a4ce4cec99289af18be39a2969d34b01ae480c009845725460ed43da844122c2137c2be8597022a114415c84190ca24d140dc866b0ce6013c99c92d326921f149a989d518de4c029aacc6526754d4e5ac8b7916d61f1465291aca697035c901934b00254a2e3f0928aa6974cac9a5535185a22c529a7cb5d16de2dd457b834d22a54d362ac8aa8a69701c400a931725454cf6726933d16b54d265bb8b5b16da359c5b953478fb615f29a2c2bd2687097c0db534188ae1164009533f8fc608b2999d2cf26664cd43e289d51b3e1874726933d96da1aa45b9533ba4ce1e3299ccb79266f2d745b78b2116ea2bdc1a99152a66b2ae45a98b5515d6446c6988d9c9df32d845af8ef9162d4cce5628b7b16ce2dbc5ba8af71cd2079c4b18bff17714cc65598089161d4cbe562808916414cb63e287c309061b84975532b85820ae434f532983762b6a993c82d0ec54bfe97f8b78a64b258c5e78c23136e1f143c68b78a64705ac0b1857ea63f4c7c990c1cd16154c7e0e68b0d16022c0c7a08b06a63b4c2c05781d3009d08169648b79040a2dea98dc1d1036d4c665bd8b6d1b0e2d9206bc0d700e600547a89317826e047a622c2f718894c565b48b0716ae2dcc55f8af10d5a29de1e98a76a62706dc3be820a9bcf1aac6f353118c1218ea987cb4716062c5c56a8e4b153d48be9178ab6a61b30b43da530b87fe4c261b88322840b1fdc5a840d7840a19d406b52eda59e2e8e3108e6515ae071455e40d7840a19e47a883b501ae142c8c182051746170c2d992eca6033a643c652ed8ca219ac97652c9a4de4b245bb526f8fc21fac5a740d7840a3d441da87b5174604541dc8015083219442be850909b61434281804f0cd619e406b85f50fbe20b493781b903a64bc6967930725fe3a6c9788b5b16da4c045b252f1a59e30044d889af1906308c3108d4325e14c1e5bc8ac516de2dec5ae8adf260b1ab471940d7809e1ed406b92ed8f6a1064976930522c3457c8b053059dd64b3c97f93031d3628cc5bf878d136231bc6418621003607145088a51156209e45615303815a28da97fcb6b16b22d8c5bb911b05e7329473240d7a59e01d40398015083215443c180d708c6082c05682e9036e4bd4179876303721f7c97f8b6b16b22d8c980c621194a446a97fd2cf1d321e344d889af1906308c3108d4317dd3f4e7e98b6a9a872d543758b5297473d4408a80730b922e8c28184c70cf21dec6a192fd902a17d26a1c455009e11140cc8d43233641640e99180a5f72cc497cc553169d4bc68af87c285e70bcc5bd52ed887e1e12964c7e51699395e0db83410f090bce5a88b79158a2d747378adf0fee38ca102c2050ee63d441da87b5022a0ee4964839f002a106432892ed0b2e170c28585b32306131c33d804f05e606e40e9877725ea4bc472692e91cae40644ea8d9f0c4a2d545a98ab915d6079c6c352f78716472a979c38b06454bb610287731ea20ed43da811507724b241cf807500e6005420c86510afa132c26d804f0eea131c33d82f30372074c05887770f1e118c97a8f0525da4bcc97852f596b62d945618af515ba489617a9224a5e74b3c7268e5725d240644ea89d31b3e21b43128b550dba1a2a978cb7516c22da45b98abf16ae2d2c57886eb03ce1f9491052ed89064bb4977cb7b166216745a752eda5d24bac7a092d5a5aa2c9a975cb470b3a2ca2974ca8914922b145ae8b6715be240457b448396ea2cb42ce8b4a85e701d4039829705e6120c244843f1ca2466c05852e796ea2d846c38b68a5c31ddc96fc20b036d4b766528cdea59f36d45aa860916a54b0672b8b750fca2d2a72bc7e30ff62d42116cb750fce2c6a102d2c91ea2395c2bd8503040a17d42fb848d258108169648f5107720ed472b8115009e4b7c26384db0f6a08b4914867325a608145b98b7716da2d6c56e8ac30d524b82102c4190ca239349718a371dd608140dc878125ba4b3c972cb2f0b3a2d32967ce9916fe4b3c2eb89b2840b01d40398297036e0bcc2418489040a466a971cb69157e2d5c5b88ad925c3) (ReplayFast.packedGroup 6 0x4f943a48ccb19861ed43a380e9027e1034143922a93532be42138ae08e9326a49f593e50ca2413444386790cd636343a4869b27f64fe495053fb831645729fcc0af014e0ffc02792d300d536369f2904d0cd619e49f586511c4e16042db92a1015e029c6c652a1a5424fce10281cca5432c245808aaf26da2c2c5648b03161a0d8c9f9504d8cf24132924c3d3076141369f593e501ae194482686d90e0a49243818fa72542004c943900912b626843f0938b0b2e363c1a283570686459a826d3e50cd6130c4d493eb27161a7c9f784db27ee4fc412b8283050a4d7400892871a4e486c993895b1342073498580ad134e3a1c82653f784c21a7a9f9d3ed18014f9e12d86a2935319e44d44e27821e04646c6d3e7009d26a69f5866b097e26a46c68e270b8e1e12713c581026e40ec71349a9a7d64f9433586510f0636344d486d90e8e4fcc2cb85b7260645840e68b09161a4fd674d8d8ea7e7458432893d3260607345848afb15fe2c3474d859d1b1d26a68b0865127d2165c2db89a9039a2c245808aaf26da2c0c74d878d27db2f7c8014d8da7ca4fac9f784db0ca24e2c2cb93ed22c21c1492492871fee486c7f78d8d1a454fb68b0869f135209849f8825727da40229f8c04f04ce029403649a9a2c202bc053804f1cce267c4d4895b129e36344d053ef8afa05942c153ed80223fdc90d8fef1d8625749c688dca7d74f9438080d7174a130c9f588170fba321c3b185cb05c61a7c0098266a7d719e426193e50e021a7c9f487cf0ec60abc8ec53e98b024e2c38e809927cf399c03550999b7a42629f2d3c527c74a8c0b2c165262d4f862ab8aa6a7bf064c9eec55715514f6e69887caa7b31e0c7754b8397064d6456353d7961610c457a53d58a8e24b29e9c4c30be94f465758aef1d0a39829e1cb0108422c5295bc0ad0afa4f0c95b53cf9616108458f53cd960a108458c52ff96122bcc21892fea797071456e53c985c61d8a9e3c5c90b963be297ec5b525f9412e5858b7715862bd458f83570836412a9e2c57d27164f0e03984dea7831f3c3b153bfa77e1b8436e8b5ea77f2d843758b68a77b4b3c4e389c91b3e260430e8b5516ae39ac5a953bb85720acc14b53b996e6200c58f53b795d60d3456953b584ba1a8a6b5cb5d16ea35ac5bd47d988c605ac3ec53afa75e2d3c5bb8805163d4ece5988add15ea29ec55345158b921c5c28a50f1a4fa43c47e253b18e021a7a9d7d3ad163a1ffc5a653ad8fee1fe458953ab81ee28da5d9c35717654ea69d493ab16961fc458953ab8fde1fcc58d53a996a22dd44038b20a74f2dc43f78b4ca6a71fb43f48b1a845b08b49a953a595b235b456b53a3a5164de27f5c0731fd54e8657d80bb1525121624284870bf94e7e0db806ca73b0dd4191539b969a2dc44038b1ca3db20648f65397a72e4e669138b710ffa2c729cbcb1f16ee200c5b9539585fa3e4a9c6c3d3079a2b2a825cb0b15ea2d945bb904b15854e265808c5516294a261609288a3ff47fc5a787f3163d47fe3f387e516253fae03a84649df336e4480c0132719213e3bc92ce8fb301cc0b184df0b09118655d8ef916a5035e23092cb1202480c23087d927124e0442780d708321944263895d00de267c4d28feb135617448bc86750cde005c7a08d26a2f3267c4d2802900de165c7f7935d0f8a27546378c010aae0d144b080ad01ee3b0c0c9835f1a453fae9c0806f0f06118c8ff804f04ba0fbc8bc4901a40611843ec938927020e7c06b8455088a1f542e285c90b6a459c69187791a4e1ebc4ae8601003a25047e284190ca240249c689a10cea19ec00b895b0d6e240430e8ec312d602b44298feaa7274ba45ba47d9a406118442780d717a247cc2c0825d076a1ed426187d90d3e00b4014855100da01bc9c78fef147617dc2fa848d0e8e20c23ecc84f08c247cc12e87d89fd73fac4b0539186a61e323ecc7d90d3d4e3e33a866f0e4511869c492032716118400893171ea111869c480d724064e3c2328461098e130c3c1806f0052396493e93390eee3fbc2ab8c5912c14e3e90187db27154e360088a3aa7174c5c2c05389a656213a77acb0916f22c7477a8adaa70f2c345b38b7515be3f7c5c7520996b22de45bb920916c54e161fe804ea70734c488d53818022142c8d1536f97a24dbc2be5037a1fe40da949cb0916d62ddc5b8929315b54dfe5bc93690f194df65b68af516ca3674561529785ee4a5a8c2cb03230a2aba9aec2050b664a1c008935d20114ca65848b7926522b029bbd37716154a2e9458b7b16ee1fa45b94fb99f722b7a864c48721914dee58186e1160d4de65858b7b26ef2b0c0dd8adc9f772b947dd8ab2a6e33a6c3c6533f96122b6c17b83ac845b08b499f87fd16414d9e5b786ab16e94d8657d93478aae2a4a96cc2f7078e0eb2427c0d7083219449019361254604741da87b526de15f42cb93470882111496c93671cb216cc9439009132225743b98e651a4e258c375884ea6cf165c72c85b326ce4a1a96cc5970b62170c9439009134626444ae87e525b14d1e9b080d7254604749b7857d076a1ed4901865126e24d1c9bac06d08c54dce37587caa6e3165c20c845108aa4dc42d992872012348c4c8895d0fce4b629b8c7831cb14dbe03784dea6db41b456451fda3fa2b529b5cb6d15ea2b745988b65154e1bac53d8d330f95)) (q (ReplayFast.packedGroup 6 0x22455e51dd8dba2bc28bcd343002544161b48d8ea14f1a748bc87228a2b38544e38d2f18de2ee45b19391162d02c628a94730a2a1dcc28a86750161396e03a8e5a9cb301b4037806b1fcd02c628a867b28ca02c472c931ea0ff2d945ad8b7315862c7c57a90738dc201e272ecf41160139669f28515015e013c05380b128ca50143ba8e591cba399a53bd07f16f502c628a87730a2a19d428a946501ae1944261867b28de517425f882b0eee44149e985ff0b2e16cc0c881931fce013c05882db002a082453b936b20e61c6c8535073a6d6426412b82c30db247748398b6516b62b0c9eb8601038a1f2c79d89d2a0e71f8c8398b5716c22afc5968af1154618040e2834908622f3479d88e094ef2d745868b7b16ea2b1456f8a7715ed51769f294650a2a19eca37945d045a50142cb87771cc651c44ea88e328ce518aa2ecb5d161a2dec5b38b75158a2b7ca2e8b20a8df145406b80af009e51bc1c383ff105612641458322a8df145405780ad09861e3c7ed531fa6664c7a9b5d09928e251bca3150a7a14e4f5c9b54ef395e22ab47798ae2a8e71e3c3d75471a1322c2c5b28b7315862b7457a93d703ce1b845cf83491a6951be0d68ad915aa2aac5478ac703ce1b841aa84311a6a2e7aa36cd33067551ae5558d37158d282656a8aab15962824563546980e64c5aa33c1ad15aa2aac5658dc5158d41fe5868b6716ea2b14590907f15ed51963b88514a8c741cc5644a778d6e29daa30cb5315762c5c5098ad4a8bf2c5c20d8aeca8bb1adc6af545b8efa2bca893d12718a9516662a88511aed515e3708d76a8ab0d8c6c754538f4e4e345868ac91a762be26e2c1e71b89412e3be904aa7734e34a128ac8a44f489c9dc54519d6a3e143e0544f825e11f2a26c3451b1d5116355873698630ffc6184e6d9cda511458244bf898612fc2d885f70aa2064481d8580a8972c1c0d68ad8a57f1aac70a8d6d0dba1cdc39a813109ce4afa902d20515b13e967d28b0ca8934b945bc5367961a2dec5909367237d511ea0d87c0a88b345c58354438bde1272888c4db2221510616d8296a87f09849cf543d95be0d7c5904f859f0a2c6aa1dc373064550e61468414a86f02bc02754358b621e12a19ce5d0af950c626d85b30af94e7e34f8fa7273e1c8a882c5b7220950be2c085830b92137aa16c3ab28570534084542987620eb41528250a18b172c03990c50b02137c3808e26a84f5004027542587ba2be2a11c7010fb9508678789e8a7d31fdc804538796922ee45a3513f827e44fa9a8c499093a0e3c6f6513d89be36342e487dca0f74a040e44e7fa6a22ae23a4c2fd15e5145628a87491cfe1ed461684c30f5e44f441b85b720f6160289ec5151cfe221c3d7807309be172c3e693e89deb03040994e7f8a2a1d2432893e5227a39fc3da87af271644d41e287df0b2e16cc09f804f01d2131c1468291050e508433e922b0db23e9c11c83451dea363c9c354218a2a1ed49f2913d27161ebc07485b30fbe0f1433994210022004c90d8ec31fde3fdc46e895ca7e34f74599513d8a2a1d243d7938b261a1f3c41b4097812e00a26b5caeb15de2bcc6b38af08a2b14546b585b70b02130c83d4d6b8e924f9428a8e7f01ae19449c585970b6616c489e867d098e130c7f3920925164fc436c82bf056a35ac3c683450472508c02781cf00da025c1a18784a84704ec09f85ff092e20c28bcc69d05761a8a89ed3e50a2a39fc9c585b10b66194426394210022004c93e921b250e45e4218913ca8431c549f8d3f70d3e095c9f853ab869a0d9454853a396022e7c5754e7f8b6a38f62c084c30bee05649c54515a7ca1d249d186732756145471e807300e2171c3918e7f1cb2507e0508a369cff399ca09804e9c7b1d249f293a30ce64eac28a8e7f1cba38f42e8541d93a6397a73fc74927ca4e8c33993ab0a2a482441792291cfd506e8e486e115e2397c58351c99606397c5764d6b936226bc6418c230f8235aa73fc67301ae19442e18fe71cfe472288ec1cf047139fe3c18e7e9fcf004488e4e7f809a165c12b869f0db20afca03806d014239fc3c689b11906363c6b5cb5d1fce35aa88ed0091a4e004c88e9286a393013c05580af027e029409d91c90f064264a0d51c980264722a0dc06d27ee0ad473e849d0372499c99d89b111aa0c5c8eecadd23ba2b4a28ad3e5274619cc3a484bf2756130c28a92290ca2506c2e58b0916b236e45bb8b6316e21c6430086b727ee18744d08bcf014e27245438adaa8374f949d184bf098614543bd93ab0b96504c0278a37014228ec13081cf002607d40db541995d65054569541795e22b64a0ac34d0629503e008940ea82702ac51b5411a7ee01b2a07d0091a4e004c4ae8017281b1adc91d53ab8e924f949d1867327565012a05cae90aa62b92a04cb4f0ab22a9aa03c1cf036d50162be84db27164fa4a01c0710e45500638c82570d3d4ffe35b8a86a7574f942c0857d27461dec263938b27d21c7404c815902c21a6c03581cf036e08c49d553a3a7ca1d2433e877f0ca24ffc3bc93a3014e02bc3218e591cce013a9d1d229274607349948b01155e4db45648b0720ca18941b18bdf14454ffe9f287490cfa190c9f453fd97262a1a9fcc1d506454fae5758f4115e14a867a08b1aa09b4d649614e7f868a39fc93382df093d363628684de8e93) (q (ReplayFast.packedGroup 6 0x1f8c33a80168c8700ac05886430cde2e242be858126de47cc26f83b70ee60a4403a867b25c12e26015947300561dc4015866f0c860f143b985970ca2145496793bd277e1f044ea89d31b3e311c992904e8cdf190c01580b101ae1ed4337936f249647ca337c7711e96160c08a867525fa3d2c8d1866f1cb1190e01580b10c862e245e8857d0b0247cc08d83b705221dc433a84db01622efc8bc943e977f136c036938f0d3d2e26015947312c3190c0588b8901ae02c44b0857b24be261e09f90848c8702c406b87b50c8638a48f9464380561dc428a80d7016237bc0158bbf23461dcc72c45158cea00ae05880d7005614544c38643222247cc7af83ef272d44463ef87af214f4a2c2da92288c871f7c3db928b0c861f742be869b0775261e28a802b0162035c4c390a70b0247cc7af83b707de4ec48b050a781ae02c40158515130e00cc92f91610b6a4eba4c3c7df1bde1edc3218bd123e626844d2825d0fc24ec44cf46439bde2efc8d188871342269403687f726ba16d44d14515805602c406b851524ba190c4c380d7016200ac28a918322224e048d190a70d3a16d43e987b726d54e0606b80b1177e14524c3c98701ae02c4015925d0a29460e8c1857b28dd261e01580b101ae37bc33c8515005602c44b080d70ca2261c3808bbf0d394b460c8915ca4bb2e242bd83c304ba496e09f804ea48f1b846c749878b2e2efc8d188870d3a491c4d08987133e1b64a2a4bbf8af60ef25c4c583076e1a8a4e1c5cb023a2f249c045158056190c058896101ae15f42c091f31ebe136c12e85150cf20eec12e811b17a20fbc148939f02362efc0098fef1a4e3b0c3be80171712503c5ef8b8e8a2b258401580b123e609742c0811b0afa136c32180d70ca20eec5e883ef052214547468e7d002514564d0898712ba257c4ad9371038a4fb2015c9c30fbe1ebc058925b1e96160c08a88871386145401580d7040a45842d9801304be49741dd525b93861f7c28a80b127a6521c10250c583ea0b0a4e1c9c3016243147a58583022a496c3da49c3938619e496853bd96ba2dbca318b7aa5a314544b080b1218a3d2c2c181150c8600ac06b865125fa4b3c9838597078a4b4488293c716d6518c5bb52d19e96160c08a925ca18b270c3218515016200ac967896101ae19442be91f30cf2132c12c83bb078a0fec14883ef260e43149de9371278e1e0c96881dd29014f1e9b889b119064b3c8828ba327834f2c31053bd95b62dac5bb8b1d16b22d8c3758beaa5a34b3c98389b1136e320c4b992d119f218f429f8b2aa5a32d949768b52a18b4cd497a94632911270e28a89c30fbe1ebc94549c38c861454058802b12c2035c32889c31e96160c08a90c50f6a194406b80b112c2190c015851513863d2c4438583022a431438d867d076e4b5c2d985b100261e140fa9479280943162cb92d1218a4c941e292fd8776096402750c5938e27046cf8c231cd241369df87c0938719f432891f304b20eec1e283fb07de4824a0381f7258641344e145158a2a19e428a80b10056190c4b080d709861dec8628d0b25fa50bc08a93c70e1e097c1dd92c7082e0b749e052c78e1e205c9e450c58162035c8f98259232e431228ac0b10056190c4b080d70ca219f4a17811b0a2a172400981f5022a013c0e79480a27b2dac5bb946316b1270e99e92c713861e3228ac57d23e6132c89e877d04b2073ca4087df077607741e283fb07de4cf49618515258e4ef499250c581624314a4585c90f9e130ca2e548b8afa47cc26f825900ea4c4a28ac51515e519165778427163114565b58b710a2a2dda015c6430162258406b865126de165c7a591a3110e26844c3806d12be26440158645133e1bac6c787df0f5e4d72322c9a10b8a16d451d402b805200ac1a2834d0686269a321c0b101ae191471b912f0cd6190c1328013270b046c1e146438c8a02c406b86430f6a49a49c24f5f8162520c8f946438ce619143bc928b0162258406b86511ebe165c3c0864329161a7c2bd825d009e04fc1de4f5f97a226844c3801712b625744d283631ebe288aa45d1a30d3a26844cf86d91d32363a322c66b0c8952265b58b5515ae2af457781c517b9521e01987b68c8b02c406b92a3023a1de43228d66a90b345c36e8dfc8c8b4a8c08a804f04b20eec14886452901359e9b785971acd45e68bc82030025359e4d0895d002e26446b3899ea9070fec3da548184b206daa3fcf17155935369df8d4ca8fb2dd45628af705ea3e4aa3dcb610fc62d9a9e5d3cb158551e611a82c29ebf1adc7af89b0a46348c45785477962e109c576547590da1a32a38c3dd1c2951be13283c292c325843b980b112c20cc406b946ea66b2bac58a8427266951be05380af0ee219d48bf804f24963962865cb150d5a2c624b0c0b101ae02b405780a712c245fc02783bb04b2268486589a292c3035c05883311e56029c05780ad22fe013c1dd82590efe26844b0855713553caea3780a7015e02b432884c30cf24bf48bf804f07760ef412e825504b2046c4d0899126de25844af895b133e165c9ae836d1e5551be05380af22fe013c1dd825d04b239642da936ea8cf07d48bc546583721892a31ce65172633aa882cb5915722c546a19104a8bb004c8bc8e7d05621d8aa02c013040245e29b5c9a100da01bc0358e590ef624029a1cb6b1632) (ReplayFast.packedGroup 6 0x84e9678c1704262d548828abd0ca21e341b680ad154144164d88f9b99063db63288d3d005506ce14281b29d4f096422894788427305c1098abb16a6194475389b107422d94a5c91749d4f1e341b68877815a2a7a109cc17259e19443759105042621dc6c782f31586330c7538ab085e70bcc3e04ecf9b3e399243bca51142221dc6618ab1193e3a9e1b580ad1519327e375878d183e26c44db89af12e6308c681911b19b213f4214815500c621bc455891503de53340d3892c90ef2b0c1d3878d068a0fac4b789d319f2340c88d83270a7e3e6c55643a793620e866418e6484274b3c1d0836906da084c66180ad1529084e1ab8345259e084c1d38a59150a0fac4b78d030f0614fc53242138dd61f046c389d50426367c31043a786ae0da437592cf0ac2327c4b789d31a06446c43b8963179e25ec1d34c9f86da320c73288f9815a2a9a1d3c4fd0a7e0e9c1528be51eda128c25984d71236244a1d3c4fd004a0554031886f1206245421d94cd0966225c25183a70d2521de67c8d03042614fc8d68b310cd31e0c9be43eb9906311c33443a18dd60c242b0878d183e363c4d889b7135e26ec0f38c83116a25cc6118853193e340c1d08799198621dc01d803900fa00f403f8a5914c23e6423e8d7703720f141f58a5d064623e4929837514da15648ac4877a236055427e886d03c2079c0f280230dd635144378ea7117624546bb94cd10ee24b21d0c78d135e308c88d89b712e6340c4d88c83193e311c3758c1f03c2079c0f28d8f06120e84233945d1d4f055427e886d03ce0794011806310de240c48a843b299a3a9c49643a18b2e15841d091b715090e860aa84fd10da311c0118d4510de22ec48a94cd125a0e8443bc877008a093c76754cd89fa1514a65c4a50965517652c8a8506e219a2753c305074e3a9c2518be487430e7c1d08ceb279d21de48d88bb10ed44163758c17259e19442b08a71157251746618b15220a0da43c689b1136e26bc43689731846340c957911b09fa10646a293c31236462c12286931eda128c26b545d95721bac60b92cf0ca22d6ca2e836d015a2a72a2ecc011b1e26dc2cb897328ba1e0c95b92d4a993064c61a4c17a59e305c5aa8ad7298e2af260bd2cf182e2aec56a94c716a5530e0ac813503294f064109168982f305c66193c0a7eb0bd449653c18dd6305c32893f50b2e52e422f487790ee002c26b868b0d261ac483c5305a0f21a4a60bc6512782119c60b8a45150a2d945ad8b6d15864d9456e83630f1a363c60f89b7135e07940f389731846530c6814c17a782119c3289305182d531e71994c58d4e00aaa5bc82d22d14c169679305296e0c9496786eb298a1ab45d1896f13a61e0c68187c10a7e2acc7198acc9747320c5d154c58dd629c45188ab915a60d8c6008d8f136e26bc4b98c231a064abca61d11b09fa05545078c84982f2af456b8363180226c46418b55182e2d7a982cabb15aa4c145a954c18a4e4acaa5fc43f077552de98089b1190652dc55d8ad516a652f60e291aca96f4c044db897313623a6496786eb1b1e165c8db945d957234dc57553c1a59e19449b889b1190651749e08b5aa8bb19449b889b119064b3ca2e8ba316a95176328945d26e226c462394b70dd64fd43c1859729764b548dbc86d236e2fb2a5dd16929731d3c01554b795aa2c5c5a994b587ba33c2a2ed371136e25cc4d88c83259e4cd45d1937c8747274c1d1945ca9672d8467c8b68a9630da41b58a8c999f333c3e054af8f065122a56cd311a6d52ae2db8580a95326044eb54a7907624b2065c0cb005152963058638a947388427e899b1a5e340aa50c2d30e75365647789d507561f0c1228d94a93f0f4c17b83aa910318344404f7183ca3dc262ccb0915822dac5b18af305fa36740f3843112ee239c199833b068a0d540598c59154952762758f4ea937497c64e5499a4be52622afc55f17cd52662c186990781525e3e287c124621b84a3b5495a77e1f0a5d4c3ef1751524e1a68d8ea92321b4345496192c22de2a47c1e70671523608a8416a9170b8c16154898e1a1d8aa43c1e71b3a0bd45eb909ea8f30f0c161811b002525a64b487c2a8e72d242a98b2aa8bb311c70a545587de37fca404fef80223fba850c7052141510626d87030d394976220925ca87f0f8c3d3542f90d6231416b4269877a0f0415c8268a80b321c02753c994f228e44fd827916d94f1e1488416a77b2d8c6818b6aa7632c741ee8ada9ce339c47d2539f95662ca45958ae503ce4c429c7c6ad16294e0601680290aa14dae5b38ac516de2c8457b8b0d26b62f5c6e252e7957e2d8457881e725cd4d5e3f49356a6bb200458d47218a261c829a9c3ed070e4b8297ed2fd1cc22b5a97ece611eba2af2970c3bb055e1262942cb8904aa013a92ec2e30939492e8ff8b7b16a21ffc590518385d60de424b5111a10a2de45b887f1163942169a992849ebf3d7c5bc8b1d0fe62d327afcf5f0fda1fac5894f5f96a220145904b8787de2e1a5dfc7c50162345c9184b8784aa51024b0caf3084e2c72337cb15196a2baa321c1fb058514565c3835306ae2ac206bc255077502c658c8cb515dd00ae01586430fbe1ebc05886750ee24f4c99940b180561dc4058802b0c861f7c3d789611e96221c8d180d70cde145411693330b66004c12f8b89a4be0eea337c9a5133e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15640568aa2a20b18048824d7f842620c494592090cfa19449e98597293235fc328929116ae2c5456986e106be363a948c5d5041e19442b0860125222dcc58f8add298f441491c52919e8229f44fe8a3d16362b641af878d1b1e26c44dd8c6f0dea1bdc623915910a609e4a6d9290a93302b405784c31fb535fe5b08b5316ca2b546bf8b16a8af2dcc58f945716154f7e0e88bd11cb14d465968f411661215e9a883bc842719e442b8cc304262de442b9307158a2d745b386010ca22c847af83692a414c1e410953c90af19e41098ac516ba2d9c3008b7910ae08144cf94c715bd267e9688b5090af267c109885716f216c459992b7a7be45724cfc21316ba2d9c3008b7922c24414997485790ae330c33c8213256e2d444cf8b0d16f24fcc968c0ad26994adea5b8856933f551c109885716ba2d9c30092b725a2497c4cf52d18cf24c1a95bc21310ae2de41f680ad1552267c95b83ce90af215ca4c92d104265264aa68b0d078a2de4328953b10ae03a4a4c554d90ae00cca4cc8570f661d3c3da4857842645845bd9499138e215c1e294c50f49552e0ee8c1e90af52644e3821316f645845908857161a53148df553b95be50f48c4c2f72001215e1098b5d16ce1804a4c89c712fe2dec8b08b2116f2280c5448651073e267c7378b6f2a762e6c3d28adf07be04c4015874f0ea2215c2c0857d0236132c5f68691009e1bbc1498323068a02b43c68195136217ec6418b51235a16440cf9188933f2f444cf82651bde0f040b181151c5a545aa4cd16104262d74a4c8b78aa772dec8b08b5d16f239bc3d189c7293331bc33c932e98b309741e04213842654ec5b18b5918b2526466185970fbe3d7c58e81af15b645b458484211996485437587cb13aa235c50995498cf22b02a4ccc591986526462c821325a31f7c7af87af0ea24b446404c298c4230a467e549998b2339c1094f6b82d63daa6c1c2b907793166a9d8b5904261f7c102916116ee3164aa483c516c619e4560949916d61ab492f8b0922ba064c55283ff1b062b6aa9fc2f7113152662db85b31fde475c8ae4f2b92f61a2a62cc21322c20814a9d8b590fbe55242db85b31fde0b8c2d88b2f16ee2d8c32886790a4e2b042ff8193006e2a948eb8b6b0d5a3cac584949918b20dc422384989e572d8c3758b770d5a2a9456086010ca254fc7958adb196e258c1dd897b23a9475e171870523ad55261099547840a55163ef9168aa870ba4027554185262f0aa9fc419087e2bcc1aa8d9d03ce02ec4bb88e7067154ee10987df2a7654f63d98dad0f5d54ee10987e10fbe08148b091690a4e16c42ff8b3103264f82a9cc97b12c554de36784050f6d54d636787aeaa67497c220849caa630f1c1af8474aa5f2bec17b8accaa5b2bfc17b8ad0aa5704bc0425529aa462752a93c7831cc554965648eb51595548e6cf8f6caa4344143c6529187ba331c2158f4f00c604bc94854e99d1253a2a8fc2eb070620b41ff8498842719e41094b939ade2e4c7d5551d8b221b043d1551b940e0aa43e142f38d960bcaa8cc3f527f13a263618e88aa2f5104009870527ed54564168c7ea77b073c12d8296a5ff0e3c0c984a0a5cb2c0c62a8b16a5a304f42fd510788320f0a179c3f505ce09740ea82968427084c5b18b59158200ac353874f05e61b245b586eb220e1f044ea8d9f196e45d456d510785e600ac364874f042645b49de42f380561d3c1098b590ca22ddc88392d105e6165c8b494490f064bfa968c213220e2c245bb802b0d4e38b497292d12a2702bc0e652d1961245149688b1ca9332b6c1e98d82a5cb2c242cb80af29764fca883c21316ee2b045ac865129324b942339106a933084c5bb802b0d4e2b045ac8b631c5a02bc56d9499196e544c58e5507828e17aa9decb0915822d649de8cc316394ef65b18b6b0dd601e46bb8af313aa235c50993bd15b552be4929506a77b06bca57510785e6165c5b18b6b0dd618041cf91b712de367488352e58ca20bcc2cb8b6b16c61bac58e807915e61e0ca5d92e485e72d8c5b586eb05e5441e5b58b63150229044b789d3277a4abc88d84fd220d544e5c98be6aa23430c7f74c4f823a2f4462783c30b8e098c008550f829217aaa86d25f1bdd542e0c585fcaa131bd42588638aa0f2e5c28f81750bd5184e6ab8b9329b5084e32882130c262ae401586a70d9238b45ad80af15a60d8c3c689b1188e2e6c5438b1529322c02a82c1c106354b4e12d92d28c27084c30986c90055184e109865100561a9c3a787511c5a184c05781cd2a0a2aec5b28ad51606299ca4c8b16aa0b02bc0e686a70ca21804a819499220a4dc2a81cac91c662abaa4cc115293154062ac8a9ea9ff10fca6f54fd883253ee92f94dea9e753cc58954f9936226dc4d78c4722b225cc61194db0096535aa7bc559149953d62ac8a92a9e7156454a54f180fa01fc23d54ef8066176aa76c0111fed13c62788638a9d703a43da4227837a089aa74cedd1dc9539e491851e9c17497c70554e59c5a5012a71c70505c611048eb849ca9c345fca6fc3bd07760454a6754dd9f222fbc14f82a9043d536e36183df0f49536679492eea9af167c2d08b97177653562c983e10f4d07960f286f7140d534e275861ca9a30eeca67c25d009d51764dd88531362311c1f091d10f4d456664186c12475305e01280230c79) (ReplayFast.packedGroup 6 0x52640688b6b0d522c745b186e10c0250241fc8b091aee274c436868b09964fbaa04c2130cfa5024a1d549996d61aa45b1860112c23e2c88d5409842603443da8dd7097e19f29ecc0d11c1302bc7044bb7815238223d6c0d1042619f43d6840307062edc3da92d19bae4afa650cdd707064afa5dbc0d10f5a084c33e80a3870632840e884030f6a2e9c0518bb68f5b03441098c3101a2084c33e8651015a5264057802b1c121eb436992cf03aa3db4a1d8bcf136e4cea704cba70055327e64f8d8e986320dc8ba44bf83aa013a068c0d10ca2084c94584bf1c1230c49ec937ea203282c8f94e0996a24b4490444bf81a22dec1098b7516ba2d9c94592090cfa083c3288c310f1a382425f8adf26fe0d941a68aa903261e0c599940912de0d1435b86011492280ca5089c71b3e3d340df830d113614ec297852d192618e441f86e52201528654387a5161a0f1421f8c9d0776125c141871ca8132d745b386011f3512fe109920901a230c4704867d015a2aa42ab84bf1665382694586510f1a20c4a4c943c986303445ae910516cd1afe20c8e0881a3084c90480d118622dfc0688c31168a1afc109928b241219f4328940915a6528472cce590f1952865ad8b5716a61b845188a7113ee119c1078651136226dc4d78c47133a308c1108e250f8233442d094a123863cfaa50c0631f3a232ca50540981a230c41099209207702b46804c3181a2084c9048c3120764bac7a092f926a14bae5a38553165140ee5a58c4f8aa62cb2618c21324124a2c068903b18621944a048c4f15ba4bac3c6834d1e514bae10992092516034481d8c310ca2502462792eb16c9313e7a086b7189d50263c19409148a2a145b28b4f15ba2bd430086e10b3e16841a682f5183e1e340f689b1136e21bc4b98915135a5316a66892ca8133d045a38ad515da167c2d0834d0f1a26cc4d889af0b22164c6238c231f56470c6b44c3195b21944a048c310f1950268828b60a57f4fe4027503b815a406481d92bdaa022d1a81dcf41281140665a58559154533367a08b4a81a31afc109928b241219f432885610baa33344fb8a7116ae2d4c5ad86e101a22c9c80c91871b1e274c4eb8345188e26742ab92bf153a2d540568193006a50c49db80f70156033c60982df088e07ec24b8239246e0a44a868414a0331afc2cb90192076465682c8580a077064c2cb903aa0333334109867d24124a2c35f80d1164e02b47bec557153903465a98b570dc219440688d8f097e39663c193b681a314dc5ad8b5316ae1b845188a710baa19442b084bf15a6034454e83650f1a26dc4d7899d18462fbc0aa878315d6470c2d794c51c4103465698537146229c42ea8561071e064c01a878301ee2bac9db80d105ea1e3480089af078a308c5d78bef2386434c20c85af092e13b416f8c12999b175435f82132516482433e86510ac2396453a89f916c22d9435b8ccd232a2ca4a6c8ad520321e342ab8345069a2a7c5768193006a03dc0678f7d230e274c4eb8c47133a1e8c3d28fab02624af27bec6d9277e50c47be8d26a0332b545b28b610d6e4a2c4d889af188e308c543918720321f1458186d908323a349ef838f032600d404b80f6a9b3084c33e86bf1cb248249458b6516c21adc6669195015a4f7e54f85571651465632884bf189f2b546278ea7a7be1e32627cb6516c226c44d78c4718462a1c8c390190f8a2c0c36c8419189d12fe2d884be999b165c6668b290aae465454f4ccd8ca233343c68ea715aa4f7e1a6905c999b14dc5b28b610d6e27e451a8a750baa19442b089b1136e26bc623899d18462ebc3d187a51c420f1466693bf0dd21efc75385af15aa054c5439115160653fc5764ccd82621cdc39a8bef04ee45dc2738ccc9d4f165c25f4e59842648243008e5916e61b847539529230d4bae37089af1846461a753c2131cb21afc94592090cfa19442cb91050f1a3a9c56e8365154e46560c9903b898617da753c0ad097e2a9c2ab9350834f1f0c49682a9034e465272cc6010d7e084c94592090cfa19447a08e59220a1e3475395290f813a9e1a286d9277e3a9ca1885b10b6e4d442ab8aa3015a064c01a80f72336304c7bec44703f60b7c1618e05047139667a086010ca2165c882878d1d4e39649a8853f0a72155c31c8aa312de02b4623892d15b20bdc1858d99160e53f49924ea7868a1b649df94310b0239649a885571546064c01a80f7026e1c740b08c13012e40ec04d82e503ea3a9a72cc4bf15b230c61a68f7c897f30c49ef84be989f3a346278e58a22b0d3466e4d7f84ca06da35fc213251648243288d7f222a2d5c5a98b150dc21afc6c7836b06be4bac54e46bf8dc22d145ad8a3114e227dc35f92391a024bae0568ad28d7f26c44db89af188e267461186bf17de10a4a6b86bd0b2232fa88ac651222a2d845b28b17168e4baca6c878d0ab20d7c54f80ad15a9536635b89b1135e311c61194db197e461c66887c50b22164c374842b1ad14bae5a38b6513f228d453a92eb29b24e4482e54d98d6e26c44db8c47133a536c65f85d90b221cd437494d6a22b44545b98b1f0dc253e456e9239135e308c8c387c3084e5362a7cd115169e156447c51158ca23d0453e89fd147a2c6c5a5953b15b20d7c3c689b1136e26bc63794f9188e45644b98c2304f22134a6d8e2500964452a9dcf412523)) (q (ReplayFast.packedGroup 6 0x55223a9c3cd188e23b48df83ab0d4e3a8a068c0490ea6205c3bd80d11a4a4b6a515c9af175e26dc4b989b106ae079c17e8a2a9c1310643ee40d180921d4c40b8d2501a1365e8db86d90fb9034633c80490ef6194406889b1147e02b43be930081a303449678f9a9a5b0d8c50d4d258b6a45a2618c0c302652e8e009895c93a31ac44e8432f8c7a0cbc44c4753a97254f402487530b6a52ea3a9c753169e01243bd8eaa8ea701243bd80d10ea6247e0568a3e8ea74b3c328867926e226c45d192da8ea32ae458a8dc515d51d3e3be8af481a30124380802b0e9e1d4c3a88e2d01a230c448f8ccf888a53ea618c5b5138706442fd491f809203343bd82130b922404226913e81a300ac48f80490e021b2c36486a701a219448f98ba50b96270c4af8d2320123b0c009895d0cf2299c7fb495f88ae3a34036491f8056012436486a701a2194433c93711362311c48f82172095247e5808b030c02540a10bd38d0f49084e2c0810f2715034601580af1c59033622785cb0fb900a606680288093084c33e80d100922de448f87df26aa421473d8216923f084c0248b79123e30c44af8adf00564f949a786d3087e2ea24afc0d1042619f448f895f186301246188b5116f203440158ba701564d32650c973133a1b94503829d0e6d30c6024821316f2034433e891f1cf6209410bcaa9042e2ede2ab8b32923f01245ae821316ea2de448f8b6f176e50f48a94bb796de2c845ba8b5d16f202b4554836b22a5247e0248b2116ba2d9c300821316ea2de49ec94c715bd069e0578ba6831b05140c0404980921f7c0688213031a2dc43f88cc1163906363ef8cc12109028e48f84d6809319440518b5316b2084c33e80d1009206345aa8b7f168a2d5c0d3895f176e27546378e58976f2b4c5188a711be2446c66885a10f062bac9db82f5086e1e3485f884b136e245c4b994cd1a05257e2018ca10f69069e10980a316a62d6433e80d1009206345aa8b7f16ae2c540d38ad3247226bc6118cd91e7d069e109867d01a2028c5ac80491861063605182130cfa03445ac80491a02028c109867d01a22d640248b5316ae1b843288035034e2b4c4af802b174e06345db89d518de1e3496d8d25276d2ede5d3818d0d9a461c2cb92d51a5a47cc9d1495f96a62d5c3708b59106e2c5491c89af184635dc5808e5725ad069e5db80d080932d4c5ab86e1146229c410786510ac2175402492cf16aa069c54e895f15a60d943c68d8f136226dc4d789731846340c5dc911b09fa055415485af0a8a3d9c85f495f92be2f1e20190a892bf2c541b5878d135e308c88d84192786316c198811512bd069e2ea86e1146229c410786510ac239ec58a80ad15a648e41af89b1136e26bc6c789731846340c5dc911b19b213f40aa8429034e15142d7495fa23610649e18be3231501265a98b570dc219447048ad312be2a741b2878d136e26bc4ce8c23178e2c54412802b0d4e2e9c72b80490e6e06449d182c51b2d2f1e5a98b570dc235dc580802b0d9a47cc2cb918692bf2d5c5a98e0915a61b8401a8e7b162a48e44d78c231aee2c040158ba70d9a2f1c0c791f30b2e16c42d985b7243a50241bf8aea923f247c46542b79a0a446a051c95f16c6084c5b882b701461b8482c9529199d395e5e387b292bf0adc051865100561a9c80f8ad5153e0d943c689b11906257c967861c92bf034480f802b0ca2028c15b92bd174e2b5454f83650f1a26c464186a7226a416405285810b064624312895f0b621a640dc8e5728dd407e05182b7203e441682c92a2a03f194406880a3056e00ac353901f220a46ec3c68a3f0f064eaa882c21301a2028c15b802b0d4e407c328910523761e3491c8365226a2a528ddc9b1190648ea882c6010ca22a8c1b29520a03f2a3c67a8651226a2b2c882836b0f193d9e17a81a69ddb20dc3d74507a01614a4283869c99eb407c5684c9f95920d9454942b7842619f43288035193e0e3c67a8b6316e21b84a6c8b6b056e165c2be84cb1aca52644bf42b78d5241346c3948513aa07741628d9f237608e20dac2b7036a0832753cecb1dd933d6109867d01a2327c73d80a31ece2b5495492eb16be4efc5b086511d4e26c44d7886d1846359468b84cb19e953fe1228bf09ecf084c33e8c9f29fe53640158601071e00d47b686d312c60b941498bff1ece08e2a6cc0d1193e30b4a6c54ff8426034464f92a916d2180405593e51eda258c611911b0056013c20c8ba8a55330b4a504e7b871e00d4412819318f217e473d85b30b6e466c9548c12993f084c64f8b7129fe2dac58e8b63277e19f401a80a301a21944a948d7722362c2420c896106fe551c01983baaa8f091403b8e0517e208e44bf81dd258b34bc67c4d67852a375c0274c9f8ca2084c33e820f014653fc9678c9f258a359c01552c5962e2b549628b5e9acf084c328867d014653fc01a910501421e349f2834517061b4c6b38293051e54ee0fb8238993f4efc53e8a3d16c22c6c56c8b6906be327aa94c9d52933367ca4c550d827e2e9aa80c291051a08e2a7fc0d1005653e60558ba6a9b30344a50c0ab25a1462658b8ad516060d7c1e39188a93318047b6540981ee466c609845129bd4b465d387b49b2b2c5c1af8ad48f5b10841e382f71b29028e06882130cfa1eb420183830f6a028c96847ad842619443d68b7127b2) (ReplayFast.packedGroup 6 0x4922738c39f1ce154de2339564a6bb208ca9b4bd1902e2f4289ed35d22794d661849358a55716ec955557d871e3f52abdc07d00fe11f2abcc6e3172d55de21486f70f9155d637781ed262155ce2ce8df0aae31df484c4f27884235dc79392d8a6d72d9c9b5865b158955be28484c8aadb2c3c3f98b24a21715545474da798aa442c6d3556b90561e5a67bc52f19ed18d631a833aaad30e343cb5567872a1e5aab2d55b06a22a3aab1c82b1de133ce17e835119e529de1168a76aac3209c3cb555f8c02238447288e3125a25cc4ea852d0a5e54246498dd517a955763b88b66aab70d1c1a58a94aab30bf48488dc4999b2d3c5a28b47199a2d42aabc89b04f155567a98278aaa73b2c4e955518a3e553e03082d4aa9b0e1c3cb41198232160409b802b174e4f92aa3cabf160e2d845ab8ad91636551ca04554995a61aa456b54c7878e2fea96ed2dd1e2d51060f392209c7b0d241b08a9082335104a6381190cf638f43b8931eaa8f30fc5094a2f869228baa25d44b16e954f615e820caa532dcc3708b7aaa472d5c3708b5ca80701cca0155218d6e39eaa81d3a316b953669df86db16dd531ea20811900561b5c149879317854d7e009935ea9771ff48df54b99cba2c325d1c0111745516e3b88b0c9cbb397458354418cea04628fecd330671474e3f391d2891b47f456f42139a862d7208cc0490232084c246934f1ece268e4d18b71169a201c9ec8b1c93473d9c9ae93d92279123608c87df091a4f4c914448d842604643ef80490e022e949e980cd8fbe1f749d78bd1019a1234009801113461fdc7f7421382321f7c22f8212a6bb200c4028b4aa27b4d745894d47900a2c5a109c1190fbe0124109877b0efa351c9e9913d236e47ec9498b7f146e154c5a78ab716921ab473d938b815a28ca949cb310fee2c928fdcaf50fee2ba26a3c6791a8d46de58587f715fd44f65a387f716c93cfe5b087f516c9084e0248b0916c62dac5bb8d470cf22b045ac86ad0efa2bcc73d8adb04261cfc0154213809204643ef93d3275e2f4410980cd1e7d42fe1a48ada9a8f046491481190fbe4f4a5edc0bb06aa0cda08cc0d117b6046438f938a97b742fc08c49839f02271a08cc11901a219f4024865123f6260c9e28b6316ee2d645b88b6b0d521b6c8db89990e6e0b142c0857d09962fb44c089c9252638541c183c5262e113c0ac8496930701240688119161219445b891fb163a44f49a79441169a2d645b586a916c61b6c5408a4113fe16042be80f9099639ac4bf898310da238c69788f113321cd439b85190ef61df45978af31a8e0bf425783ad08e22f6aa20cb1d0836516a89ecb77079a44f28fdd1fb28815266226844f1fdd510608c8b5901a22dc45bb86b7161219f4024858101f21df45799295163a510456d83ff07064e2ca1b844f02b208c2a20c11916b203445b88b770d6e2c245b18601150e548c4e3529585fa0f348df841b25293c3616586e51e19509e5b0940996362bc46e28abea78b203c660411982324f1209cc139009d486e7618d2319a6486a9a7c80d08bd0466024934f02321f3422f5189848a46229ecc80f1d8d4e26569860115a94c6e0fa931aa69f47ec08c521d83aa50ea900cb1b078e2b628fdc5812716043c5d38e268e3f01cc038871ea323063c2fb518981f20eca735c6091cd5440626d8a0a9f770f1c800411981a23eec08c90bf8afa1a5401541198092046485f87dc97071e3499d80ad170542fe900938aa11b459c9c88d2288272f141438412a0ef27dc5388b5716022c548348aeaa03f05740b380f6947f4e243d187a720ca1adc1e68b1a90730044009908d12b904660688fbb1c7a0462246c44d089e402208cc04901a219f441c877b091a0462118c2e5092d04663e6938b0b02056408c810f00d6013c713825b280e0b9414a8231092d123641c844f0efa121c2468a3e9f771b440154a3fa3f628fa755c4db144d365e7558b6297a31c3c22687dc8ea72f4403543b59f762acc1ab8ae481a301243a9925701a201241da8db9203e1d4c6cb845700562ea436a501f81a201243a983b51b72365c22b901f00561b548bf80d6a03f2c745bb8b5916d61ab43288adb1736271c83b95489b2f4284716811517910ed60688b770ea62d645b18049076a205c2228d96876b03440248b7716c62d641da94b91b2d0ed606880490ea6115c22c8fef0e1a012422b84591fde407c024845708b23fbc3288bd10b0201bc08a83b50772013c82581d3262652041188322a0972ddc9d8913ca03f136c880475380921d4c7fbc80b2a793d9e3648d0a8ea703440248753102e2ddc5ac8b631ece365c2da80d1161201243a98b6316b22ddc40b877b1ece365c6dc877d15e63fdc5b586ad0cf22b0473d930315b53fde024881705c63e6e89f8e2d284d365e3008d969ecf19e40688b7716b21d4c024844f089a3fbc6dc82131cb22dac356844b15e62c245b18ac11cf62b6c79fcfef0a46012440b8e590e1a550c3b186d517c60a4c98980a700dd39ee17e83d32321396671694409b2f1f7473d870112de365c5b54d25902a34923a9c0d116122ddc58e83cd16c62d64024875319d6271c4718e589d5737145794e7b8ca21f7436c877d0c762bcc0f395489cb31df472c8af28ea7034458e8b7716122d8c0248b6b0e021df4579841b05fa1d4c4708e599b8a))) (q (q (ReplayFast.packedGroup 6 0x359c3d9565396da180c5ad5649ac922d92b25cad90cbe2b4a480d3e50b9617242e289012c9659363b885c52605592e22b964d24be592c08e83bcac9717242e5925f2c95594656b8ad91c2a2b72b26c7710ef22e04b26933d0b8a1df45c2878d1362320c5c092cf0c3a4b6ab26d64d0f9e1ebab26d64d0da1593e1079254ac9b172c2e484df0066468cb25d34100d903365d280ccac932d8456a8b0327fe2d4ab23c581021e38b47135645ac0a47cab21ccf71259590654386a71c4e1602b1fc10f174e1f3471354838d9a520aa15d42b076158f6157869eac772c5c5b28b03252a2bb293cd279162d430e3ef845f0ee24ebc9148bd1088a1f7438690c327d158e62128bd4aa231dc440b8bd1088a1f743869510876f0edc5f187b4ac6f203c22f56359b724fa69f48fc4a683004c12f9341077558ce56a83d316c950e624d9439093d3d566eb8f54a73744f49cd563180661ecab17d25f077958b65ad8add1c662b0ab15cb7716122c7494a8af2ac532dcc32f8b5a84570b9424b822b052d28be5ac8b7715822c245798a2f15b50b6e1f782db092d589e5b58b590d5a2ddab12cb5b26925062b11c3dd200158865798b7715b656ec9d890d6ac3f07f4327561d82f611dab0cd6192335586e25e95c0a2e34d248b8561982760662b0bc38b2a3131c619a8c7125195186a308b02a037406c39a561591c63372a99c5ef2a6535466a887c0ac272c7c2138af4ac231e9c35b9348ac1f2b4c5938aeb14f62a72b06cb3315be2bdc53d8aa8ac17074c38e40f581ea00dab04d563105613247038036ac0f2dd45628ddf16b9581612e86cb0d3d57d65bd95f515e93dfe7bf8b5cabeb2c7c21395f4ac07180c36e95feab7309641e051dda3ba56e2b00c6dd0d52180caffc68b29521f0aafec81f18ed57ee56982f515d53eb67d68b50a91b209cab352a1a5424d22a3cd47907760f0c146948cab2720ac70395632b2557e6aef8aa6abef182434655f5845a2dec5ad8b73163e2b0c2f48b6cabe708b45b28b7b163e2bd456e8ac32a5256ec17a95f183ce34d2950d2a1162d3abe17a8eaeabdf2b8c3f88af0abdb091416155eb832217fa6fbcdf70f894e3e1318de2a66b2c543f393348c8b3a143228427271d57a676194ed1a46349c8b394871321579e14981d8805f00bc56f55e596022c0c5868b071e822c2aaf1c2db2a6533f64698cfca8fb2dbca3e8adeabc31f8c4b4559dab3a2ca2aefca9f15463d0454e55dda8ee48c421395dcab33566458b55dd9e822c52aedc14908ed52ae08d94aaabb32bdc9f58aec911f0bd41a3888ea2e34cf48b88b56995b32b49ad55d796ea1adc5ae544196ca2dec5618af516b654a49eb9440a3b72b5456f8add23b62b4aaeac04d0dad35366a68cbea6332d945618af503ce4c62ae9c9fb147229e45de55d193ee28c45388bbcab9f00d4abe82411c0a06c491b83baab9b0b840fd8240ab97079c55855c996162c7c5618dc515e9360e6c183c099f72d9456e8b1f158633ec57a55c78d5a2b5aae1d5c32b8b51dc3e255c39be202c2ae0c5290991509ea138b06a8372be45578b0100f22b826ecd41b1bb226a43e455bf9a260bc2807d3bf2b4e27544eb8d2f133a403c58b95bf16bd4e0e9c18d02ab7f2d8455d95bd8d52377aaddc347069e2aaaadccac715de2b8c578907115595526aa48ad899bb0d1c66e55b795d62bbc3548af0ab6b118c1dd55a7ab4e51dcad38df10c89076e14881daab673544a4b55b1852a105a69acd350f85223e44787a6ab5f0bd431455ad87d6274a8b8cb53162a2ae45ad8b550cb60b4436d9170ab570c0442155a996a62d5c5ae8ab90cb64cd2ad3d3bf0f91037613295a701ba1c0c009811b22fe0f02ad3c70504c603723a9c95f00264d043a955a5871619ec1784269a2fe013c08a82689d93109c76454a5895e5292319c2f5068e18ccaab55a385ea226a165c2cb0e6d2f2622c875292bf257c08e8bc88ea7046ca3785cb0ea556863e287c108321b64746555785ea109c1a39556ab3f2144675559da6a22c9a9f5d3eb15e9566e33a88270a4e1e5c8b9913aab334a8458a4eb185fa3ac2acbc243047e0ac410655958a9218f24b6c6531bbe25b469b4e078722381a319c633213d559e33b9566872f1e5c3bb8396ab2700dc89d5591805e1e5aac7c9d31d6956361c990da9deb07b40f58ef4ab1700d433d8e910ba205a40af8cbcaaa7554ca285589868e0d74548556daada2ccaac3c981112d56160c485f889e714042798738ab07149c71a55818d76071c5fe48618de621821d1c6ab07454cb63dc932c8bd31aa42f4524d802a4932abfc81d18d551c63fe9470a9b71f9ca6d535b8cb64d6aa6cc72729b14ad619a80c301824ad2a74c7e529d1535e3f994d69e5f456c79748618fca2182821c081208528ae32e8a2a977f1ee45df50238fea408aab2c66314cd3e363fb8f8ca2c701fc8b15337a10a4cda9b3c22d26cd49369268122a45b1f949164a0f8f72283a4e2d15b13893c363298f0c9943194c650542f80fe50baa43c35b290d184e3f38612a5c3110497054598fce5162893c7e7224d452e34c914aa28b1f9c8a251df8fce477a5e0c2651781012e32a804a83770c240dd51d78be2475a9a9c44126a5079632b81e4a55f182495751e7905a479a658c2f71961257e38c895ea9b3189ca6c524985ee) (ReplayFast.packedGroup 6 0x131e5d28b71098e2d5a5d2ce5519362b024d5c3cd1f0d257e0108daa8f9f126424f925f07fe0a5409e84148b970f7cae845c9878e23722e2c52f0eda0d4cb1c92b487331df457441db858a57b208cc6732c3d03465a48b4515a23c5c55b40cd8f663d543d74087810e34940438ff70ee2046438080d10732076c0664399810e046406887df1fee1dc49d782e3089a3e6a068c119174a0e6406880870e02591c3bd927d1f8a1dc42a98fee873303442c0811912be01c498b40d18b9617242e287711df2021c3b880d102321c043e7839901564c4a1ccce2d009e0b743af42018eaa58f20edc5cb0b92021c7fb87712c6904660438ff70ee2076c9d789ab040215f40438ff702320e624d5c1db1e964f942e585c9010e3fdc3b893af24be468c9a0806d27d226824d1cb450fee2d6a08cc779023108060438ff70ee24ebc861951083b7021c7fb877101a208044d181da845f49143c641dba7ca1dc40ed82010afa137c28480870a4603449b791f30efa45fc0e9832324aa1324117948083b708043b8808701a23fdc0ed89a3873215f23e6c8e100d10e6640b8d8d09be148c653875d05d21b520edc2010efa1dc40438ff701a215f426f85090ef2148c3bd8a37099200d497a839915b6589c57982f503b50e665c292450f1a26c464188d525da190a12fc0350479034633580d08403172410093e309be468a100c5cb0b9217143b88ef90402172c2e4806d2cae4f92100c5cb0b9217143b88ef9010e1c3c7a58ff70ee208043bc881705c61134068875f0daa2ea49f742018ee2171451b92a300da3d2c9f780870e1e172c2e485c51fee1dc422b9341022a097cad884171b3651e401582dd040207d43b08399098a466a3a9c37f006a5732321d5fb2c4916d652a8b7d14a11156170864283b7588458e40878ee2076c04385b50b024d3c22a87df272e17e40c58ccf262d115604385b50b0202640ed80870b6a1dc49a7858101f22e943a980ad08aa2f240ac877d0ef217e43e68b811032389c353963b2c5620e699d89b1190648ec878445593462e8c7f78013262e005ca70865f0ef2111422a940f17be42323a9c1db010e16d42c0934f174a268c3b8883900d605643bc85f7098a021c2da934f03b62f242c081590bf2206420785f70a2e1dc46dc8b8102c2482c2be877d20b242645c280f70f1a0e644d889b71906311c46a899d2c921d4c36c8695277a0b1439d9633282d20e67618c1317463fbc80480130ef620e4013801713561de4693940f0c02155c5e78e33229e26dc4ad923918f2348a4d1c0710e3247e4a08408783b61dc404389a32451021e3b88f81010d43c683b8b5a9c93069ca7540878ef61dc40434a2f806a44ea263c663157d021e51b80a103b6131c7248086823f2d6c8018ac2810f1dc48b881db010e01ac3be811f1792131c3bc87710ef628ba6dccb7116b22ddc35b93fc945f04645c080ab2c36013c01a8a2f260226c46418c472c921d4c36c93011362235484c8db928322b4a6dcd301136e25cc4d88c831d324264300946b0c4240049b683d327951d4e73386a724762b4c580964116b5021e3bd80870ef602ac0278771023e131c3bc8b8103b61d4c08c92ea8ea7257c3a990f0823f131c0ed845f0b0258fc263858103b6047c0559194823f013ca41811e898f4c4c3b881db0ef24fdc6dc8b810b9617242e280ab009e131c975d61b004e00d4009877d145e50049808e990d4e26c46418c472c9248ec5698b0119622d6a263c0ab009e1dc40ed877927ee36e42e585c90b8a00ac263867d0d4e0a4c14792eb27fb2dc456d8b0916b22ddc5b193fd1b414bae5c092db14764bac00981f5247608e45e7834514a536e62e485c512be1d4c51d8db8a7ef1dc42e28a3703b61de42e585c90b8a02ac5d387af00561f4cb0d93f7004d58de5ad8c9516c928be5178b70a8332c045ad83d3283158b61cd823aa82301c44af811ea6271dc42e28a36a59b4d645c28adaa3f3013436b9410a14f4eac8fc8a8e83b71dc40ed87df2caa429c914857d0bea148426f41db83b616d42c0934f0afa1b4426f802b00e6148428485f50bee132440c813501de06520edc1db27c937ee1c78dfa83b7076c90cc7711f0302b48b8490188ae035a0edc9010ee2076c5b58b7116b2180c354921916ee1de45c08b630db615f42658bed1f0225fa90cc77116b22b6c5b58b710d52180c54089ff0b0258dc2be811509be0edc01984ed0ef61df41dd8b2f0ef22bcc9ac841917022d8c17a861d0db6258c6d88baf095e4ad28b8c77b146d38d628b834d20f9076e480857d20161dc49b791f309be096403a877b0a121df43bc8b8124321b4401581db1c6a28da0edd33d109e58b49809313136206e40ed8c830c460eec2229170a4331dc42be936f09be1de45c0884f0efa1dec27691f304b258dc0198b8507761ed43c684190d4e26c44db89af190625cc5d7861d259a2d545ab89f714e228c4afd8aeb16a62c5490c86db294958ce5b98ad907a62c1a4c3d633160524764c383bc920359347a5877112022d6456d8b6b16e21aa430185c5165e2d3452089ff0ac24a8cb2c8b0905ee1de45c08b630c3a3f3c36d8db112c6320c297852d096225ec4cc8e6b2bee3b6448e84d6acb32d642e585c9234604544d0804f26820f14019829116ee45e45c09462acaf45fc9a056558f5e)) (q (ReplayFast.packedGroup 6 0x183c49654fd9f8a4a1c2e78fef002600444ae865522ce1faca7e878d2c430d341ac961f9d8602b48a754fd9fde004c00891670fd6165c4d78c231be2397c4c8894f196a1f14a7e8d2299f71dd45a7832519f53c662568550993700d47298395193533eeb0185d525f62ddc056877319f600d433d8e53072a20d464dd61900e601c489d875b1f82326c1214cfb95ea2b7417a8b1f068e2b0c67d88d31e3133ee5bd8baf0ee633eab01cb310aaa2a9a25dc4bb0aa157b656e87f515b101de7028077047157360578c80ab6b44ec74885f4ab631444264506f90be41bc21182f505fe0ce40f1907aab4f134c376868aaaab20ac7034c4b98961e32a88c77d15cd53ae53480871511524e2ce859915ee021c5734a63a0a6298aa3cc3c51aa151ce12583aaa8bf2dec2cd8b409d073a0c5bd5435964a2cc42c48b22a84b308c672542393aa238c777541f8b122d0c9fe8df6a833492c5898ae916a22d3c2138df6a31f2b8c8c78af4a1cf0f041dd816321cd3e9620c83bb13533e9473889a8a8232be43f38b0aa81f3a1457a4e6f9cde2deaa05cb3716821ab459d540194962c8a9fecae7084e2c429fbce711d293c0617a83c71e014fa65bd95290f814f8e3bd8b30a1af32c4a1290d6a6eb16cc29085f4a6df1e8c3d384e50252490a796ccb5084e58544ea4f019ede335a6dccdd913aa276c69788531e5a39c46dc8f0115a6362456c4f2d960e2c044d68b029e033cb46ec89db10a6275446b90991ce236e47808b151b122c6a6aecd5d15d14d3e6ed89a90f8535765638a9115c63574570534b95a22c4c574842719b93cb65548a9f153a2a8c5498e711b113c061ae8f2c9c973c0472546b990062e322f0c6b90bc14d0657b8b6703ce01a2989c1c50cc21adc829522385ea488a97acd9f247509d65fe873700ce09d4108907a896f16e425b52f18c2224b2976ceb910dd4bae1ee9554a54b3dfca81428582d217320ecc241047e0b940ec422b806a0e3c8fc82eb254a55f4689818725d60a4c1428291203e08aa975c035015a0bac1c792a52afa07e40ec4ccf85d63f022e8c38f006a333c12045cd8b9a021c2e84bb996e22d8c5dc8b6a8093021c02451f983fa0b7c12051f3ab3a2cca8d1c1d103ee08fa8b8cc83235a06fc6b78c470c06369467594d3061e0f9449690fb90c63ae47a750c385da0abc15983baa07720743d7500b871600ba7eed181015e0a4c0274e35833a0a7413a81f121f60b4a613c35d084e3d6c460c8e304f11c8657e8a87159d117e5708a87158d0b3e5848cb115b5028e0518087059e2dec5b68af516e64cf45ad96290dba0f2c58f8f8b0e422d3c22f8aa706b2454a390c5dd0ab241f4553834d015a2b7222fc193015a17dc71a8adc8797109c6139390859f028c04385810afa0b3c660900b07962d2c2ac855315462cb426f877f0a121c821e5c0a30afa117c2c082cf1982402c265808709be4f948f98509261a0a4c3538ba90832121c8c0905926960f2c5a4855316561dfc390c551009203ac26443cb8dba580caff92db0efe4b3a167c08709be4f9409b807300ea00cc1db95b48147021c051928b059e2de45b887ef0fe22d346608b1c859f021c051928b210a33040a2d35726a903ee0a381450669028e07d82cf16ee33045b5808716f2165c57984670ac22d341e58b710dba2d6468b89d310da2fc46b289d7133a275469786a917022d8ca428ed90e6a32844d6935b04da0b4c28c84a301450f2e5ac8b6b010e2de45b885971a2e274c7c58651174a1dfc5b5808716f22dc436e886d1aca132c4438e5b0ba21c84287864f03f2507c03742cf8b2e021c1678b7b16da2dcc5ad96291f150b3e07d8fdd07962e042cb8087059e2dd457893bf2186363a167cb810b2e021c167903b22e10b3e16793bf17024b3c2cb8f8b15de2d7c62b8abd23460c241c188c0a347524c56b4fdd81f633064128cc087970f2c7ee50c386b20d34551908d815a2b627eecb4b0aa63f725bfc24f0d210f2e1e5865f0efe2dfa1e5c59707960b3a460c597010e4f8c95192d70e3a0a4c6268ad31f162b5a1e5c77f28160f2c1a6938b146d0f2e3c689af1846345ca3942cf810e2bdc5b78b5d22a64da41ac80ad155103ee8468597010e15845c090c313fe29045408b6b16f22bcc5b88961163a2d645b186db0d52569c9c19221290a580c4e989d703da0b3c27b84a311da21b44ce8bf10e6a138426b89211182212c023907901f60f2c6ee50c3a11a2e042cb8087234647e486151a396ea2c6c57893bf234547e60439435010e20dcb1893e2a3df47bc4e251a386a6363a8b8cb5916ba3dfc9db8d8ea11b4f8c043908d0b6216cc2db91a316e22dcc596855715464a8c0509170a34742342cb8087218616dc2d980871e964a8c8d1917180661c743da828905260eec8bc93749f17180c3548f8b1a2d43c66118cb4a11b021c41b908d2c622dca846c597010e4234861cb7b16ee2db457a8b1f1a2e58a4978508d810e20dcb18500986a22a92521c6cb14861d7a7fbc28f052a12727e3c1092851050e0a181271f8d3e6e28b8b949f0f1acc35a88629323004400989909f032ac41b68a949eab410c5ca4ef980620b4c46689289c4f4a4c5974db9a8be4c3a6d5c109033e0ec26cdc817284534960f38224999f55f464dc1b104192f7e572834d15992f26578834d15b1) (q (ReplayFast.packedGroup 6 0x2074ac842758ca6560435d8274ac570f041dd816308c5588e370914688b3116422b8010ac431f942cd8d4e814b0294035561fa0b258ba950c3dd25414fa69f48b64a1b31f7c86c822cabd32d9c5908af7158a371458655bf8276065aa7ec265078153b637b84330f85270e41689c29e63182c7985459889e11340084905839e2414a03540996ee2de458e945916110b0e55185571659080e008820304c21c54161538182b617da905d20b166d4dae5998d5116614d7e8ad89f6a57f05a48cd52ab83f206da943c4430775485e389871500210ae690b82b924c3110c0084235846a1282905c65f16791d6e36e8b708eab0e0c05783ff257d06160c2877f1dd50616293877f16662de40c287550cda1bfc3b08e2d0aae02ac55447558eb61d54173920b009e063c554877f176d482e17386ff24c201cc34e920b09b9498617080110dfe1a7428585f6830b2de493082e705c2013c0c280110efe149459985570bfe063c5544185a4c219b437f81850a4e1d7293ec77f166506167168757030a17fa930c66d0dfe37a2385d25f08861272384c70b0e120042923c5a3168148965638aab1d32079c6e55173904a30b424d5167988e198c5cb884b1776265436091590df21e8c8a7c4e7172944ce0438b22a0e72c0c58b8aed19e62a7a823c6611585097e12f962ca01f0a0c1774fef902a16ec3ee4fe798462ebc72f85471ddd1cce01a873297af36745eb89a49f8b0084011806914310ab63e082ad0f8931761c78c5c9d872bdc8a38ae49caf0e1cab54e0195e22bac3298aec8f2b2a8c7298abe8f1f1cac397847c8a531dc4036852900e64c5c3ca45298c4e02bc02780ad0a52380419193f9052600dc3d8878f22753806313852922e61e4c89d4795815e013c05380ad00da01ac97b803703a60c8c1c393a90c4e1ecc3da8f510f2a1a9c3668e972b523b0c8078e011cad3b0e9b58b749caf189c6ec93bf13aa275ca0d88e3133a502432987349c6301d42314d2396a21554554406f8aaa2a82036c33100da1e447ee406d87f21eca035c06f00da01ac0084d1387f249848c54c279846243c8664c138ff61adc6fc4ba38cc652f251dc6b507c61e924d2c35703ce29ca27ec84d0dea13f431f49a18eda1da432e8d370f7e2eca4c8c9af175e079c1ab89b712e6197431d876b066e0ccc0a8860b0c7e3c2c45a80bb018204cc41e90471ee125760df8eb91259251672b87ae92830d7c13c4905850608f22a7c7f70a9d1cce2938679099100b617586791bd5009e458896f043e1ccc503401d83ce1f0c69a89d50ed6251200bc6750ee6326a009c2f5184d004600b8777002e004c0088771250d004e016914f13224d7cac6801680230044009801722ce00b48a7801d071a0e5476194ed12ba005c91287731a4d00766919167005a453c4c8935f002e26840098011004e304c3b980f7015a007409d89a503322084a468ccb2bd100b64c8935f0022004c00b877524fa00b40138555129e3f1200ec01300222504482801d015a3b0c4d3c427068e0bd497549918e4e264400b8013002200b401387730f261dc4ae0957f1fcd264639380170ee6264469187711fce207c63549918026004400b895d0ee6349c3938467132253b43bb877122ce4a1c3f890729323004c00880270cf656fa4a7c67511b5173e8d982952271005e00980110b9e005c7f7894f0fd21fd44008803250e26947e28d2312b730b48d9494f9fde264400980110b9e005c4d0894f27021dfc2cb8d270ef6491c943494f9fde26440098011134249f42ab914f015a3b0c4a7878d134e26c4a768c8311aa2e8a4a7c95b22ce348c7f7927d0aae453c0098011147626444d082f501564004b1183c5078e26944a791b30f6a118c5d38e3092b7348c7f7927d0aae453c0098011132226844ad837f06ea53b4761878d1362320c4ae81c520061e046934ba39ac625724adcfef24fa155c8a78013002228ec4c885cf002e26840138c131a2603dc1a1816f031e02b420c8ec30f1a26ec4298477251a11ec1e289a5058a0b444ad87b504722e9c14986d293232644691835f06d6587a4c8c013002226444ad89a70f0658848b349a7802600440138c1324fa28ec2ab8c79229d26461a280130022009c609836d06ae453c4d380f70f06064c51d45cf9fde173c3bf96388b9f2e8c7f78013002201244c88a3b27021dec2e749919a4e2684009801109ba44cc8a7855724fa4e043c186790b2e4aac8b3895d29da3a1cb1581e70f1a363c6c389b10db22644641869d24371a9c91d51339a4e13740098011015a3b0ca7e84c30cf22574a768363038a400c4b58bcf185e26dcb1e87df27a617fc2e981932266348c90d831307ba495c4d254fd815a3b0c4d0801300224e043c185972556459cb15834d0156363c36c86eb1cee26425d1cfef0026004401680270992149c51d93810efe349c3c1877b29f926864d08d27174658ec7f74ba39342349c00980112c7e005c3298ba2ac7f1dd40098011005a009c32889a11a4e257432b895b0eee391426485271f8a49f464d8555229d268600980112c7e1dcc4d0563f8022004c3bf9639002e197c5d1563d8f1a58ee32a8ba2ac73004c008802d004e28ec293866b09915536ab1882b2a9a4162b1ac04d04ba48aa71fc8231c7d58ae3f68d23002600443f487e126be330c4d256258a5a) (ReplayFast.packedGroup 6 0x1b456c8c6b103a1f7c2418773209a2d849df89d513a6367c43680330f6a1a9c65b868b157e132cac5857c81d73b54635881d0fbe57f4036881b010e4a8c08a811b20b206643b980eb0eee32f4ad486a923ba11842138da1194a5252075c06d2546416407580ed18d6207408d95fd022a06643bb877523353b5663587df00da021c56f8b5d0d762b1483894d91da959765558f9315ad596e15e820a803b189c5658aab15be3ef4213801ca6270d6c4de83dd2626271a7b1c4311ec551eea3d8b64acb3566458f5457a8ae2d92afcd5f915511c6638b87190021595e08683c2aab72d145a486a9169554dea9b955b159559562cd8df0a4b3134c92c564d955e2ac45628ab70fe60732b24c2f71185591e20d87aaac832b942958ae6ac7f2ccc2958b42aadb4b3c4964e4b93522bec5928a972ada2b345878ae51c9632d2ad7ceb910c54c8e03980710e4936b6588842115f9206e991881b1b5a1ecaa0fcd5d15ed3efe7df8ad2a833113c24e5373961a0bdc56f536b8ee656bc56a532f88624dca991c81b0f5d4bd659485a316713b9e7738b3685630afc158875e8bd31fc42f44d1387f20f0404c81371a253b2633086a91a36266c637808920e22b6c76485e8a4df064c41684a09ff30b8c226849e9bcf379c7fc8ab6a16f2af43568ab89bcf2aac1b28e9b1d320d149378de7104a20b440c8ac3157e2b143c0906d95763d0455c4de7951a064c55592a725ea127c24d82c5051a0bbc85b906d078a4bd455f81ad155e0fcc3c08ac315764e3c32c86e11bce2af297ac44b087e2b140d68aaea54f2a34947c19322b949be5558365151a3a6c0c98e99068a1f7c3be8ac50fc21fa45618abf24de4a3c00885251c854a3e0c9844922e549be17192a6a0db1df45624e9f8b463ad273dc77916c538c641287b69af7143426e4cfb903a102a63fcacd1d3e16740438ade97b31fc46bb4b9d8ee22dd25c2c59b1a2d267e2df85c10021237e1bf928e90a3209cac8474190d61cfe46280848d2f1c0c38280108d2b3fcc3d144f18ca61b8c278873488ff180430381f087ef1c9cb038ac509ea19845ca421780e638c20b1c34911bd057671686c90d4e1b6438286970e061bfc3a087450e861a54380801102c605741fb82170e7e2dec5ad8b6510a211fc56e8af516ca2d6c0ae816b083212841a288df1586267c1c88b76933f10645ad8b652476258c61187c3090a49ba46fc2f5196e237c5e548518c022bd45bd83c108ba2c2c63f8ac30cae34dc4b984a1070e23944d28b768e7f1c0437f86c91c5a1a54382870300220fdc10b815d02d6058c3a187450e821a5c36c86a708321cfc5ae8b6715ee18044288345133e117458682fd170a31fc562865717b12e16586845d15ee2d9c5ae841915be39ec5628391170a12141024b85a6d62a1a4cfc6c90e0a1a5c37f87010e0600440b18e2d0d2a0fdc1e04851894211fa39fc7010dfe1b2471686950e0a1c0c00883f7042e058c34b873f08fe05740b581630e8a1d0436c86a70832110c2508345015e42645c28851138e270446b88e3184623ac3e58bef133e180444d8585173a0e4456d8cfb167d2e765ce8bcb15562ad467dc56f1889267e1a28aeb16b22f2c1c88ab890a31a9c4288ad3150e1f948958b4490a30d143a186d90d4e214467d839115b6267c5434cfb8db21a9c6bd865719f535ee3538aab150e1f948958ab699f7180467d946b07a626fa67dc96f12ee23544738bcb17392e161a28b0115c22b244288b09072241b45579223196d21463f0865510a1267e4e192c88f570bf48488e948e7f05740b581630e8a1d0436c841916a611fc22184a116060d1439f87ab18fe0e1c55d8b630cc61f84428cd7b17dd1eae58186a715aa2a1c3f2912b168d1cfe1a289c71382235c6118bef16c60e1c1c88ad514362aea23fc3c108b9085e20c86a70db21cfc3a284490f56214410b8b6708fe2d72428c45308921b64353841915f22c343f380af0f862b244e98c4717cd11fe30084190d4e1b6439f874508921eac10b8b210eee45845bc91bf0caa271c6cf8d2f18de2ff431d878d265e06e40ee847e842f1d04224815d02d61d0c36c86a7083202bc10b85fd2495085e3e18851042d1eae5ad8b650eee180458f8b7b22c22ddc3e1865513aa367c6978c6f17fa18ec044878d03720774561847f868a08ea1fbc15d02d61d0439f86d90d4e10641e2932322560fdc22484532496103c3bb847f0f4a2dec5bb8b5b16ca1f0c97a89d488ff270461187c30803267c5bc43f7878a2e141fb87ab08fe1e5a1fbc3f7080211725c2c3c5083208145c283ff24be4dac3d28b7b16822ddc5a78b5b16ca2bd456e859b069a33ea9b5c9c7138231bc61187c326d6540a5c2c205078a106422e83f7170a1e944e389c118de308c3e18b5d26d72de45b3865526fd2e161028b7b16822ddc5a78b5b16ca166c5c28cfb8caa363a3d5d24b08321dd474b941919f6507c52f87ab26d62d7456f8b6715ee271c30082f5212533ee67d8af4ac7b1a7c28686a2ac7713743524eaf9d5e32d2b1cc16b002158b67a68c8f2c5943be22890eeac5b0b44330821e8d7719ecb168adf0d761dd43bb95911036207cb1c87732c7600d4b0c80732c3558ee33d962d15be1dd459986bb1a4558e6017962d8cf60e2c3cb8775103a206c3b9877716ce14a607485288d77))))) (q (q (q (ReplayFast.packedGroup 6 0x489e17e8843107e21bc95894729b731ee46dc4275808a09d2195c7ed065520e691388389a9b1f946a648c1868e2302725c7b91c95326eac68c9a8b8b14b42e240278ca6009a911c355244531c617a8c70ab4f1ee4a4b48818ed62202278c60109e1005ea46801692db18044b64da78fca369a780c3471e0156963c38a0ea7ef0c949fb4c2585fa30925ebc65d17ad436686c9160ab371824ad34c378fe630da100c2b5040156063299580ab2f1dccacd4ecd8dfe39da388c7110d3905163c381448247021c76640a7a42203aa035c0a700d50446088806a822f045c03540d581aa01aa04ec09d00d50286050806a813f027c035411d823a01aa04cc09900d5022e045806a802b00540914121802a048206cc01501b1036e00a80daa8bf05bc2fb5451971e1e3432e8abe972300d45c853e9967a2d043f18b42a6f7517c9f4413d8f8251449bd4135827a04d4a7e556f83b22a8a282c5050bf1551eb098b7aa90f329456354578a161372727ce4f152a2ac41aa8ae2a47f168c5728427161d435e250923f093537f65b295c91a66515a164cf89059237f2089c11300d536f6a238dbd135235d44ea90d711c64eca1e1c6a70d320f0c1e08419078a37da3ecc0871b0653f43ec5291832617da627cc4f15b22dc45e392911695313e5b882f705ea2c1c5788c77104a2d2c3c18c4ea4eb15e481384d88f2b1df494544838a6e17542cc8795090548fe1599274a29b1dc41165063810e2dd453e8a3d13fa269cabf8b7290130f149684795810e2cf2114c5892c4107667b988090ee602ac1c98b57015a2b645b0860101be29f44fe832505ea418c62388d5125a3d1455f87952aaa19ec3ba87df103e2d2c5968b731c4a14b42978fab229a0764a8e886283b300d456c8a3d13fa210c0cd831903b2565ca9e96330452573a8a6c1b92afa4236172804e9e8b180432b8f44a0c7423459e8773015a2b6417a808716ae2dd45b080df11c225bc83187df0f2a079c1a486572299418e4e9832510120e4c3b9908d167a2d5c0438b7516c2037c53e8a3d0612418c55f87952aaa00d433d877504d2207c5a58483265a2cb45b989b5288e106436c95a1271e08340ec506393a625bc47088b103ce0d2432b900503ca13f48699062a11b20241c984670ee62d8406f8a3d0eee2bc484682f5290e1dc45ba95470f2a1e5c3ba834916ae19445968601038a14ac3b7892d2a6e30bc91f9552aa8f2d5c404881f16e620ac5a58589211a1dcc5b0877715e2521c3b88b7505ea119c53e8a3d13fa1804aa38abf0692195c0e28ca307c60f94aa98c8311aa24b486891312b5d554e32b81e7116223844b789d3043e434c0f284fd285d551e3b98b610c02202440f8b7310562d2c2c483930eee2bc484694870ee22dd42cd82f5061219ec3ba8b2d0a563484496889b1d6210644e989432972573c24a90cca00b079c1a486572009521e3b98b6110120e4c3ef8b570c0242343cb86510eee2bc406f87950692079c17a87710eea2dd4596852b125a23844b7914d86661eec503488f8a86324a408c103177920267b99487167a0c948a68e530fbe00d44048b1b0ee62d845ab86011022223c56c8775165a1dc45ba92311a42168c17e91df2b6652e43538e4d078a45ec97b820d2b49223e4088809229a394c3ef8b1b07ba223aa43c809163629f451e89fd010e521a408d14d1ca6202458d8a7d147a27f4408948796ea02b44d38ad89023021c4088b3d0b122d2a8a6c771290d2306460914ca90f27f451e8a7d1636202455f877715e22dd49188b571f064232618c601222634844ea82ff0602238c69783391862324a7c1c34f05ea55ba404cf8316e642343bb8b5706122c6c3b98b6101be2bc44048e530f2a551c32b894516d2521c5ce480996362bc41a382f50ee62d8429b8b570c021f7c404881d16ea48c42418d21167a52841e28033062a2c1c4698fe72aa5597e2a08df6ac0744c467b55dd80ba017c37c54a1a94203aaab7c1c512f933f617a81c5113233f2a9bc2f5038a3e82651cca3062525f613c83dd12f9524e3ba93f98aaa2cb2882c71d25453ebe7d78b46882f09a433b8827082e1e5a7d7cfaf16a109a633d8269082f0e541c5910484d309a40758417010e1e5c9fc8834a3bb03ac8ee53f9a5461c7404c905900d60b9401a8cbd839e090a2f8c5552bf1105e3cb808701d609a43aa883484d3105c3cb877727ca17c49fc92f704d117c63ba92a3013641649e3857d0be232f2950d5dd254237da9e3c4df0a0600d4ab74417a7ca45fca4980eb0da200ac951954d027e41649e38417072a3f561468fd4a9270f14043877301d64cf4666933329261e944e08c230eea4cf48f996032a6e2d72b01c7a5138e27046cf8c232a6e2dd4ac5cda116cd54de2ce904ca92703ac3b991dd96b603ac0438b7b266647743ba92eea3bb2dcc5b286531f162db27eccfd90c493b8654d834b15d13b56b018b4e9aeb54dc5488ac706ba2b8a652cacb084e2b7a190cae929262b920cccb6f15be2dd45ae8d75158903b609f829106421032075d3e52bfa03ac58c8c6b103a2c4c40d8b1b010e2c843ba8b0f19be27546cf8b150d52368477040eb8eea03ac5aa8c6b103a2d240438b6f10362da43ef8b2b0b3a1dcc967904d16be27543298d9f0c3a1a9c96540eb80da44143ba80eb10362d5c301808716ea) (ReplayFast.packedGroup 6 0xb1e2ab96ac831b0174b5a968b1c9a149c409969321961fe43cc8781281e0d4ca7896a7236a2eec44986a72d0a060423d928d058a0b1cae38761216e0e24ac1864b1f8103ee72696bb02821c24409969321961fe43c086450f32503c1a9805913b6214ca7896a7236a2eec449885f114a275463793910ca2238cb5a968b0c4e1a9c2938761058a4e8423d8e8f08ea063407d96ab078a471c17f81dd03e248f4107801105ba430ab5dc8132d26432c3fc87810c8a1e64a07835300b2276c42994f12d4e46d45dd88932d6a1dfcb4385572d0a060494696b9815a571ab54c2d508f50166b4987810c8a432c3fc96a718ce016402880532d010166b4987810c8a432c3fc8c672d4e5aa4b4987810c8a2fbc8658799281e204c02c82ab1182571c3bf96870aae5ace0569684ad535a046e996acad275accb549692a4ff170493f56b78886046c1de56b58aa65ab2b59d6ad2d63154cb4556af8ef239bab56c77f2d0d5aae58286ad16015aa63358e4cad4f1b043598b54ad4b143c284857cad4719b40ff864ea913205ca4456a18ebe38e4392569f96a61ab45af569d8eea5a1ab4dcd3310a94cd63b99334ad330e1c86d5335a49e3934722803710521a9c3ba86750a4e253cac985110eb9459632891652489493e3c38777266a0e549275335a16e1e64b138b53281e4cd40f38393071a571cb4a9697962a1e64a078a7113ee28c432288c0ad2b1dc473753358f32589c927ce4d0f321dcc3bb87711cde493c413948d2b1a1e5c3289334a49f1dd4b438e4d0ee61dc410987991cde1ddcb4587e5136a27544ed88e31a5e214c9278e45002d493eb438799281e2d4c53889f714622d547268e85216e079c86d8c73162a191425884af213e493c19c8301107e030c4218b971f0e0b1c85856938d4e393488b818b105a17fcb48c5271c99445e4168709222e5a4293fc44f24fd5a46384801105c61d7a978c2ff25e15a3e3848760ad175a2c5a25681ad022d5436195d2ad031ad435695d09d0b3a14b40568d93461fdcb45c6ad16915a2635686c314f22ef45af568796561ab45935681ad0e42dcb4095c6ad0f2b0c7428add2d030d241b19680ad07111c22480109d0b02b474255c7ab8e2b4a742d683216e5a141aa836d1d0a1ddcb13568595421ab454e568395862a9c1b683552d03589cb3fc777281d550e41683ff093612640c89542acfb267c3ee4d2796ca1dd4314877715aa1a9c3dc8d2725ea4a8436b804d052a0a241e0928702420262693cb650c5229d44fc8a3528621b5c4d3829505122c5ca6f92870882349aa0cc18b283159ee963899eacf32abc5808c3b16122c2c57c9565015a2b22875c84d0dea43aab3bc673009159d65648c3b16122b8484c834d200159ce1a682f521a557c617a834d1c3155ae2138940aabf16a421587c4a8b718046418c47125a3d3418787a4a823064c4168c5c86fb0df4ab553a1884a05c423d4c3b8ee630ea630c5ab18c1461637087f12be130ee3b88b0116062c348c2881b16161dd43bb8ae118761f94a088aff1c8a2abcac693a11592506e33a8e56a7430d240f393a126db01a4909cf4511c130ee3bb8ae10eea2bec8c2881b16162c344f68a5d143a30ec57f8827242619dc722948d0f2e2be4549838b00262b22909cb01155e1ddc3ba8afb230a484c4ea918518762bfc41387770eea2c345808b0326da598c731536d904e19d43cb83450a4e2b840f3865715f627b452e958d2c12395c9d084ad15924264aaf8068a4272c0c57081e70cae18046978c930a7e150c29d92131136436c1c3909898771ddc570877515f62c048c28b03161a1674a0d8aaf0cae079c9b68d2f1926155429d8543152630ec909536d961a46143ba877728362abc57d859d15c2206c585872716062c0450e89c713aa32e473190db068a0e1c564909926da3d147d59552a83719d42ea8afb193659ca909cb0315c2079c5868af91352398c1a791fca30b2c345818b0729722c2c8c28afd16061b843bb8c6b103a2bfc3ef80a71606506cb3a87751526155457d5185960652e45858b0d160e1b8458086532afe2bfc2cd92130fde1f0440f87771d8e27546978e072309484e5868b0329722c2cabf8aff15f2484c5818b070dc21ddc3ba941b15f6516cb39c555152559c609f8295009d30ee5868b010c02563458394b90ca61b84585881f18c61ddc7298ae1213230ec557545ba8b61dc4b38545ba8b62c0c3dc9672ace32c0c57c8b0d242659d457e967715fe206cb3889d51a5e2c1c5808de103ba1dd4b3b8395006a19ecb0d807505e159de58196771616207472956778f3252345858771297159d65818087015a59d47ea8ac916162c3457c89ed14ba28743bb89a715c13f56055839501d652845d380ed081a00ac7ea5675810e029c7229673a9722c2aaf8c35b05ea109caf856718b3604f2b37c5272cd559b60c9837b093d59ae33c8dc0acd31ecca8687ae86571b841954eeda61a3bb2b33c501054221aab32c77f16053dae17585270cf200b43b38c81138606442898f6b093a0b04008473980621ce2b31c59722d11cfe097873e977b45640258bbc9ba710ac6e956618dd2588621487c2ac270d7c35c8c491379484e233941124261fc440d8b06ab9f22ac0f855c99f621872ad9caeb0cbe2bc2ad7c14f02aa4cfa7daca871f6a527aa39c6db2bed)) (q (ReplayFast.packedGroup 6 0x37c02c86a70eea224c52fd6870aaa5a2a449c6750a4e1d9c3cb8237846e56d23a0c799190e1cfe39f8799032a39bc2ab88928e7f5a143cc8059031a432c3fc873f14be26ec4298e85032a39bc72686a70e825a2c2938815015a571c1ee85f50bfe267c0b7870f121b11f416287628e831e640ca91651cdd1cfe3cc81951cde522472686790f32065473783898a4e20546e082b1933e45a20cac18d21961fe43c3890d00b24b3c7268799032a26c44db89af188e25cc61182b10ca2012433c90eb281642dcaaf912527410ac6726873f2d16149c0ca89bb10a626bc61189b712e626c40c690cb0ff2243402c92cf0d4e1e6415890b71d0a49141c490eb274210ac0a48bef08f61b6488c438980b20ac492287991d0a393439f968b0a4e06544dd88531362311c0c690cb0ff21a9c1f087a70b1e04bca05847d058a1d8436c8d8f0b2e36342be42b1831a432c1c4836b05625a1239fc90d031a432c3fc8195135e308c19689b1188e5a9c545864529aa5a02322c42b1c350e26486818d21961fe40ca89af18460cb44db8973136221b402c92cf10265a9c1c4865516aa29c46a186b5223637c46bb842b0c8a217cb408f59117213e49828c728c8b39340c690cb2d4e204c48683890caa2d5435a8a3114e21fe40ca89af18460cb44d88c471be2535cb4585270b2e1e641f087a70b1e17dca058581266a530a1c4c20f121a063486587f9032a26bc611832d1376214c4db897300b24b3cb538e4d0e4e305c875864508560e24b409685008200e41f081770e811916486818d21961fe40ca89af18460cb44dd885310265a9c726872729e251748da8bbb2d02231c0a496a887130e24107873f2b8e063404f8644a3470f842c98c4a8e7f06544d78c23031a432c3fc89b712e60164967890d21d6305c19689bb10a626c46238c6f10265a9c726872707ba35f4abd894108565a0443580410e7d0e260ca89af184631bc0c690cb121a1e641bf8389281e1914ae38cd92791297e742822e856306348658799068a0d4c1af940f2b8e027e01a91a3013d06568d3878b00b2243432a8d4314e22d5432e92450ca21ee43c3818d0f3206544198d0125b61e0c35a87b9031a432c486805910265a9c72686a70f32503c3228cd901f6276c5dd8853118e0ac4b5082c521c65ae2158c18d2196393439386a705320b8415882d51f82438c1c495c6832b1e2c486865516aa016492286510f72063486587f91c9a1a9c3cc8527266a5a142ab968714be02bc3c1940f0c8a33644ed8853032a4c8c2de8761058a517c23d4195831a393429396850aae5a1c0ca95db002216e42fb55db9026243432a8a712d4e2d5435a818d219601646a1878b0c8a03ec5dd88c70f32503c66c89db10a6197492286510f721fe472687270d4e0a6417082d50ec211d474782bb078a439cb554a5fa66a5a142ab96870baa1e0c52f53359c9a17540568a5f21f70dfc05580a1009e07dc1738fc094bf06349a495c716aa1ad402c8d4314e228c486587f9121a4b3c40996a70f32503c32296972aae297c07d81eb21f5469e0c690cb18020dac1af96b92d0943163c195c2855718f41558638a18710acaed432d8dee588216ed1a70f4d063686195c70f320cb4b1382dd1c9a063448680592b1a1dc43ba87772d0a39bc7229687281e42dc74280bb03ce01a447088e31e8a275410987c0a1871e6419696272d32393216ec799218639bc726832d2c4e0634233890d0e4e4314b4593350eee1ab4361940f1c8a28e485b8e8505ba533617a81c51e8a554a862c799065a589c8618e6f0b3a5a72861c799065a321e3b89626865b0164486832d0caa393492282eb0ca2321c8618d010ba255f40568035071e01d40388e050482322c7d390c50141430eb4687832d0d0cb6b4696870f3259ec7378c872d160cb460085592d0a02b4ae3834d21850cb6b3d87991cde321cb45818d08ce243402c92cf10265a9c4d889b7135e311c4b98c23182e2a2cb448b5514e21ad46f88cf92236340c2d082a91eb2212c76e8917190a5334196892cad13321cb4587992cf639bc0c6890d1516311cb46968700b2204c2ac9685015a571c71296891c3a430ab46cc872d6159ee6439489ad1645963bd85532d0d321e72686a72912149cb3d86a71c9a0164416852722ca06343cc91eb1d0a1e344d78c232912165c73787c10db2321c2ff95458322013aa5bd50b002147ae41682eb23d55226a5b8e4ca7430164967890d182e204cb5396812d124abc5aa51eb8a4e47aa861c783281d388e2c78e22921b0164b4f418d8f320634b1387e11cde5a34726890d05c6267caa2490d8f320634b1387e11cde5a343ef8e4d0d4e2434858899f0022062c2fe8799031a589cb48968ca163149c963490d8a4a52222a1c5430c79224e3bd9686831b1e7402c92cf1c9a1e640c68777266a503c72286ad216e3a145af87711cde0b1c16ed6992b8d0b1e32b82f5038a0c4c46c88d312e62ebc69b87bb179506363cc968b0fca5a5202cc79900b21dccb1340598f325abcb5a968b2d26432c3fc87990f02503c1a98e4d0d4e191402c945d2722194429382c72d0a1dfcb4380fb0db21d8416290b11216241c4718c23196a150466e96b881f70f843fc8bef14be276c097890c80b35a4c3c0864521961fe43cc940f00b227544ed8c6f10a64e4432880fb031a) (ReplayFast.packedGroup 6 0x149c7bb80f3129d3f9603a80710ba53dde25e80750a224a0a28cc527104e19d401b87730eea56d21bbc2f5113106660cc89c91302271c6978d9f140629245b78b75173a1dcc3bb877516ce2bdc599860926b62b1435d8b7b267a2d741348bed2bee3d343298b4321261354137819f060247ba0cccb6f16ea2e7428c8b5d0c063f945bd86d103321dcc3bb877516ce2bdc3298f77158a0ddc69b8e5712de00ac641963f235a4e540dc8e5118753dde28c9555033202bc7f293672c2e013a1bbcfe516f62c845ba8b6f1eee38541ef8b5d0d521e8c09881990c0614642ea8a89140629245ce8ac52c0e19844cd89991b3e21b41f591ad29a62fb41bb81bd10be3d3c26a856715ee20f4180889a83333f94368851915be2dec5ba8b6f28e22c84415959100561ddc57b82f50eea58fc33d81989fcb14647f280cd903a21d4b1880cc9fcb14645fac81d22e914665b78b75287e2dec355933316a22a245018b9d16ba304c6d28b430b2616441348ac50cc239844b18c8312f626645f68bf11fca511439a84cb10ce011c28c88bf1242135c0068bf5073e4fbaa1fc773287e1aec562543f96ce03ac3ba963f041e1ddc57b8b6f16ea2b14a3e939500da30ea5edcb3317b62bdaa13cb3d0dba2ceaa07c773277d4fe6ab793f916954f2659a8ab716922d145748ad10a561aa43019536a25302e48944b9d8ee62e729d0cb110b122c7a9c6d4d916cd2e765ce938d277e55729c6c77129b12e769df8b9ca6f354a45b25313903a2512982cae916a23eb45cf524f8dfe1a7a8ffc7871d0219540c28b668a172f4c6c185810b06142c0084bd382362f4a8a6c07528cd418e36e8d649f6f5a0c008823103f654027bdc7f51c293dde7a493969def557c43590d51ded3dce58d8f732ade524c5a54f73a0c63dca7b0d05912393d263cc914c9e33588c6988de09bb31b9c2d38d8e8fb33dec1928dd913aa1f647bb4dd9810e2c8478c8c6b103601b43ef8dd89e33021c5908f491ec21f7c8ff877522d216ccacb4e4f8aaa2a523eccb17015a02bc4718325010e2c8454a80bb009e01ac3ec81d315f23c6461291e106462f0c72781dd051a00ac11d47d9864a021c8bf8fb7022a1f641de4fb7864a45fc02780ad25ee096454a8ab11c9e3e9405d948e9ec3570c73187c5083253827a4cb212b4e3e1411687cb00da26a278cc345071a309454a4cf58b1250fa652ca910ab22ba231ecac715962aac547930515b63edc56a863d15ba329456f94870fda493c2ac8fbd17662b449299098994b18f456e8aab260a2b6c7db8ad5158e2b2cadd8ca519ea20342e791b31ec2494c4a29020994b197456381e715962b4c60f8a07100620144bb8ad915a2239c9298dc5159118f6555930515b63edc56a865d158e2a3c56595bb0ff24cec56d9313135e308c5658adb0ff218f42cb8f49196a2b7a31ecadb136e25cc4d78baf26f202cc32e81e7194a0ccc3b58f190c794de60f38339194b1dec65253358ef62b327a4c5bb1e914c4e2ab8acc9f6f4c1456d8a8f0aae3eda982c77315562b1c56a81e7006e2a3c56595bb15a6195c3b8877515be521c56680bb0aaa0ce456888e512e6324c50384ad129e3ef2927c7b9290e2b2c3f687c313aa31bc565808915a5469e4ea8c6f2675007656a8acb15561ee456c87f10cb60072618c65703ce0794618516583f22412892cf4126262aea88ccb7b16422d745ba93131589432e5ad87e316ad00765658ad5158e56ec00e50b7aa8e57ca504cc3b14ee4de40d6938d14114206116949713aa238c19b8335084e572ca3b4f83878e42027acc58f10c51b9637295789c9b0f141e983bb187538f62958d589c371adca5d4cff879a271c4e688e310a6509c3fe847505a22ab467f8a8c9b5f062c0084c879c7a2a3c1aa8ac6939f079cb234813939e451a3c8c7e5138e275470e88608e831d040c68aeb15de1e44409877315da391401b8aad0cae321a409c77310522bb440986571c0e2ab2409c8131b1b3914556481395d22bb43b890db15ee0e1c3f28ac71b5e320ca5e479195d62bbc3018741031a2b8c40987911b1a2ba43ff877315da1dc457b91411b5f274c3ba957315c9363601b877315da321e301877115ee36bc6818a5f895a253a3c8c79110262b8c5758aef031a321c52f86770ee62bb4ab08ae90ee21dd457b8ae52ae6274c62383eb17362b1a52fca5f1559321e3f3877115ed297e5778ae30f3219d43b8877321b22bdc3cb8aed14ce1dd441386eb158e2b9457495ad1369204e575881314be19445718aeb15de06343cc87710ee643643ba8af70f2e2bb457288270dd62ba419091d3136a46e461d89d30b12311c5738b9b220a585c5634a5f95d6204c3c8c38b158e2b8c0c6877115ee1f9c5f389c118461e443ba87732b86165c8b4832090272ab432b86288e8306343bb8aeb15de1d04ac687730eea2bb400b865715591d0633a958d15c61dc457b87e71026209c57487410eea005c5728aad14ce2b1c1f58629143f274cab9474181be0e541c687411559204e06f95670f2e1dcc556838d15da195c3a0ca67143d06363cc873f2c4e59fc3cc873f2c4e1d04737805914be5a1492786ad14f228e40c690cb102639341928427190e571c7c190b70eea005a643d6b314bf1e6439f96270eea1e6439f96271c9a321c4138a5e990f1e6439f96271c9a))) (q (q (ReplayFast.packedGroup 6 0x10c4758949f01263c4a6c6cd8d15c542de1a594231cbd348e3dc8f0111da235462383d30f324ccc54387a709d6348c5098fab19d62d2cab789fd1832164c43388490eee22fc4448af11bba10c41a5949f18063584789cc1100ba0422691cb450ee6311c1e987990f724ccc3d3859318323c044768b5313ee2d5ca918e1504423c4c44188b90eee0f4c1cf8aeb2746377421889d50296527c47191e103d607b41284a138fc64ffa4d5c2f7188e34ec5f388ed084242dc3f388d51426311409584eb04e6119c3dc8f0106120e7c91f85611356279c7a785d52c9926ae21088ed188e2f9c0c6923f05ee26ac353949f048a348c3b988d50cee0f4c17b87770eea1a7c34b85b7193647f291fcc4717ce1a9c4768421293e0914691818d0d3e1a8c38184dca3fb562418a50b7988e2f9c691872705ee23b421087e704e634ec2758f01188a04ac46a90b71e1e219c4c486c51806527c34288a3033e072c1078047129a47be6238d3b11da1084622812b17ce13ac3f382f7043a24b42ea85690b2942de1a38eba9a47311c5f38d3b09d623b42108c4502560bdc3f382731e020f4c46a8d23293d3e960e581a30d6e28f4b218b2c9a470c5418c835b06ba006c0cf956f10ce26f46914f019f4a2a047d190b714c23e94540807d0fce3c0479151518fc63e8a85bcfa5150201540298051007a00e401d88d507a60bdc18a90b714fa1dcc3b88d6922832a2488ccf4114e142de3bb8a592b1a0d2c5264fa591aa0f4c17b831506be298485b87df0fc21fdc3fa8a8914da3e9453e50b791aa0f4c17b831506ca29341af8a61069a296401e803900a6015401d80512ba20c640df81b9068a34b45288787140a27844768c47150e1e9c67586b70c3229f449682eb216e29a42b48eb921cb22f4a1450b79d0602840fb823aa12715a449650818cda46327d4c7f718313e961b1834d06ca294452c8a4d05d6112cb364fa38ee22a220d1c61903453dde2c78c4a9de344bc0084ee7805e2b141b18b789d0719b40244e7d837e18821e8c3d1285137fe3b685749bfb2dd49aa8b5d1bfa26c47758b7b0d6e320c3bf958a9bfb2de432f8b510ab23bac55480ad0f064dfa6e7c44129f535e617a8f9e910f221c2e6857c9a47228c0e54c298d6e55925edce830f4e2dea5e9cab5159e06ec57e4a778522496a382c7050d3e095e12b804e9413109c88943f78f820fdc3e141e583ca1bdc2148dce902747cc77392f50b463d045a0470b95462c6c5788cf316590fde91f93fc872f07343ef8ef1071906663858b20805f0fdc56f8773005e2c840cc881b16f61ddc1ee8b5d16ce18045628657038a30a457b4199805e2c845ae877316ce2b1432b83f715be2dd416883811f4500be1fb8adf0e160664017921116f500be1fb8adf0e162dd43b98b67158a2d740e2802f25821adc7a68bcf13922a1c1cb470b8cea20a4ac8440b9a462cca1fbc775015a2ccc0178d22872f1ddc974438da496206c9d4438183ce0d240e28f451f510c760c5870a805f00bc4138b7516ba20745bd86b710562c843ef877316ce2b1432b85d514060c745e78c83139226641fb8f54863b1dcc5b3802f104e20745628b5d16f62dd435b865701eb180430e402f8ee62d9c5628b5d0cae1804017867516ea066407a8adf0eee2bdc0f3840b16f61adc18e877506fa30ec17e80ad15522f6c8a088e086fb39449a983ed03660f04943915126ea004218ec02f0cea2dd45ae80f515be06642058b7b158a1dcc5b3877715ee079c5908a77069e58b40dc8793230103d6184831d005e19d40cc91350eee2bdc5ba8b5d0ee62d9c5628b7b2a420e5a017c77316ce00bc72b837d15be189c07a839f071a0e041cbcb7b06124e4a1c6c81b2626066207ac38d16f6206c0cc913501e90e3661d8af7158a2d74a908b75070319d4428431f8d3e35ec351431d81e61dc456f80f58ee2066488c881d2cd100be1c087af0eee1dcc1c080f50a421e5c0798771045a0e34aec802f2cb241fc18e8397003a07648928a71146227dc4d3431d815e0c7418f806b009e118473393e52902596c6ff44619cfa1c8a017c777033229dc017917f17a645ec008438d8eee1dcc1c080f50a421e5c0798771071a066453b802f22fe45ec3918460871b03cc3b8822d0eea1ddc3b98797068a0e34ab7923115e22afc5b08b3d165a02ec88981e723f90e36079838101ea14841c686d9281e118626e869c871b1dc4079822d0eee1dcc07a8517071a2c4455a8b3927fa0b4432d8d78871b03cc3b8822d0eea1dcc07a8517071a2c7c5618b6516620b4432d85aa871b03cc3ba87770ee60e0407a85210f2e0d14409801d071a03cc3b8822d015e47ccaec95df009e168c8a380bb13aa42046cf82fd187613749da818d2b52368423048138ee203cc11687750eee1dcc8f995d92cb2451c8729125157116ae409873a870303cc6fe81d90f2e0e04ab486a7068a1dc43c387730eea00bc7bb822d0da242dc8ed95d923e659645f38a0905ea4a842138e41224a271c69385ab0042039c2a38a7124d93ddea7c80cc9bfb1e5c1a280f30ee21dcc1cb87770eea45d467fc6a70dae47cc1498289052a3e9467f83bb2c560f049a2809899ff08b461d8a771bfa596467f91be8a330eec2298451002103d63cb85f50bfe03d474887730eea44ea079c8270cea1dd43b985190f2e) (ReplayFast.packedGroup 6 0x1e9c54384eb1e02163c00d8867117e3a8c2b488a311aa0bdc49681a3041e06ec77383149b53311c1e9819917b61e64393928b0f4e2a1c27582211e0223541848e0923fa006c6d4820f06c64fcc8168ed78baa3d3a6d4d1fd0f32311c0cc8bdb0e4e4a2c54386b707a61e9c1108e1511da36a2704c799188e06645ed872725163e5a6d4cda902564924751819f21da22f26d4c01b188e06645ed87990e4e4a2c54386b707a61e9c27582211c2a3c0447682f71092219c1398889114622fc49681cb1d46024c0cf942c90a3311c1e987a70b1e2a1c2758f0111da0bdc4288e089a473044a4f4bdb988e0f4c408879903322f6c9cb88d51a4636a46b84ea387a60bdc1d69249054a30426d4ca8706be36a458d4e0984e624b2691cc4710221e640cc8bdb272e2a1c8198b7097b71dec33881990ef22d8c3388199010e2cfc597852b05ee415a338c8d507a60bdc338831510320c241a283631bce2f6c4cf844d05be127c0c9877d27552f6e40c877d1e0a4eaa4aec77b16591ad67808c4707a62a1c3d3858f0d6a3e1a408cc47109e2a1c353895d102219fc0c646b589d63c0447683d305ee1ad4428892c92bb311c4278a87031a2f6c4ae8c47109e2a1c35387011a452f6e4ae83d311aa0bdc75149fb8ef228d24aec9fb188e0f4c42787a7150e13ac3538671102a021c78088ed05ee27bc5108b11125a3b5c35a8b190d3e09144ae8e090755257617b83d30ce2311c4278a870d4e27ec76b8f010f4e13ac4f78a21010e2c4449686b516322f6c34e46b58c221ad44ae4ed78e021c1c58c8ebd162d27ee04389fb162214ac6d7c77b161d27ee427877b0ce2175404381991e26311c1e987a7150e13ac78088ed11aa0bdc1af8cd31e1e40b413e8f4f10c614ac5128850909f021c0cc8ee1109e35ec295877b13f63b5a5efcbdf1481213e1e9884f0ce220543cc82f71b5e267c22682e30f9e0d147fd4f13967e14ac5974daf909e19c440a8bd11eda2f443868daf22553b8617b884f1e2624b43fc86711dc220543bc909d1f962f447b6c7dd089e3db27e5c815133e3f2c85885fea22f180459350b1a3ae4b3a7e5c99f089a1d5c2f78fcaa13b2c5c805c60116293f2e40a8ff7227e013a7b6c0111e9314942fa4f1385ee06643bc905716c53b8638087072ad93b5e6bd852b161d2e6652089ff173135ee59f87f916212f7e3fc8a208d6721b44768a4113fe2cfc5798b631e66040c0828edb244e1accacd49fb8ff22cba427c9fb033223541e982f706121dec3be884f165e2f7c18a484f8ef2066404382f7109e2d8c76b8b3e909f1df43bd808711aa0f4c17b884f282a5902427c2f70cfe213c49649fb8ce206641e982f7102235ec4fd4d238efa06644768af30836348a6bdc8150e0223b434e80870d3e09141d584190fba2f6e2df84dc93f72dac3fc8b18902319c404381991e0223b446a8c4707a60bdc5ed8b6b031a2cec51c89fb16aa204469687a918062af42c6858f038e218c428956d0cda49fc88b4bdb8ce2205447687011af642c4b3e4811902a2dac408836503262a82408c30916d60d8c1a683651bce2bbc550844b18b919c63388b4503322f6c33887f716b1092e0cc89ff14823c04476949f188a092c07f88109daf14ac75e4c97967e1fdc59a4bdb8ce2021c62383d3192e1e9a1ccc34d073125764768f330d0a2572428c5691d72067c9244671810e066446a8c4707a61e6417b867110a22cfc59a87f70f4e2f6c40b93a11d470d7c18a4bdb810e19c4623819910a22cfc59a87f7150e063438086a711da1a745ed8d7b8832348e751949e97b7021ca2b87dc90a3021c338892b188e0f4c4288bdb0fee16243d486a7031a1c0434e84cb246642746db4bdb87a606645a6879910a2235417b877d282a47ea4aecedb07612146043867103323c0446a8c4707a60bdc54387a71f5630640c684eb1d26163c51689f50e0234b44318ab710a22c4c40b895c90a323541e982f706be2144669495d93ea28b435388d50efa46345748651069a2f74428d15512b919c60cc8c4707a61e649148a870f4e1adc7498b4b1f522cf20ccc771033109ce13e9281034506660cc8273188e0f4c3cc82f716ba00bc3388a8717b61adc5ba867710a119c60178b5d0fbe5644338877516ce58fc75049ab8cee402c3cb41998ee609cc0438b5d11aa311c64183d305ee2d9c3008f6d062a56443ef8777150e2bdc35b834703322dd2139c8d507a60bdc18a8273135620ac3bb8d230f7223b462383d30f320d143cb87732bb210c41a5949f2ade09143f18a87264a1a9c351869f005635ea4d5cd231356311c7a48b1b150e36a635b8b149a4726ac6918b1504e626ac69188d507a60bdc6d48ab11dae286a6d4c309291a1ddc6ba83149a4723541e982f70eee3914ac68315190f0c246438aad06962a32139c9ab11aa0f4c691827316262d1475d8da91f962adc33b8777080e3b8275dc1c51c8a2ada139cc4707a61f943d38a8709d6389469187271e0223b417b818d0cfe3c4c4fb915704e610c475d4f13988e1f941e98c191a4626ac7898b1123fa07147228ab4a3fb23541e982f706313c4e62387e5150e06341e98d2311aa0bdc18c8c470fca2a1c1e987a71f5619fc2758e25183226ac78088ed05ee006c0e281bf0c32219c42488bf111250a407c85810b2e3c4c3bb8d8c9e27)) (q (ReplayFast.packedGroup 6 0x40b45a883ad06ca50f49b484191c122aa202bc23301aa015c1848e9b1df508ce06a8c4707a606645ed805722be1e9c54391fd11da235417b839f041e08cc095902d075a49249ac835f033e28843c18b0f06824f0a119cc4703322f6c02b915f150e0f4c3d384eb23fa09f400d8f0111da0bdc4248273111224b40848435084228842bf8767001236aa084cc4707a61e9c8fe88ed293e31140cf85690ecd0356623819917b6015c8af8a8707a61e9c27591fd04fa006c6d48f0111da0bdc58e8421293e31140cf812b10ce21244c4894b01aa24b42b48767041e47ba06ac27d0c321a14362405797b606643cc80d500ae04243ef8205049606646d48b7103262b0462e8bdb073e0dbc119816b0bf108ce0c98ac118ba0af41c782eb1916119471c833f046603da1b7c19915820e3c6d48ccf16e1092e0cc91fd00ae407210ec5bd002104260cc8da900ae290406a91fd00363c044768c4707a62a1c3d3827d09d6042410e949f033e092c10781c522ae47f400d8c47150e0f4c3d384eb04fa3c045ed81990f320c2435a8ed727e5092e6238a8707a61e9c27591fd04fa006c78088630332290417b827310a21d9c496421da3fa006c6238a8707a61e9c275827d1e02035402b8109109223a40cc80df08ce235417b8431141e0dbc18a4109833236a45b888ed11aa0f4c3cc82f706120e7c0928593025640b45a683ad068a20b40c984192871015e06a846723fa06e40cc88ed11aa311c1e982f706121f843d3824b00ae164c2c7812b205a1acc1d68de708320bac70a8d39166a3a0cabe4057988e1f8454383d30f4e13ac8fe827d00363c0447682f71092218c4338889114222fc219821d041e09cc49680570afe1d9c004819f07560ec421a81088ecf47f46238a8704fa0f4c3d384eb1e02006c43388bf10c62284424888911da0bdc0e58ceb2852024c084805d029a348a02bc00300ae001451681cb1f5233ac7e34433a3fa006c62387e1150e0f4c3d384eb04fa3c0412580d511da0bdc18485d5105a064c35982731df624b46f38c5d08323b9c622424b8fc236a451e81bb0afe092c6d48a3d0612311c54383d30f4e13ac8fe827d00363c0447688d505ee3d3c0959417249240f40cf8b57068309f400d88ed188e33ac30c9429125a22fc297852d108d092e6d487e103760c246238a8707a61e9c27591fd04fa006c78088d505ee3894431885f11422d5c0df8fa50f06505a06acda917b606643cc80d525162dc451e8aa3037615fc1a040d58332311c1e9879904964b2406a821d041e10cc3b38c19145a15fa3b3ca990ab22cd2219c0d507a6235417b843327560c52219cc4703321e6412592c9150e0f4c3d380d5043a3a0c2b082eb09d647f413e801b03723c0417b8379047607dc0458341141a2a6c54e8e25037e18644318843125a14b43c18a968683311c54383d30f4e13ac8fe827d00363c0446a82f706ca38642ac8f4e81ab311c0cc879904964b2454383d30f4e13ac8fe827d0d4e006c0dc8bdb1e0223b417b8aa51d262d342b084331c4a219c45f8341158209cc175892d0ece2bcc1bc823b03ee2d64b1381bf19d650a404580d48ecf47f400d8c47150e0f4c3d384eb04fa3c044248889033223b4184839f1bba024c084814b2b5e42da1a0c309041e4fca125c767068206643b38aa504961e64560879b15e60d2c77d479b905a0de47704767849617543cc86b31df620b4184834527563b846f346b3a3fa311c3f08a8704fa0f4c3d384eb003636a478088ed11aa34b4ad28363188a40b48ab8ee71d4515fe8fe8c47150e09f41e987a709d6006c78088511eb10d060cc901d23f909be2cb85fc849717548fe8199188e0f4c27683410d66092c3d4826f167e10ce741876684df066452091fd00363c0447683d305ee163c2c68433075a49241378ee48867066452091fd05ee15a4082901d158219b45ac8b63038e529a125c82d0a4a0d042ea86b3182e066452084ed00e61e6c2bf8b3f086603fc12586c116b110ce8fe801b1e0224ac47683d305ee0eb492487bd086a10cc0cf92ed0ae9092e8fe827d0d4e0664520801b1b523c041254c1783322904276807323fa006c6d48f01188e0f4c54387a70d4e13ac13e857f167e163c125cee504962dac8ab8697038a1d8c1758ac08d6713b48fe801b1b5206647808c4707a61f8454387a709d609f42bf86b3141a2a6435a858f22ae218c0e288508d6747f462387e1150e09f41e987a709d6194400d81991e02235417b83651c3230047a789b7202e25cc21a8a0f1dca10cc1398c17142219b46b4457f8d4e012471b818c868314944168c4706821f8454386a70eba144c2fa434183322a942928073105a47f478088ed11aa0f4c17b834115e63774218834b01f2527c0cf826f1e1e2d6450d8ac105d632bc3b287030e122dac2bf86b29e1f20b42878e3b05d600dc46d434183720d043b3d01d15810d06292882d0f320bac1bc876704760d043e74e39832638e2773c5691e9d3b8617596830f9e47aa71cc5251c721d9471d912a9d47311c543819911da0bdc4968a0f0d0a527a70ac30906c6379c1a68ae915c650449d54e0985d634e6416966c81ab212444480f90ad23d3c0848b3f0baa05042c08f512a2e173400880d51a7136a646a83d305ee0c646d488ed188e0f4c0cc8bdb0f321c9c9458e150442) (q (ReplayFast.packedGroup 6 0x2a043f585b514aa0dd44c4890b18de314c538437580a2014c01d8055007200f40548d6900fe01ec4598a810cba08940f38a591f3206e41ba45b580a2014c01d8055007200f40548d6911662a0432e820f061216d44598a810a860144029803b00aa00e401e80a91ad219743c687ed198629822a1c8b3150223fc52a88af14c20da4544876714fa150c542805100a600ec02a8039007a02a46b4865d0f621e344028a6d0efa494c52c8a5d183231ec6e248ff95121d9c53e854325362a12457c543150a1d9c427ccc314f9150e54488b3188a29344598a8118b229541b18a6b0ff229843b38a7d15120144029803b00aa00e401e80a91ad2197450289e116fa0dec52c81e705ea306445888af109e2ffc5d78069066610f43bd88ff14ca22042a14c5991662a0453587f914c22a246228a4d070a2df2622ca810aae305e3bd8a6496fb22cc5408a890ece29f453587df0ff229843fb8a6d03263fe44cf94c894d722cc5408a8900a2014c01d8055007200f40548d690cba1ec4535878c8f632a244598a8114d626dc45a8a8900a2014c01d8055007200f40548d6911662a0432e807f00f608940f38c588ecf1d9c5428a8911662a043d88a6b86ae31623d8c8b315021fd402880530076015401c803d015235a432e807f00f62e3c4db877d116a305a3b3ca8900a2014c01d8055007200f40548d6911662a0432e8081188a2034ae88a6b14c20da440180890ece26dc1e2899d1b461ec2535ca890106311402880530076015401c803d015235a44598a810cba29541b18a6b100629845be913514f129ae4598a8106c60144029803b00aa00e401e80a91ad219745358822988b2a2402880530076015401c803d015235a44598a810cba29b44008c4514aa0d8c5c789b7116a306462cc77d14b1311645988a115010dd6191837529ed22ce7d18c4514da22cc542881b14fa1fbc62c8a7098bb166c8264c5980a2014c01d8055007200f40548d6911662a1440d8a7d0dc2196c7fa899b1a5e180469b8f22988b22ccabf8a8491670144029803b00aa00e401e80a91ad222cc53e87712281305e11281e714b116ae37085aa982b0f74abd48b39166298460a8c1698330144029803b00aa00e401e80a91ad201fc03d83491a49305e52a805100a600ec02a8039007a02a46b4877714b20d240f3958d0eea293453280bb00d223847a295d0982b22ccb4c8a60916722cc1a78f2291672f6c45994f10eee29642138fa291670144029803b00aa00e401e80a91ad2242c459865714e122ce459805100a600ec02a8039007a02a46b4807f00f608940f38f2292971df454440a98ee62a044a58a5506c600ec02a803d00a600e402880a92ba207143318f99116200ec02a803d00a600e40288f1f2ba52df602a805300a200f401c803b2ba22df46478f1697b71f9c7d14a0fa21a55ea4d5c7f11f4526261e284032af6298235ac6b5206102a6054894b8ee62a043bf88e98d6a2992450c5590d65208e411878c815329c452a80a9150a083c3b9877915022a24331836310a216d660a85b490a30d8c3f08c52815302a45384823982a3e6235dc77f14c902a605486bb14fa1dcc54087e90f1d02a605486858ee62a02054c6bb14fa1984107807f0102208c530885101521e344db89bb133a22d4429873d1fea16d435386850f6102a61b68363149a295405484031c552146450835710a122864118a61101e2a2435d8a7d0cc2083c03f80811ba226dc4dd899d116a214c39e8ff50b6a1a9c34287b490471aec53e866100fe02041b486b90ece26dc1e2899d19da1cf235dc6bb041e206c54086630f7a1f7c4058823151229841b4807f00fa1e344dd885308f6109c428c78114b11ef637f86c90d3e1d7c52182af05da1e6e6168e3e8f1f1de4544476790061ae4636957a8d77194410787730ef21e043bf8a811512296453283570cd629f46e889b7116a16d435ac5570d6702b4526468580fa0f14201878f14c119268bb82d28c332dec9b296368aff47fc32f8b7488cb19240db41e19e16078464984ff096510ce1c2926e8817316436b43b1870631321b7c36f0b1e1634433436f8f4e1e8c1f086c110cd0d0692f94be867f04542854233914e11fa017c02f06822d7435d8b7b16ea1adc119955516420cfc3bb8af7068e0bd411691a0867f00bc35d8b7b04665554590867b15be0e2c3bb87730eea1e5c86c8af716ce2ccc4138b5d0c022dd435b8653015e013ca8c8b0d015a0cfc5548baf19e50d06119802f104e26aa19fc9631382187c3d281b9078a4bca119c02f0d7608cc3ba802f081602ac729824b009e0b9441a424b8cf60e540558035014232f4027423396a23b0401786770ee61dd43bb8c9a81ab4164285405791aa2f6c02b80d503322de45628d2d16b904ae28184dc81ab2f6c0cc805716f20c2406a812b287a3bea06ac0d5041e2f6c0cc805716f247f400d8f0111da311c1e9879905ee2d441028fa9150e1e9c13e84eb109209cc444892d02121d9c004819f285504ae5ed8da900ae2dd4175819916f20c244168efb06ca4da45548e092d0619e471c40d591aa0f4c17b831517b636a402b8b75033203548af82eb0f3208143ef8b7911da0c241b293691552382420c9683188a38e407f8e83168503565ed8da900ae2dd40cc8b7911da235462383d305ee0c243d38edd0256) (ReplayFast.packedGroup 6 0x83635f8a61007600f4028805300aa00e4ae880a90212077453c8d69183e1b6435a81b513c229f4106953d1cf20fc409b83c0841b00ec01e805100a6015401c95d1015204240ee8a791ad2307c36c86b51d1a4e3c10646bf815204240ee8a790d6a06d43c689bb10a626bc5d78a591b8655ec4cd86bf14b929e64f08a7d01521e344dd88530dfe01ec52887790efe2a24532807d0aa629840168a6c93c302a401d803d00a2014c02a80392ba21e344dd8853136e267403f80810e7a1a9c35486b714f22a144f08a750ef22a2403e8a610efe44d482a8a6c93c300ec01e805100a6015401c95d113c21b6408486b50c4e06d434f4c1b8cb21b6c83e4c19936226bc6238c230f4a33245f74c158e8617fa604c5251c7617d23fbc8050fee34625bec525002101f635a8a59015201fc03e842708f52786054865f171a306c7fa49898cbe1aa483e48e98aae17f42de8a64914319e42938dc1133e00b438694b686eb0bac4f0410980aa014c028803d007200ec1ba88e91ad2213c08487b1951253ac52e877b14ca14ac35a8a5905fa02a4450878d136224b43008a7082130dd452e805100a600ec02a8039007a23a46b4884f00f6294435a8a590862262453e82fd015201540298051007a00e401d95d10caa18044cd878d14c226c4661892d150a04243d8484f8fbe0144029803b00aa00e401e8d690d6a296452e82fd015201ec528884f151253ac3bd8a650a56154c2ab8a6d149a02b4ae88a550c021dbc5298f8314c1294e01a838f0326265c8cd81691e09283e6168f6a91d31de454488e9109f1fb43f087e914c2213c5424a058db200b2474c6b514b20dd452e8779151210c43bf8a65015223a453094f11216241c4718c231dde150475a48e980f6294433986b514b20dd452e8779151210c43bf8a650aae294c5268a7d247a08aa1bac37508321ad452c80a900f6294403f805500a6014401e8039007628143bc877f1512299447485530aae29b4526867314a602b4ae88a7d14aa48f492982f504562a1453083dd1336283c30d926a940b0dd420c805500a6014401e8039007635a45028a6116fa29b4402899b0caa57425bec05500a6014401e80390076574432a899b11d21fe454488ff1509266e35a8a590152266a502c05100a600ec02a8039007a35a41ba86b50f0e1104221844500222a243c288e9131229f45028a6d105a3102502c07b14a20bac2ac8a4d13c30e3c7e04375815201ec528807f00aa014c028803d00fa00e401d8375140a35a44a588e9131229f45be890b13aa11ec88d8a6114f2330c5428bef0f8a1b642cb802d2c8a27845364b7d929623a40548c6f11421e324c4c0a900fe02044c44a6b98de3742502c3750ef22a245028a7d14a71fa4054807f00aa014c028803d00fa00e4040803b2ba22e3432f89b713762674429873d08f61a9c35b8a61261a2a12502c77f14ca1de454483750d6a2964054807b14a201f450285530aae29b45269253282202b45428a6114aa4a3463889070a8243c2502c7eb0fc229b49298a8493c330e4534499ba72231b4a7849898dc2196460e8b8e86eb1ad452c894b084e2984054805500a6014401e8039007657444c48a850ece330c5368a7d26ae154c5c6865f14ca26dc3bf899d06ea35a24c4c03b007a01440298055007201ec52895d10d6a29644a5842714c2262453685590aa62934532838f0efe35a47a08ccf14f9262601d803d00a2014c02a803900f62944ae886b514b2252c2138a610eaa497c1de898914ca1dfc6b48f4114fa5044b0f49898d6a01ec52885370aae026c4cb8a4c92971ad452c80a900f6294402a805300a200f401c803b151253ac3bd877914ca35a42a985570a5629b452680ad14aa0bd4ae886550c0223fc54290c1125a29f44d894110f1a1fe453048ff806646ca474c7eb0fc21fa45368a8524a629f2457c3bd022304440274767904a31da35ac6b50ece29843f6894a8d6b1d9c53086b514aa02a403f807d115e26ec429957b08f630541e283c708322a1452e87b507760ef4459c2890e3922be054878d1812228632a8a708ecf01ec528837920be29b43c18a650aae1d9c5264823905a17d2359c7e91c8d02a60548a6d0d6629541a690608d6702a44508a6c879326bc61187c30832550a054c0a914c20d4c1af8a590d6a2952054c0a914b20d341ac86b314a902a60548a6500f629444118a4d006a0f22411c07b14a20d943d8c75514a902a61a2807b14a2155c52680ad006a265c52a834d015602a452c476780f6294401a8997015602a22dac2e5223902a6027809705ca07dc88e407b91662a0403d836314aa02a4474454399862a121bac07f01021b8439d40a991662a0403d835720cd01ee03d8767149901ee02880530076015401c803d015235a403f807b11662a0432e85430b6a0dd45428c01136e22d411281e714b226ec42987e1104606e43d8878314c229942a9928f14d91ec6abd8c15078a4e7452a476791662a042ab854300a2014c01d8055007200f40548d6911662a0432e85b506ea2a14600807f00f626dc45a822503ce3f422dac54300a2014c01d8055007200f40548d6911662a0432e820f14fa1fa43708ff5133631bca2843758b6a29541ba81af14d90dd62a1805100a600ec02a8039007a02a46b488b3150219743f58375116a294a1bac5431166))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c52287e50b1215cc2ba82371bf21e9c36186c10252003a11bc407145214ac01080250b46153449989d5126a25cc00f8a2d0b5628f440d8a45004631cc498892b188e277413f401f804a008c2038a290a5600842d1854d126a25cc00f86bf0c81007e2a1801f0a6e189c36c86e1147a209c51886571422149ca468797046e1d9235fc6011461150e2038a290a56008c01080250d7e29042a1854d126a1a164b9868484ff00e43f285891bf21e9c2b9857504fe139409491568dd711347fb46bf880e28a4295801f004200942a98a2d0d7e25bc4ba8c83119e15342d18a49146248ec35386eb22722912375c6a714621adc39f8a3d0e02149c40a875c8d7f008c0128685992628c2203c40714821a142a98a2c8d0b101c5208685148a1ad40438a490046009435f8a3d0dc218fc4b78973190626dc4eb8cc11462288491d923917b21a9c50a833114391afe34286bba60e291235ac65514611a160438a490d6a1bac51c94310d0a28f42038a41003e14dc3138023004a149c518913b0caa324c4b989b70aae28340568035142a214450846b58d0a28f42038a41010e29243f08023004a149c5188655192a372c4b989d70f82155c2cb8a0d256602b4510835f14291a1604386851491101e0438a49003e189c20386bb147a55fc35a46bb9036558452283450eee286435d80ad2ac628545108fc5187e473a35dc537092b209c2938dbb26ea04ecac98fda880f021c524801f145a167424a893313aa16ac51e84070aaa2832203c7771432101c65c8a208b571b842d54495810e2924516859d004200942a6876d0aaa28343bb8a19092a56340538a3d0d6b2914342cf41146112565248023004228841c68cb5084e51b200fc4951482007c33a8a3c8a87168c3b8802e803f009401186511462324c4ba88cf003e285424a8a4100421a14516877114923d045228cfb01d6150a342c01f142a155410645ab8fde1f0200fc4951482194401180251462324c4bb88b70cf6007a2a1ca290a56168c2a6401f9462007c50890051ee912563288627004600840128787009228a42958495142a154c2ab8a2d141a28c4649897512e6233c4db854d0b2e168c52485430a4e4f0433c92b3148a2f7c9b84543947a48e451084bb90323c1224ac557041b02b450641b585fe56aa084c5ff009e02ac90340818dd64e0c25195fe80ff31fc568407d80e201cc28c962a80f7061c0648dfa80ab491c5984053973e0c843e04051892a090412181f9246d00f6b0887a280773814af3869e807300ec01c803d00a2014c02a807b14a201f454081091ad20834542807f29d606d433d8081097506d62d585430d0a299203fc5ab0a86299403f8684810301f4540807b036a294203fc07d15021dc4544807f00f629440408a7d036b3914ab08a610eee0e2c0da407f80fa2a0403d8a510ca219dc03f45ab949a01f454085ab1f4506d652c81b514a901fe03f8a7c8b5701f4540807b14a20834542805100a600ec02a8039007a04246b485ab1c8a446453e45ab80fa2a040568a5514c23c8c0dac20d150a0f740da83472af632248e7420d80fa2a0403d8a51041a29a405385ab149a02b4a5080331fa916ae2a18a6500fa2a04635881d0d09083603e8a81103629f4040c05100a600ec02a8039007a04246b4820d151201fc3298a7080ff150c53281b500a2014c01d8055007200f40848d6900fe02042d546858aaa29b22a1c07d1ef112eeae88f4114f906d603e8a81036a2a1440d8a7d135629841068a890fde21d4536420d80fa1dc454041b580fa2a0403d8a5117b629848a88e4514f9042603e868481530d1c638407d80fa29b401d803d00a2014c02a80392ba206d432a8a750aa61aea03ec03b007a01440298055007257440da865f14fa195453a8651021201ec528852700fa2984416802d0e12192c0c5958311d2293203ec03b007a01440298055007257440da865514ea1e3c1068a850ff200ec01e805100a6015401c95d1036a195453a810903ba1ad452c80a900fa109c485890711c6308c19c8cb50166165c2a084bb14c9083601d803d00a2014c02a80392ba206d432f8a7d24a600ec01e805100a6015401c95d1036a197c53e882100f629445078a610caa29d408481dd0d6a29640548a5d0ef2370c54488e30fda242c03e41b5836a083453e87e915121fd4542880114da200c4ad8a60841b06d41068a610fda20143fc8a8914da2a143bc9253109d08360da820d15121f842a1420d841a1fdc536420d8fbe01ec4508a50836b042403d8a5103ba02a401d803d00a2014c02a80390f1a26dc4b9820d2ba606d467c8a7513c229f44dd885300fa298417589b1135e2ebc35f86b514b2252c20c833306720bd452a83ed0efe29942a980bb14da10cc526494b82120774054803b007a0144029805500721e344db8973041a574c0da8cf914ea26ec429807d14c2278453e807b14a21dfc53285570aa62934a088a6c8f6320b424e876503162df20dac0a90f1a26c44d78baf041a1afc4dd885315121ec4530899b08321de408480a92af60f1435a81b507751ec6544844512951afe01d803d00a2014c02a80392ba2574c301810903ba1ad452c80a914ba0bf4539892d151253ac2958c16841b02a401d803d00a2014c02a80390f1a26bc5d7810903ba1ad452c8a791ad2083452e8a730f61) (ReplayFast.packedGroup 6 0x1dc40178ae70b461dcc1338c3b288e274c49596410c52175482283a9158e0ae63bb811315ea206c31487750a51099e15c8771005e18a43bb877515ca044c57a881b04ce0cfc573877300da2b1c092804d06422ba4b2083a995e227ac5758e0107510cfe1fe833e875300e400186010dc2588c4ea89d71b3e34bc44d8fc3133a5604a5282fb1db22ed2190c81b20764c4c36942b98eee044c57a826707fa339a133c77702262bd43b8802f1036099c3ef8c772bdd099e3bb811315ea0574001877702262bd4afe8ae300da2b1c3148771005e206c57886e10eea2b944f5877301d62bbc573964107ee18244ea889b1a5e0bec17c8e0104ce5294670426795de2bc4b1189d70dc22bacadb8f191d9232840f7415da906013a089c3a9022613743bb86bf15e21d041338c3b02ba097402783a90eee1afc578874104ce30ec0ae82630022099412e874915d2044c57385890ee200bc3f2810d06421e9c1e283bd05722b8c1ee80af158d0c863bb874915d2044c57385890eea59043b8802f0fca2704611890f027e43320aec6a30d4a38b40ae96570d2d099e3bb874915d2044c57385890d7e2bc43a08771005e1f943ba8321224e2b8c72281cd04ce02bc71686a284cf1dc401781cd036602bc1c38e7706461b64a3c411387521d243ba88870eee044c35f8af10e821a5c34d920304ce4e1461d42678eee044c3ba8ae50db21d245748771005e26d44e98057158e02b42aa8a9082270f0c3bb86bf15e21d043b887490d3e044c0278e6704ba30ec0178ae90fca01ac0508ac7039a066472289091ab9044e01c80030eee1afc578874107861a7c3148aeb0c021dc4017874915d21f943ba8ae513d604943818c3b080e1b04361885f0226066c67b80af158e42640e6889b041e1eb46c64113809a099c0898e5b0b011c0e13280a487870ea43bb86bf15e21d043b8802f0e922ba43f2877506421a9c7168887080e30ec08a83c2880f1ddc3b8802f0e922ba43f2877506421afc578914515c63914a8943a98eee1afc57887410e060ea488084db0e3a160a1d4c03900061ddc35f8af10e821c0c276862915d618043b8802f0e922ba43f2877506422b9457396410b12101c73b869d024a1a9c65f90751382308c4878c91055a15d41d48091029a3a72203c00300721ddc3a48ae915ce16243ba96410d7e2bc43a0870309da2bac3b8802f0fca0c8457289eb099615cc34a892b11a21b044e989cb19221e9c20c94e9078a30ecb028407115d1d263a487770d7e2bc441387411c5a04ec6dd47498eee1afc57888270eea1dcc35088928d7f1e643bb86290ee200bc39393ea8d6b1dc43bb962b268a0eea350d48d2b1a03ca344c5130ba51a161f69286860f000c18345ab96b22d8c300840d881a2d8a2a1cae915c6201c3ff8af110362bd2206cb09163a2b04aac8af2846f2d1c6a38b62843b1d24584420da3922d9a0a5cb7916122d8c5ac8af30c023ac2046c8171ff1016e01c800311da0bf45cf8e5f08623bbc85190d30a023afc031808f011a22fc4968ddd076609c43444025855e403a011cab30cca2cb2010c3ab076604a40a5401f8d4e132c35040058b720872001c0051482007c001802314320d641064003803e0014520800300b628d200fc003146a277c00f80211459007e11b89b7116a007c5088543142a08340018a3513be00142ab8a40803f1a1452280051482007c51e87f51462197c0128a15015a103211bc005148216ac35a8a11046e28b400f8a3d0cbe28c200fc01f1442000c51a86bb805a4fec38446b58b5600145208663146116ae0028a410d0a29140018a35180216aa012c0051482000c51a878d135e2ebc0124685803e288411b8cc11459016e50a834d00b5150e51880051482198c806401f803e150a2d5c7791491150e0028a41081b28340018a350aae277a00fc01f0a8508de0018a3513be0086002888c803f000c51a8237147a0084524877f004628640028a4106a63f145d78a250aa628b400f86ba846f0014520802314320d4c7e288e713761ae451840a98b9e46cc05680ab0066103202dc781143100963c08fc48047000c4454021800627ea00fc0390fce109c5128907138200844ee8f2d1a762f9c1a380a90b4604bc8da949c800b000c3b98a348007000c51287751482000c51285ab003e28640028a3d00b60d341ac820d1429001600f8a19000a28341ac8237145a28c401180250caa324c4bb897311ce26dc3424005803e28640028a2d046e0d342a1c0ad142908de3f58023004a08da002c01f14321ad400280230042150c47289b723c228743428345069a0d4c1ab8a15144228441f68c328d0b00840118c0100d229140d78a148a87008c012868480b71fa402d44078e063a32002ca31080e28540028a410d7e1e3c2a18825103229147a08a488f1f150c2038a15000a290451e882d0d7f28b42ac820c8a87001452087df0006289401180250a8608da2d5c77b1491150e5108a4106a62172203c0051482000c5128407069a2172203c0250046001452087df046f372c518405b8046009432c86e120522e3a00fc0031fd1001e5e28265082500167e48003800629243b880050a85000e2a18003000b1ad45204003804a008c2038a290a5600842d1854d126a25cc639893313aa24c44958c4700b6001c002800313ba007c51685ab147a)) (q (ReplayFast.packedGroup 6 0x220601c895e90df000c67b484180722102435c0390006555a319c003007218ca433c039218d2196001942e90c7000c01c94ae8b5f00e400185ae90c300e400194d690bf00e40018cc490bb00e400192b0909f000c01c8eda84f300e400182789097000c8474849800600e486a4847807241a2422c0390006408a421c039248520fe0018039217120f6001803922dd20ee0018eb8906b000c8b148298006354a403c00311011ffe01c8d44826700e409947f780723c523ecc0031f611eb6001803920491e3e01c80031dc91d4601c8f4e8e93000c6c5474180063e72382c00300723afa381c003108d1afe00188448d6b000c41f469b8072000c7834641800600e478846298006210a2f8c0031079150e0018039172d142e001803910dd12f601c800310d51256001803910951186001803910c9018e001803900c5102e01c8848872f00e443340478072011a19fc03910c50c8601c8bba857300e442f4269800620ea125c039000621820ccc0030072246206ec03917a9035602987df254603540158797070e0e4c82c40d5a7ca4a8c07586d10e3a0a4c728854280a71dcc3bb805301aa4a8c9f280dd0e3a0a5414982890776105cb2d94810239037602980d5254600acaa6841701e603543b980532afe1dc40178777082e5964afa95a904d20e5c8ed40d58ee6014cabf81130ee200bc05380dd0332476c17a824b01aa30ecaaa9659068e1eb41e38f528497014c05387732afe1dd436b828f052a1a9c3b880dd0332476c01787772aaa092c82c85810a16165c6de4199815e0e2c0cc84bf178506661c58773015e029ca18957f0ee200ac72b806b03a24bdc8c084610825037602980a70ee650c4abf877101ba02bc056815d00d6013c0e984611ccd05763b887750eee1dcc027829505260c8c1a2838719fd037602980a70ee650c4abf8771005e476c0d68c3b2956004413192b901aa013c14a840b29be452c1608a2681ab1dcca1894ab0022098c053957f0ee24cac8bd8dcf0d3e247453b84610131029e3ba8773014e523433b8494814f1a843ba8773286212f401b894e80a71dd43b987710eee03540ae80ad1c92014c05380af00d6013c716825b03a61c1496f40a7999a17c48f940538eea1dcc33d815d07161e5c3b880a701aa392441a802f0eee02b408980af00d6013c716825b01ba4bdc7339407187626a41e286d903ba0bf40298d3513aa274c4718d2f11da0cec1d680f90b02165c3ec8351152e2a7454f86010c821524758415d8072029c3ba877301aa044c3b8802f0eee066415c881b02ba42644d493ef1faa4cb426d8d7520b227544ed858111ae238c42985970b9a0cd4199930f1c9636e40a094211de90ae60cc80a70eea1dcc3b882b9199a20d48f98e530be10ae63b987770eea1dc40538199057219ec64d8ed51aea0c845898e4f161d0c86001803902261dc40178775064227d4592801315350c8601c800302261dc401787750ee60c844f889a6864300e400183dd084e32e42ce855513aa274c6fb89e5153a2a7c46b88e3188e1b0436186331c4a580c42f42b98cf62b3456891db1936442a134d1251ee5066605387750ee603540898771005e1ddc3c3819904d205744d4932d003a30ec3b887770ee627544e988d711c651843a88f452c99057619f815c84d300e400191f3199a476c83f96590b3a3cb407389a68333029c06a87711036073461d83210d2e046c901891c814f03543b880a704d206640e68c3b24be0ae42858543ab1a41621fbc6d90f9106663b8802f014e1dcc3ba80d51c8a47cc666859d04d2483c33d81130eee0ae49f78c3b288e136c21889d513a6586c4718199006a4eca134c7550ee200bc05387730eea0e1c86d91f3199a167405695f901aa1ddc1fb8c3b04d251045ad904716e509a60898771005e1dcc13489d511c630941aa840795762ae47a08abe87ef0e1c86d80a7057109a63b8802f0b3a1dd43bb8773265a511c4da84191ca21b640d98de281ab09a406a969901aa0e5e88292a327ca02648bf825903a61ad206ac7750ee60fdc0c682690cea441407587710eee035464d958d072e59e41d487730ee21ddc03a82170416420c08e8259232e520206ac2690cea4414026877101aa0ba44148e45006e073461d925f2d6e065caf180110a4656c43b240d58ee60fdc0c68771005e1ddc06a89c11846570c2cb919481ab1e941e280d527710fde134867501d61dd43b98771005e1ddc5b292ef16b64d943e089d307862b747a28ac319363b521e1c0ad1da909a63b991dd0ee200bc3b9877501d633348f9859d209a274c62389d511ae367c368933d04d2441496781130eee0f0c8ed931f25421e9417a925f0a1600ac82c8099072609643cb8e4d09160a5c0dc83170c460d2455c43c38ee21dcc3ba80eb23e602b42f843a989be221a190d605009e045409f850a85731dc43ba877329f6110422180111d56136ca1942678d9a1c72089c771005e1ddc314811315ea206c57886e104ce30ec19080a72afe150c6ed89db10a60ae461d80a71ce2150c40d8ac7283e3f5477943218ee200bc3bb811315ea206c57883212bde1fbc43a8ae886431ddc0898af510361dd45728771005e2b9c2d1877304ce30eca2389d32c8218a4575860106423b2c56343218eee044c57a832117ea2ba2190c77702262bd440d877515ca) (ReplayFast.packedGroup 6 0xe1e4958333066a06a406180c1213a43d41b782b9062a0c5c1e383871672161c8138573020e12ac35f8888870f2f2c134437dab4e276c42989d912b2275447188d713a60e2c1be852b16224ff429e8cdc86fb27c45928b2316522c3c5968f310a66109c5418cdd068e1b840f590f50be21afc43f836f0572146c2c38c8d1cea05d4063436f87b65872163c81b0ee21dd401580531d2e044c01787770ee6207c1b782c724220e1c5ce87cb13aa367c4718d2f27f20df45928b2719662cac3f78f8a86fb4fe41be852b16722cec329905087172b342958ace870f207c631437d96a6583c5aa839326b61e5c33d8ab8858f0dbc40d82c724222e721b7c81f02261dc4017843118ee30ea163c7710eea00ac0298e97005e47143b99211259d08b688b8b28836b250c4e389d50aea15cc72f88ae82bb0d1c13c88e30c6503ce2f882b880ab12f415c405380a601540ae941b01e5057633b838b2ac103ce0798052819b206c3b88113005e1dd45938acd152e03340ae8b0e819b044c1a586010eea206c59887710e4e00bc2338e45156607144d59223058e1e7465b405580a61dc40158113005e1dd43bb877300aa03345948b27161e2b34ac68e45152e2acc0e292232005033602986a10ee61ddc3ba8771005e044c015805300aa03342959059045a2c5c5658b151aea2a5417a8601017606d43b7422da0b21dcc3bb87750ee200bc089802b00a60154066852b104e598c722803706de2b545478aab01760d540f3822d11ce0cdc19c90990832587a1b7c0370a56044c3bb8773190e0df454f80bb06dd0df63bb8c8702260bd401b836f01762a3454e81c50c023b8a1b7c1b5045b24e452f854c836b044c17a8771005e30bc4738315066a3bbc1e28419077a30ea066c0530056044c3ba87770ee62cdc59c8b11159e56347228c8728022ad40f3936c80ab206c0ae80cd00aa168c0b1c9f311d22b3a0aec9f1166223a456640cd884e119c40d80cd02ba1f9c3e28f2d13aa274c5678ad513d24e245698d9f11c624cc623852b29b6153401c88a302c61a846ba833882c718bc8f8862082bb2d945ad8b4115ba180429582f521223372066c81b017603343f386a1154d033605d878701ce109c40d87c513aa029c47486a1151d029e5b28b5b16822b74300852b2b45014e01581130ee200bc3ba87730f0e029c066822d23e6014cb2c842702c6476c17a8f2d068e039c467815c82c7029c3b880cd045a1dcc01787770eea00ac029949713aa238c0899659084e47cc05780ad2bf202ec6798351067230ec0ee804f00d6074ca40415d96ca2d6c5a080d58c023482066c81d17ea1ebc3d9950d0199029e06a839110ea1dc40178773014e03541c88875070e1dc4017877323b60d14089877523e60e4cafc80bb02ba06b461d82f50056014c3c9816316c22d945a98b390d6e19842959537259e349c756893113a615348a384ad0db25824095869c82c7044c17a802b0ee200bc0f3833711c2238c7a289d5166e588c5ab415d82260bd43b8802f0ee651ec0b181e702ba0cda06ac77110ea20ac017879701aa06d41b740d58ee61dd43b8802f005621d402980d5259e2e7441587970ca2044c3bb904d13aa274c6cf8d2f2aaa4c64973906d1a6e2d4c5af83eb297a476a0dac65110ea1dc401790cb0ee221d401593e90ee61dd48f9852b005e014c089947b03ce083c300837d07861b84ab7835503690f0e9ed8a0686fb044c43a87730ee251ec0f3820f105600bc3dd8431140e30ec4b7837d1e8a476a0dac7730eea1dc48f9882b022635643d582f5036a30ea06ac82b01aa1e5a0dac37d23b503563b987750ee200ac43a882b01aa289ca01868927a50356a2b93d2814f2afc8368ac280a747cc2d18813167900ae3b8802f00a61f7c06a8c6b036a029c116802b06df381c0b1cabf0fc62b0a015c7730eea014c3ef81b501aa029c6358771045a0dbca3d811303ce00bc8f995f901760d540158e5723b601a40aec8e11e8a432a015c1130ee21dcc3ba80530fbe06d406a80a718d608b4107836f2bf20d548f980bb28f6079ca18802b0f264f4c35386d70b6e013414a828f0022057424c92e123b6106461d806902c623845ad8da916ad0dbeab18193098617fa0dac0530fbe31ac3b8802f26660e34722836f2b1a06d21b7cac30fca2ada0dac7730eea014c3ef8c6b0ee24ccc1c68e45022600bc3bb81b50fca2c945a3922f153602ec1aa90db168a0e1c9b68ad0836b014c3ef877518d6044c5988aa701760d54089877300a61f7c3ba8c6b16ca079c1e18b5b26da2b72075d58d1535035607580530ee20354925822d082e03ca001c003036900e601c836e942b00e45cc4273807209ca508c03922ad283e01c8ea8941b000c01c956a93f700e495d49e1800600e486f49df807230c24eec00300723bda4d5c00329991b9600180390dc91e4600180390f21269e01c800324b1266e00195c8932300e4001966692fb000caa94975800600e4642495f8072000c5de48c1800600e4460494f8072000c4be4275807209d22f0c0390bc1252e001803922cd250600180391321019601c800300c924d601c800312812466001803920dd23a60018039134d233e001803925d522be01c936e912700e40019170802700e400180128287000c01c8142911b00e483d45c580721712445c0392569))) (q (q (ReplayFast.packedGroup 6 0x2daa075cb7719d62d62073c11b019b0ef4841925a814f16cc2be85030bed01be10e889880db2d3459794490b32021c59f4053a8ea2662015c5790aee20ec2c5833e803b3a6456090bf15e5005e4078c7680271dac4d78baf06ae25044038e1f0a15003e00e800f0ee6014c5a780e700561dc401780cd02262c7c65c89d50026029a007c0e7019a014c01581130ee200bc3b9800f13ea2cd45a38b130a56109c009815d15a1003e01580cd003a01b49d08773162e003c07380530ee2492c3ba8113005e1ddc0098acb05ea09a43938017162a2ac40e283490cae0e047a2897d04ee328a036c00f01ce014c3b8801d019a492c089802f0eea1ddc3b98427197227544e98d2f188e004c03785891b8e01b44f48ad5002e2b4c55595bb13bd01be00987710056044c0b1802e802702b4007c0530ee203343ba801d1daa039c089802f00de003c2aa89f515a2004c589406f80a61dc40668775003a3b54073924b00563a5c089802f0ee62a6454a8a9f153627942958427197216244e98c47125615d42b995df153a132c30094db1b4a355469091270f4e01bc35386c106020f8434e82b90d2e220c0a08106801f039c3b881130056014c06680eb0a5602ec00e924b0eea3a5c017877303b2003c2c48b47162602bc3008427196a0d44035804f1d6227540e98c3b11c643e4a4041d98aaa2d12075c5551669003e05d852b0aaa27d45a38b13168a109c65a91df0c021ab436086c313aa274c6908933188e24ac17f83010a9a1e9c2b984b1095e0f8400740e780a61dc400e80cd249600ac3ba8e97022600bc3b989f1164a2c8c5949435161e2cc42138cb513a627644ed8c4712b2214c0738a9701d60d440be8e750e4e11ec23b8517058a09dc1f08675164e32fc01c86c10d4e232c1908761124a1b6428f80792a9d039e3ba801d16621dc401580cd161e014ca1a8b251d2e492c0178113196a274c6238dc7015a2b32066c771003a1dd4073877323e6563407380cd01d71dd400e87710ee647ca066c77501ce0334b4c8acc819b039c3ba8a97003a2cc43b8802f00a62c943f2802b0ee62ca4591811306120d2c0758c4719ea03348f940eb8ee200bc3ba802b01ce014c592801d16621f943b98b291d2e274c3e086e1165a391407387750ee62ca43b8802f005600745988053164a1f9474b89d30f821b8408982f5286a119c5598b27038a328c1f1897c81cf014c00e80e7169e08b418487710056044c3b980eb154e5634999937b014e2752075c053003a15545a740e78ee20074029802f06fa039c99987e501d5039e11687710eea00ac0298e9703b2044c17a802f058e14ac1be8787070e0e2c07380c301820e341569623109a142c42d956f1c8a0064089958d151a2a748028f4511610e364ea89d31136311c4958f310c1a1e8c3d385730c520f941f184e5067d0e2e116877100a6076408982c7070e00743b9838b06920e3455b8e4519990e36295811305ea1dc40178f6318760e3449688c31136274c46889c721b90e3629587710eea00ac0298e97005e0e3449889d30c6215321c6c52b0ee200ac3ba80531d2e044c0178c4712561e9c2ba83c501f243341de89d50832238c4998390871708b43b887750056014c74b81d902260bd401782c70a560e1c184838b1ec630ec1c68c4711aa24ac4968e251bf21e9c67a94210aea15cc27283c5057203e486683bd13aa10641e1438d91c224c44e983370a9a18dc4da438b845a1dc402981d902260bd4163852b003a1ddc3b9838b0c0233344968e4511c248bc19b438b80a62d121c3c1d9045a0b1c295811305ea1dc400e80530ee616245a28601199a22647228ebb12c6400c55b437d845a044c1a580bb03b20b1c29582f50ee2007402987770ee615546668b451c8a1804917892d0f9907660298773168e15543b8802f00a61dcc5a387e5058e1624295802b003a1dd474b8a9f2b1a2d4c0ec86b71a9e1a546a682f18db2132c51342c7803a00ac5a08053166a1dc4017877316722cdc7a08b3d2b1a155454c422d845a014c00e82c7169e155447c42c78ee2007402996990ee60b1c2aa8ccc858f1dc40178773015a577a116c05315a201b4ac6910a80db1dc400e877323b500763b887750056014c74b8113005e1ddc3b9881b045a1dac17a82fd187601b49b58acd15a23ef456c87ef0f8227546978555151e007440f8393241e1e5c328946a803b044c11682fd187601b417a87710eea00ac029936b15a22b34017877310362b643f78777003a19ec5678555151e00d41ca961915a601c478c81dd05e108b63bb881b058e1dc43ba802b00a63a5c0178773071a569c4ea88e3045a01b4056837d20e62ca21bec81b00a61dd43bb8528845b1ddc40d82c70ee21dd401580531d2e00bc3b9838d2b4e2754089837d113608b4134c7770ee21dd401580531d2e00bc3b9838d2b4e2754089837d113609a4213900b28ed09a63bb87710eea00ac0298e97005e1dcc1c695a713aa044c1be889b13b6214c47188d713a64fe41c38b4715a22c4c9a58347230a030487a8269062d0e1e44d877100a60e343ba802b1d2e044c017878707160e1c0738f2d13dd0e1e44d88e311ae1dc4029838d0eea00ac74b81130ee60e1c1e18b1719ba03044258b52878724cc471860d0c1617c406083918c6a15321c5c77327110e1e1c383472139) (ReplayFast.packedGroup 6 0x18821cad24d2b710d263c3891f1466008c2a983a9072a1f7c17a952d15d245b41a4439581ce1e1c48f8a330046154c5a281c507521e241b1820f062e23645e7840f16920e541cc8b46881f039c3c3891f14660714301862087531e1c073891f1466008c2a983a915d20bd45a2840586c630aa1d4c787123e28cc07383630046154c3c08b470cba1e344d88c83073335045a243958cd61f7c3de877904090d263be8204853b1f7c3d993ae81cf1e1c51b80e724c904ae447833681cf008c2a98ab706924bec1358787168a28dc48f8a3301ce2cd4295812b16921cfc301829d072a0e645a592290cbe3f3c8a9830d06163f621ccc603006a0b9c25c822b16260f7467889c711360bd48d28ae8872b1cfc5a48b450f0e0e5417383990fbe4eb4102838f2afa329c148945909310e665a28b470caa2d244fa889312de26c43c68345069a3f0457481dd140e1df47d74395968e19543018787169648a47e791530616518a14ecb490c062adc4fa87870ca219e43398b4b24522d1c5f0889312de26644d89311288a48e414e82d32352231c2c6858f064104ae011855301ce2cd4295834925f61e1c5a2891f146604ac32886790ce62d2c9148b47199a1adca2d89b107321e32095c0e70f0e28dc01a8395241a04ac26443958f0e28dc01a80230aa60d241ca80a1009a073c9f38a0b1c5a0a3cae0961b0c9608f21cac0a1009a096c9f38a0b072a38b438b8ccc81cf1e1c51b967707520d240438eeb25f6247c51980230aa6101466682e70d9602840e793bd2a2e55f4073840e880b1e1cb3b8553006a27d405081cf03f21e0411e8ae905ca23a458943a9875200d474893c70af90d263c38a37006a0d24b3b80a1080a4f1c4438e910af91016043804d174e096c73387af1dda3964927874b22750d260118553080a2c4c5a286cf06922d22367c04d25a22e9c143831e86931e1c48f8a3306be008c2a98b350a561ddc301834913aa1b3c8a98b4a8d9f1e1c3bb80230aa61b3c68587b51dd63a5c0198eb515fd0d26637889b0d7254b41a48b4a880b008c2a98b350f0e1ddc0268a37006a0e3c9ae82e5080a2d2c9688b490f66203c775912d13aa34bc3da8293168a55f411c865f0ce607749c347778fbe1ddc20287b28eef1f7ca9a939a80471e1c51b802327162b9417a834d164e1e4c3bb47cd872e232a3cbcb31164e2cb48f98c1322651e4e572879316522c943f280350156013c8b280a0897312e429184c88f272c943f28b270caa1f343c9879724c91f3659282f5069a2c9c32a8b2d10021e3480089b1078a320c91d86a70d6e1f323f2cb27069a0bd43c386510cf219ccb3b8b2d16522c8c4008b8f200226c41e28c83188e48ec60986a70f9b1ed459847ab907624b23cbc2e7006a0d3417a878d200226c44d783c511aa2ebc18b81b92afa08f458781dd07ba2a0c5988b330d9e34323c9c7871c4e330c93d4777964a1e1c5598663038a0c5c46a89b10f1a389c400927b19862cb2141c15902c203da011c787146e0a0c0568a3300462acc5938793198649ec99889b119062c9c0e287768f272c9c0e2866306c64a4c3c689b119061dde3c0900316511dce1ee831a80471e1c51b938b164e2cb4141802315662c94400836318a626c464188d51ac512ae25584b28b6b07dc0e78077036d0a0e59287930cf22cb44008b270eee1dcc3c38a37006a0dfc02780ad014228cc0fb81cf047216d4141828f161e0c7c1af915316551e4e3bb87870d7e28da3bbc78728251dd6350804e8ee71e1c51b80ab2cee1afa3adc0cf17211afe01a837f009e1a840fb80a08d4308fc14582408cf73a4414285cd02be03da33bcb3f16221fb433ac77d1685027e33c809e8cc34e3cb3e42c98dd20b2218ed3270a4a0c7400846538d6e0b4488746378fca547231ac6e70a8518ce3bf8b228c63487c3e1462f8dee1f0a2f1c4371e39166670688408a7b203c3d94145a6aa05149d345298a1622a40f7450386aa2f2a277cc2d1c611386ae68cee89572454285448382d64672238c411057110763548b14882f10744d343c399021ed21c5c1e707150e5638986a48727120c59640d7a776035a1c8c3910cc2285a1c8cabf0cae2d821c6ce7509c213bc190886287173394699909e842b003c5bb4081aa4a2b7a029c78115d5000632c80010c121b84a5187c113aa274c697886d0c7213dc73540018cb21b84040838d1a2e00044c0886d139226643d18f950e69000632c80530716055428588a9092a24842a186e11cd657dc00089c7139234bc637899d19f2300439b8327034a08540f740018f4a1e8c098827109c6158c190800109ad0e3632c89d313ae311c436899d0f4639ac39a84e30bc600c2040c38b0cb2014c37089231252020425e88cd0f82363c6c394850856274c10a8c4710da0b4c3d282712bed0e2e32c80530c121b843e195e127061accaff89d513a6275c27184f71a5e311c436899d19f21e94afb87370e6a178c1388471042a3be2040c609122212f40aa85ad2706020425940538c121b841c589d721c245dc152805328890e2e370899d12e61cdc14e8cf882272e740894387953a0e062ab8b2686fb45fc6c1435784f60d460988750869300cc36787b4858f2dac56b834d15dd09a69228d4a845b06343d140e78236039c2c0416396f22d7460f8b6681cf05ac07341138eb6)) (q (ReplayFast.packedGroup 6 0x2d0c1cf84671b5a0f1c1af8a2508ee177c46e8b36944b0f1c17b8f6e8bbf003c59f8a1d16860e7c2338dad14423ad46bb83c706be05242ef8a25121211d44c882a1112223144f082d50aae01040c04a21878e0bdc1af8bf8943b2cf41cf800f167e0d7c5188597143a2cd42dd899f164628843c68651145a0b843bc8ab50cba2ce2518cb3d073e28c40b785df166a205461a45df8bbe2872518c00f167e0d7c5188a398f1a1de451aca17167128c64dd885319ae5442516c00f167e154c59a8557102a2a642938ca70eca1c3c4cf91e5002128a646282d4944b0bdc1e38ffa943b28740078b3f100a2bf41e3835f1ae2234c6118eb513bd28860078b3f15fa0f1c1af8fde943b003c59f85d5004528663068628942f195459b4a0b8cba3cda4efc77b168526ae0078b3f0f1a269e1af836b134d211e043800f167e27cc4239510934f2b3c4bec0ad1531250e2ab8a9892732cdc0438b5c92531a8c34f94030a1a3e9a48fd113159923c637f87608e2f05a49c046ef8dfe581434f82650bcb0294027423d806a08f40fc80a088df180464982ab0a51105e6be8c990ee5007e14e84170bca0a742378b6b0ef22d8c3cd9049010e2ddc7498b3f053a52642378b6b0ef62cbc295844b00da1c5c2228b09043a106434d876f1186226c47888d1138e0eac2b987a9048a007a34dcb2f169a0f4c56d8555015a2a92237c087167e0a742228b0908960874a4c84ed08322d344ff891f0ef62cbc036852b08de330c5bb8e931252250c4bf869b208a06642b9857507aa1e7434684cf02060ae425e86ef1cf524a60438b3f0a561114225821d1135247e20b829d0bcb14f4914446f8c1239ea20bc4170ef241245b14417853a12041e28087167e111422594990fbe105c5b5877b0e2e2cbc2958c2d16ee48a4749846f0d4e1ea403789c088df148c3b144178ef6021c59f8b2f0a560a74225806d088a08745848c2d078a2cfc20c89ff16ee3a4c44d869a853b1f7c5a68b1d275e4e6c7af829d078a495c58487af19961a9c81f8b6b0fbe45d40438b3f24661dec56d82f713fe2cbc295889b0bca1a6c20f8b5915b6592446882f711361dbc4ff869b0332105c23781c70501105e56d82f713fe592444d88d10d36411420b8572922314ac6db48f98fbe45d243ed4b11f01108e0f6842306651cbe39786e5028f11d40a3847c8a9712f43c0967315cd0cbe4d78c23084e319c65a89b712e6197419688cd17662684285876b060221f4197854b018d23361b4865d03ce1e345d891c6915f0f84a27488f8d7a453a396c72d09ea1e9425e83df057121fe0c0847c90eb26c46d48845159d1e1e54c8afd06b2309421882fd219e27822f3c3530bb70bd47ff439186a6109c1ad85d719690d6e4ed88530bce11da11bc85b041e0c242338787248a176c353835b11aa26c49b887ed24f208dc89c8b6686b7083c92285db0d4e0e445a981c506b60c24233946110fe21d41ad8c53110f26c446a881b838a1dca2edc3910bb60e44107830908ce003c5b1887f1036518243fc7df08ce45b493c481b96a61dc646c8bcf1eb9176e5a981c506b6083c18484670bb6414c4e3881b11aa26c43d293710ee1206e0e2835b206a38cc533877196c6206c5b245db96a60f141ee8b6510362d8c71985db259d0e465a9835b041e2d841c88771001e2d8c3c689b119063d741ad81c50ee21e344d888d5063630a43538d1116c91dc63f8880316ce1dc45b1487596ca1ed41e2831a90b7003c5b1482b85ea3ada413c06311950ac629392c70561207e17592fe903b26bc5d78c23136229cc0ef805a9027149c41085ff02de063c64087630f6e0b148a447ef85f6041a3f2c17108560ada3dec4271181082eaaf8eff097906261319106819f062406780f684130824105965b057e3a323c9c59b1846243c3e282ad151615d40a689748f131cfc2f54117822e0ef23bbd55f055a150a3a5c1f71afd1cfe63e86cf897a539a325d69b1ddd131601880471251130e17a92131795081e0d88206881f22ec2a1439387262d2a1cac7032b9d09864d889af1e622ebc44541a7a7b244d49088cc3034e4b5a06dc1bf0625028e05187b4814f2d745b7915316e9028e01187b3104220943538ce72366028c5d380af0156029409b813b070e0b0ca7e8b8d136226bc6418c23175e36849ef87811352117406d960d1cc64d3c2cb86d90bee16040b6852104c258ea051c0230f66208441286a719ce46cc3c38dd706921b4c05680a1051e0a4c144839501464d8c05386512c962e043c09337035a0ea601a9198814f1e1c9b1878d136226bc6418c23262a0ea40db40a381421e643c395b9249a028c28c96a5014e03bc3c0804909910e5641088252366145c2618521098a17b426f857d072a1e1c9b1840f2c962e043c09337255606b2207c78726c61e344d889b7135e320c4ce8c23262a0ea411e92e325fa39fc39e43a98752187497e81f91b690ea656992a503ee06b21a4c3870586454c59585571541008e0118553168a0d240738787123e28cc20783a9245210121d4c0230aa60d245a580e7041e247c3c38a3306c60ea4068864b0fbe3b1c89e464b8f0e247c51980e7080a103e01185530692039c107891f0f0e28cc1b183a9038a4a641cc43a99696083c94c8787179e26dc51187df245244f40a28ec7010e1df49e443998ed6) (ReplayFast.packedGroup 6 0x1d360078b3f24163002137c00f167e2d043f08419011a2b3c2ea89f3135e21d46118baf15fa2fbc21f86e915ce0bd4869911513c2292c0c9826e870b003c59f844b168633045a087e1070a10640468acf0baa4c9c3b286a70ca230044d889af188e308c5d7872117de1f1421f859715ce17ec17a90d3222a387c0c98a4b13c1125eaf58c808917482c6e8448999862cf2240c44124c1113e4c48b36889710642258445089e11344cf8afd0022256c573800f167e02345678b410ce223844d891150a4211a49598a4488d3003c59f8b3d0fea2e3c234438585660e14240844f0a420042240cb43070a145c240848b0a4e10ce59b82c5001e2cfc59e920b0fd237444db899d0e7a1a9c35b87b7168109be0078b3f0fea09bc3e243858912122c2ff410ba4a62d02046c787167a20b40078b3f092e042c3f08b43011a1c3c386899f0022062c2fe874d07fe5062046c08d001e2cfc24b810b0fc22d0c226899f0f0e2cf42278a0b104502363c38b3d105a003c59f849702161f845a1967d1fde2c8c4a1838503260232085c787167a20b424b8a61001e2cfc0858b430efa2b9c4a38ab514da2ce432e81e70f1a26dc4d78973175e29d454085bb133e2c8c17183ff0866250a540c7dd1b361b649888b3a94eb10642228e9515f929b608584f4941720b4292801107fe2f4422682e32885251e3c38b3d105a042c4508b428217042c5348ae691e7003c59f87811469042e24b8a61001e2cfc08589d518de30040a98755156918ce32a8b3882a7003c4a38b3e82171e1c59e882d02161b643e18b9f08322bf41f686330792054a319c2eb070612621e4c00f14162cfa0a9c10b001e2cfc24b8787167a298460083c902a62ad21e4c3830791054e0078b3f092e298460089b712e61e1c59e810b0db21f042cb882d0a4e542c34b870911e5042e0a98787167a29b4293800f167e125c5308633180226bc3c38b3d0baa26c462383ff0866081c1cf8a99105a119c3b293270d4e352c3d2810b166d23ce59c8d9d1675042e0988c83061227cc53a827b10ce0f9ca6988f30ed21dac3038605110617c40858a7d816a025253acbfd0cd62ce2538c6c1064129b63c38b3d05c60ba4416852714da0014aa285fc94db003c59f80ad14ca2a62319c787167a003c59f863305d6282e55a89478cc62cda0a9c4970f0e2cf40078b3f1baa10e45918bef0db2054c31982eb14162ad2319c6510f0e37ac59e4153801e2cfc24b8787167a10e43e2815317de1b646ea8b230282298460089af175e3bbc19c8afd03ba251c31980110882098ca4549479676446c79b4633801e2cfc24b8787167a10e43e2807502a629847778afd07da0ce45f786d9105a18cc59c81e7156a0baca8a831d032238b23c3c787128d18ce6ea86328f0f29d4573800f167e125c3c38b4314c229c460089af0fea17541cf80ad040d251e3c38b43001e2cfc24b8a6114da2ce45388c01135e308c53a8ae7238626c462387f50612119c2ea877f164631846ea84bd11e6251c53e8d4b0f4a04c41f380450b2929f624b8a798d6e2cda53aca6d1da129c6393800f24162cfa536c4970f0e2d0c7a08b368f0f2cdc0078b3f092e1fd453085d5171a26c4641877916723d34300800f167e1fd45308b8d1362311c641865f0d6e27cc4d987a506af534c1ab4497978e2d02103cafd175e308c0078b3f0f0e0bf4851415b86e25a0c24b95bf02b601c41a18781040d29a698e806a94cb155c5914a61801e2cfc4568a61156a0db44be4a61915a297c3aa8b1094bf003c59f836b12f90f2636c83c894a3003c59a8b3f015a28c2524c60121d6257a456c00f167e2b3c1b1834d06ca2ad454c8ae701561d6c59e888f0ce62ce459b86759e8219d2447c0ab0d7d1d6e33c86be830f061c3ad48618c3e0c443d24775806a19cc05587748e5b1b847684425801e2cfc35b842500ca2f3c91d4425801e2cfc3fa865f136e26aa032c00f167e197c3fa86b716724e444db899d00ca1cb47f083531366139c212472d801e2cfc9c889af175e26c4641835300ce0bfc84f84f480cb2ce403286e709eb1de45a144698ef22ce2212c9f3001e2cfc32f87f5272226c462386b717362b3c3d283df078a0d4c4d98131136e26744d78baf10c242bc64183250642229c4478bfd09ea07c41998469084a1cdc396873c89eb003c59f865f0fea4e444db899d0d6e377c5ca84f500c9223e233888e90c3003c59f865f0fea4e444d88c4719060d4c19284670d6e27cc3b582f513661e9430f94d3159e04c41e283df111d01960078b3f0cbe1fd49c889af175e308c4db899d1362311c64189f306a60c9423386b714920f741f083df159e22b4032966127fa32d43d18a5914be1dac30f94d310c2294252fc3530666434c4a58a5da1d2142a52cc06705fe0cca456c6b71cc101961a989b30cbe1fd41a9939114920f7c1f083dd078a26bc5d789b7133a26c4641832508ce1adc032876b05fe187ca69888f911a06e4b2740658d6e42bc37e8065131e26542128321115a0ccc4478a5580ce07c2528c00f167e1fd45c689b1190609ec32f89f30ed626cc526d4d306a129264d88c470d6e1e92522c77b280129060078b3f147b1dec0114a318ab22a62516c00f167e28763c180228bbf0f1c0078b3f06be3f7c2ef800f167e0d7c46ecb8d166d177e0078b3f143a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c59f844f168603741a6951081bb113c5a183c9001e2cfc59e80dd0fea2d0428e85cf009d03761e48b3d001e2cfc2388b390cb2113c5a182070db2023456789f3171e26c44db8973166e048c60f8c9522a62cec3bd877d0e322c8c5738141294a12c417a80dd092714bc496448ba26a1c7a238c4f5089f0f2459e844f168229e4238431fa99e0c7a227c44f09dd07fe0ff88de889f003c59f808d159e1a9c2388b41104a113c24583651e0a2a62227c6a708e22d041e48b3d001e2cfc3f482070db202345678467136226dc4d7844f190626746118191174e2cec59b920b1e2e345c8708d6f0e6e38840aa829f104e1922245c3c9167a003c2458b3e889f1a9c2388b41104a0f2459e800f167e1fa410386d9136e26742fd8517089d11c61e48b3d001e2cfc10386d9011a2b3c23385d5241629840078b3f0fd2352c3c689b1136e26bc623899d184608843d283e508e10f26103882d07921d0c2fa82070b2e124c5a1870f133d124e10383c90a0a2d04530882d0db2003c59f87e1182a124c6c745058e861d144168c81185a064424e85fb09e70b040b585130021124e103800f167e062c3848a34879320b410383c9056245748b4818b0d110f261e48cc31682003c59f808d159e47ac55a83630a4e20b410386d913be17d43f085971b1d0f268f583c888d33bbc86780b501b9112e17a90a28867197495786090fc243ac6ce911b1be205544ba437b8f860a942344207840e2cda137d0d106a1081e2498433040e2cf41bd8b4114c220b4137800f167e023456785d513e6149c0168ab5038a112c4d889b71906311c02b88b5297a2bf459d849716861f848688fab09e61274162821f0a0a1a9c4b883510f4514166f7875d077619ac59c81e715ce044464e44f3840e2cf4293882d0322539224bc82d0fba538cb3e444b88660dec5a08207167a20b4137808d159e003c59f885116863fbcb3e8b2305c6155c225849c8927081c59e800f167e198c24b4433840e2cf429383c508661a9c59b8207167a124c24bc02d1569124e1038b3d06f62d04530882d04de003c59f808d159e198c0e29053138e1e943f08b431fde2c8c2ab84f28897064c54c4433840e2cf44168763092617fa1bdc26f040e2cf41bd882d185a10cc8f385ef0eae1272219cc2d040e2cf441684970f6d0dee616882d06f6479c64087571c1d0dee41687b713863202103c43316821d9c2258b3b08662d04137808d159e003c59f837b040e1fa45a1877d0ef61de45738b37167214142a58ab5195a3c5a2a5c38f07091416591800f12862cfa1bdc433168220941bd808d159e003c59f836509e7390c54c420788962cec0078b3f011a2b3c1038ab5144626c46418f17166d081e0078b3f09e60e3c54c820716861dec532420789e61c9c0078b3f0baa482c10344f388662d041378384889710cc89a8b40840f003c59f87e9068a0de41c78dd115ce081c4d74433801e2cfc0468acf0fea10cc5a185051362311c225822109e5112e0078b3f0fea0f9453c87a48867112c137800f167e023456788192cfa10cc9c789b10ce22bf2279c44b001e2cfc3fa826f011a27cc28289b1136e26bc43a8c47133a308c5d78afd1d1a13cc353869f0a961e9c1e283bd02230974088454b93e61af42ea875089e7311c641800f167e1fd4393808d159e119c2ea87a308e21b8437386e9167213cc273878115ce59cc03188cb0a960b4c905873c8a97003c59f866521a22cda279c00f167e1fd40468acf13e6152c15c4471801e2cfc3fa8a6113e6461c5f784f3064211c4492806122ee1ce2279c00f167e1fd439384e7089f482c39a444b801e2cfc3fa808d159e2cec22785051362311c1108f7b07ca112a238c1550fea0ae419084bd118e20a427992630c9111a6346868f0c1e138c27c847109ad113e59d86ab001e2cfc3fa826f011a2d0c21989b1188e21b47bd8721078a1de41dd8b39048a51ca225cb3b001e2cfc3fa8a610e4e17544f98505284e26c46238d6d13f6113a1bdc727001e2cfc28b837b168229843fa84691686112c046837b168211a45a1800f167e27cc282887515fa1fd44d88c4704de29e43d283c529a2003c59f808d06f62d042348b430a0a09bc4f9887515fa29e43fa89b1188e1e941e2804d0e3a0ef2282ca610e4e1d32234c00f167e0dec5a087f514c2145c137808d159e2064b3e8433136219c457e8779271e2ce459d86ab183510ce530872708d10dee393837b226a44e46b390a886f70234567837b15ce003c59f834d04de2d0c2198c2d001e2cfc3f488250a2e1c9c24e8191009e1edc366844b9676509c22744338e4e145c1bd800f167e02345678ae7069a2094616843286f7209428b872704de003c59f808d159e0dec54c836508962ad4332877d16861fa46e88bd313620fcc6418b3708663c5c24e8b3b032249a4027444b84de0de41c2c825185a45cc24c819121190dee137837b032645ca137c00f167e0234567826f115a0d341b28b4115ce2a64412968303261414721426f84de0e142938b3c870b09bc0078b3f08962d0c6608b41011a27cc393874d10ea2bf4290848084df1e1c2258cc116822d0c1c28b3d04de1d323c3c00f167e112c5a18cc116821f8420c808d159e17544f9882d167a1d344d7887518462ebc57e8bef0f8a10fc3748ae705ea434c88a854113c1) (ReplayFast.packedGroup 6 0xad402c8b390cd62cdc04f855701122a6455a80ad2b062b3c28783dd0f0202ac26e93fd1d9a06546fb409f811a2c442cb81091686016459c800f167e1fb422b4059966e003c59f8597056a0234588810916861fb40918471135e308c4268b231ba6116c156809f1d6a2bf402c80dd1be22cec74689b111aa2984035881b159d11c65308463801e2cfc50b8c0088b729843cc8b11001e2cfc3f693fd142e042a04fc495129a018c465845b159e02a455a800f167e048c5918373013e250a22dc0a9056a29840468b11001e2cfc0848b430e4e17541ee8b370fda19543c68c4b136226ec623915910a6536c2ca82d5115d115e4d78c23196a3c2215acb41011a2c440078b3f02122d0c3f680a902462c8c02c85970aae2a649298afd1d6a177c4ed8acf10a6297c40941098efa2b9c0848acf05ea003c59f808d16220d4c0548815133e048c59180dd00b2149cb358779156a2ce40f3865d056a26dc4d78973175e370c0348afd271e2cec304959511310ad60078b3f133e02a440a85270ef22ce4b358ab50cba0234588877d15ce0d4c3c687f905822d02084c00f167e0234588877d15ce0d4c054899f01ba01640d78b411af604240ed8a38821302a404685c1133e2bf440a8527021245fc48041db9376214c4d78baf136223b420d81da81530ad45a1877d0151113e0468847162102a60468b11167a2b9c05483c99682109459b40a9856a2d0c09180a916450b068d99671227102a6046800f167e155c0548a98856b003c59f82c116722cf43708659056a2d040078b3f011a2c4440180dd00b2165c59b8f8b16760f2457e85df01f6363a1e4ce8d06d349a42f242c1811a2c441b482c116790da60078b3f06a63c22160c00f167e02345888803058226bc04685970f024ff462f42c1801e2cfc0468b111006237215aca610e9a003c59f808d16222cf4401859706d1048e2cb808d1622003c59f85bb16861fb40918b41056a2cf41608369935e308c3e287c10e5a4ff2160ca61001e2cfc2278c00856b003c59f85bb1686023458887ed000a01642cb82b50ca21e0c5738cb513aa367c0a98ab505820b8435382bc8583003c59f877f166e48ec59c42bd8ebe17b43b041db85fa0f346e18e8f075607740ed42b58b762d0c0468b11001e2cfc3f68123168229842cb810b0f064ff2091c123011a2c440078b3f0b762d0c3f682b5159e177c9298afc856b06bc091cf350b762d0c0468b11084e2cf42cb844f024626bc61182b48247003c59f808d16220d4c2dd8dd1168503762cb808d1622003c59f841902d6037403a8123167a1f6c5a185d3089e1e0c5738353056a29ac4ea42b5801e2cfc59e88030f89081e0078b3f011a2c444018afd0bbe2b3c1a98b230d7226bc5d78cf312f9048e06e82b3083201640468b11001e2cfc09187d508b6115c5738afd05fa2cdc293966b0ef21d8c55a8b390d4e2ecc6af87f9159e06bc5a0412381ba0af403a816b00b2165c2e98123166e003c59f86630caa2ad49398b3882470234588800f167e2d0c3f684190f062b9c22e835324a6042e0078b3f1682319460040dd82d6106402c808d133e2524231850f01ba2cf459b810b011a2c440078b3f16861fb42cb8c651355042e0078b3f0cc6195455a96a3167103760468b11001e2cfc2cb810b01ba1964768410b811a2c4400789a7167d03ee52f8ace81bb003c59f8b430fda31946e840598a260ad402c87d71685034e56785df15f901660468b11001e2cfc3f686d90b2e17544f9805915fa1f046d689d313b6311c42980d31682298407d8c5523a646d4275875081a71b640078b3f0b2e023458887ed00b21f044ea8c6f15fa177c5678b3701a62b9c3c08b390caa297c6c740d3801e2cfc0468b110fda177c5679391035e482a02cc08d1622003c59f87ed0db2165c02c8ae727fa0d4c3e489d518de042c06e80d3166e1bfc31940dd80b22b9c2cb86d9011a2c440078b3f0fda4ff43e489d518de042c4e9886d188e2cec06e812316822cdca05920b19e2180c3468709078a091484b41ff87ba230417a90368247003c59f92532415042e0078b3f011a2c443f6939081bb003c59f808d16220d4c3dc8b390e360374600810a80b30234588800f167e1fb436c859700b22d0453088f31b1d03760078a17167d016602c89450f72494c3c0871a81a7003c59f920b0f1901663e98b430fbe1b642cb808d162217540078b3f13e61f044ea89d318de311c43680d310422d045308c01166e1954a6d8b390dfe016459d822d0f4a2fb4271835081a71b640078b3f0fbe1f4c5a185970a26023458880d31fca1a2439182c1001e2cfc1a9836906d607fa069c6d9001e2cfc3ef87d31686165c3e089d518de02345888005057e113c9c88d8f15ce0d141b5834301a62a62046c00f167e081c36c83c9167a03742cb812316861fa4279808d104a2d0453082c1a416363a15ac2c12c7102361e48b3d001e2cfc0918b430fd2081c06e85130b2e1b640468acf056a3f9434487230f82275463788dd001e2cfc1a6836306ca07fe5738ab503fe2a6215ac47107922cf40078b3f02462d0c3f480dd0b2e081c36c8005056a113ca26849e88e30f2459e800f167e048c5a187e9040e03742cb86d9011a2b3c0c9818b15321a241b28d8f089f2cf40078b3f0cb23cda091c0dd0fae081a06ec08d159e)) (q (ReplayFast.packedGroup 6 0x3e7c5bd844f16ea494c6618b21155200bc1a98b5d015a2b7c17a84571362235405583151902344222bc00f1ebe00bc3c68655011a2d9a227caa9005e1e0c57b80ad26d22d7456f802f0cbe1c9c5548b7b05ea00bc05596310fbe400440480a6884b084471a440f80ae563a1e4c08701a500ae01585870aed0d6e4ea8791136908d611a90d686af103c127432f85ea3da218fd5a120990b2e77f8776856b05d42158476853f006c18d425f98762c22017c02f16f103ce26a84cf01e5081e8bd86a30d3e58ac2868518821b1b7c16540fb864246aa054c13305f6124a04fc08f0e0902260f781a5001a336a02cc0a9001e2cfc02c8b350ab2008c0448b11100a043407d8acf040e26bc6118645013e2ad41978f34813f003c59f8059166a02245888805021a26bc6118645065a2a2c25e88c51376214c4d888d501f62b3c1af820f145a2b9c9fe809f05ea32d487a82d51951081e0078b3f01122c441af8059166a20142a9878d16461dfc51a405b884220d42398885064209b4809400998ce0bf402d80090e090656210880506b6175c75a416d84a200820a9c2fb0c5104d606e859f0a8504be2d095dd0f81048e0e294dc81bb26c44d78c471846092c3e04089811202a60548b38811302245a080dd001e2cfc02c8b35255228c2070c63b0c7e182c25940dd81ba3cd40078b3f01f62b3c0448b4119862cf459d80e1069a454c59b40e180b22cd40078b3f10021222044c00f00b2325c59f80fb159e2cd44f980d3168603844d889b7135e311c4b98c231c4a2a2c59b8fab12be387404440e1801e016464b8b3f142e0382086c0d31685042e28d8e8a811302245734109886e470207dc05914a103860078b3f14c21e3206ec059001e008c59f40d380b22902054c059001e2cfc046c77f0045022602c8a2c80cb1b64aa5405980b20234588800f167e27cc0328b3901122b9c1a980a9167a4f045a080d316864ff406e89af137631bc6118853126a33645f78acf16761b64007808d00b24f045a08d7b0a4e2c4403585f702de11dc1e68afd026a39e206ec0d3168601649e084631681034e02c80dc81530234573809f1686023458882c10791027e0078b3f16222b9c1a993fd0d6502260328089166e2ce459e80fb16722cf404f913916861ed4054803315f902a60078b3f011a2c44401842101c1027e59b800f167e2cf432c80a901a61b3414a828916823d0404f40d381522cdc59e80d301f719d45a040d3801e2cfc0468b1110062e9c2f2871d027e02bca7e80d281532cf43688dd7009e003c59f808d1622200c14a82890b9e2d0c0548afd1b5a03862ef80fb0d6502a60078b3f0776344c20c8acf06be1aca04fcb43089e3f5c57e4089966e01649e08b4114c2003c59f808d0cee1c9c0328b39162217544f986550c021e344d889b7135e26ec62389731846214c044809f0f4a312c36186c10ea245a4a2e812f115e205414f8b4321d610ac6d680631196021479d81c504222b3c503806b0f7e568204fc5d5011a003c33b805927822d0459f806516721954300808914c21e344d88c83162227cc1e683df07ba2bf45678a4d1a961a9c057831e8113003c59f8a610f1a26c46238c8313e62cec11691ad06ae33aa032c781166e189c0468b1115ce02243358673167a2ad403280a91681022604f8089167a03840468b11166e2b9c3138065168244e4965845c81c3003c59f808d16222cdc5738353167a1ae44d78baf1846189c0328b41100610643bf8b2301c2438459d8ba7015e53e45678a7b153103863138b37011a2c440328b41168659c48d9408980b24f045a080891686037640a9168813f003c59f808d16222b9c1a98b370efe2c8c31385d513e6027c55a815301522d046bd842518a62cf44d889b7135e26ec2938c47116a308c5d788530ef22d0c9fe8dd50f86536ca2e8c670db2037435386c10d5a1d84205885f058a22547c88fed08f60604070891881bb003c59f8ab5011a2c445738353168235ec6298c6f13e62d0c5068acf1362311c64181530f4a0f14a3292548153003c59f808d16222b9c1a98b3700b24f0459e86b9136e26ec4ce885309ea023458882d1001e2cfc401815315ce0d4c02c93fd1e3611ec1e2816f0f6a17dc3538f9a813f003c59f808d16222b9c1a98b370efe189c04f8527167a019435c8b41135e2ebc3bc8b4327fa02a4059809b149e337457e8c5b159d02a60078b3f011a2c4459b8ae706a6027c2938b3d0d7226bc611862700ca2d04401877f27fa438459d80a9128a081a054c00f167e0234588809f0a4e2cf440193fd166e2b9c1a986b9135e308c8708b3b0c4e01945a089bb10a626c4476852100b21dfc2f980a908ea0b1406e8949040607f438a806b0076097a06ec16d01f2377457e8033021a4b42054c3c5001e2cfc0468b1106a6028a04fc00f167e02345888ae706a62cdc02c809f16824f042fb85f5167a05bc3ef880d0d722d0c4d789bb27fa308c42990e108ee2cec1e2813b25a1027e5738b37011a2c442128b3d01122d0c40a87071b8259f2044c08d15ce4ff4044800f011a2cfc588877f164627cc2ab8541153202b45679615141902260468b11166e003c6bd8799167e0d4c3bf8b2313e632d408589d3188e155c54c80ad159e0bd44a7861b17cd01660468b11001e2cfc2cb8123164602a40848b430fda) (ReplayFast.packedGroup 6 0x1622e1c5c300b11fce393813684eb1ff47aa403f807e09d20aec42702b9078600681e08e5f1f8460c444b869a112a395c72b0e5d0e463f983908ca71ff432944918fe63c0a028c49100a1266e8ad899a94671cd451f45a5aca6413a095c12b04bd0e2e2d29128869f0d3c1c54a31828a4c12517c3791f6d28b691285d687971fb41e543b5876a177a382d0770b7d02c638280b08ff74cdc01742b3856633a215ac7f30569042e3fd810a80031fd4000407da50e01f2322c7f30c890cb63f6832c8fe31fc4b30422b8ce608aa446c01b1119288e99885de942f1fe4ab244b98cd612e21a3c347239d09ce00d82729143205c4504a1580e24532505c81928311d4e33c875285b7110416d411184ca0442503c3870b7d27fe9ef885a834709f40d1457f8afe00ba4f9d5b30c1d0616043818493bf57b42eb49cfa5f608524d5d64b0bad268e4d185be934f49e442d4995ac5208524c4cc9f04bd25f68db825e92e33cfc42d4961a76e16fa4add369005d2536a1e802e92933b1410a42b39d0200ba0fdcd010b7d03565c585d680ef379c33b404990ea3a6c5658365152a2c6c3c18b0f03f600d44798d950cb20d143be943d1f0a01241a180770156013ca0380ca809310641598d990482012402c80d516291c0e3819192928f21d43be90848afb15f402c49438efa2c8248cc0230f0621d2479c78110e916162c2805891bf1df443a48dd95ba08541af8b1e91834efc2f9885b0c6616fc6f894a917e118ee32c863a8cb717cc42d86770cb620ba456c40d0f19003e0078fd2803f003c00f429d801e0a72163c00f058d21d600792cc803b003c00e44c7801e131a0b1c00f02c501b6007806c81d7003c075406f801e01ba42bc00f1bf90876007821c90a3003c50a414b801e052a423c00f222120de007903e8f2b003c3ca4833801e313a418c00f2811061600781848803003c200482f801e2ee2167c00f059d20a60078ba49047003c9714813801e589a408c00f1b2d012600780489013003c4b04801801e4ec23edc00f272d1f5e0078f5e8fab003c96d47d3801e4d623dbc00f25151e460079208840b003c1024787801e4cfa3c2c00f27e51d5e0078d6a828b003c0a2474d801e4c523a2c00f26c51d0e00793428e73003c92a4735801e4e62396c00f275d1c8e00793288e43003c775471f801e4b2238dc00f24511c3e00792c28e0f003c8b04705801e4852380c00f20211b7e0078e548d9b003c519469b801e28da344c00f1d650e76007839c8cfb003c4184677801e2b0233ac00f169919c600789fe8ccb003c58e4661801e20da319c00f16d50e6e007839a8c1f003c57945f3801e2dc22f7c00f105d17b600788328bbf003c59745d7801e2b6a2e7c00f1549172600787848b7f003c5ac41db801e19f209bc00f170104ae5818dcb1601034e32282ad0979021e00785bf010e04ac7b380d30ef2119c9d781db16ee2d64749877d026d170656e858915a116fe09592188b57003c981454b83d637d46e584ff0df504de007846727621e9c4e388d715b62d8c3008af305ea04dc44d4515a48a4dc2286c00f16ee2c2c5ad85c9158511c600785aa88c714ac83a440d8caa4af21a9c92d1e622f2c29985f12129095e0838576826f003c579876d08ce4ec47b48ada81a7003c7b3812b0e02021c06981db163a2ddc5ac877d0ef61de45798b2f16c614ac30082570d4e38b41a9813708c62b6c56086572a6d0d4e0078e93161201bc4e0869b0f51095e12b800f1ece076c5ac8b1d0ef22d8c300808701a61dec597852b025601b4380877d15e62ddc749813715b61a7417a84cb118623442b94257801e3d9c0ed8b590ef22d8c300808701a61dec597852b0e021df4095821d1186234482d8504826f1c042228e8d187a122409b8e2c83b728f4095c00f0e02021c069877d102a1dec28685bf0a9611c4b3e87790b82076c58e8af9162a2b8c58782fd0c021954295892d11c225bc293966b0a2a2ac40f3812a83b71c043be88150ef614342df854b08e21de42e0967d010e034c12b81db16162cc457a8b5b0a560d4c30089cf0a4e59ac56141db84ae1fe40ed4257801e1c043be88150ef614342df854b08e21de42e0967d010e034c5978b590a561804b37840c83b7003c380877d0a1a16fc2a584710ef2170433f81db15d6195412b89b11705095e3be87010a9611c457088152cfa311c40891bf158e4a74057825683b72054b3e8299010e034c3dc872706a6173c4d889b703b6320c623897313da2c0430086550a4e59ac55781e71a6e355c6e584ff0df600e44c945cf86a608bc9c882e10ca237a22e0c00f102a59f45b18b6515da2c5c581927906a6076cb37822e8b7f205466545bba2d259ac4cf454b8a1a152c2c3c527102a04ee2ff813b1fb5152e29388150bfe17d40c7899f1c5a4a2228ec7f91b01146e33c8a2e8a27003c9338af320122c72286c8150a1a1f6c7a494588a1b2054380967d05c6143489f8e768a1b366c2df808709b91416007808701a62cbc295806d16ee3a4c2b944f586fe19e401a867a89e7003c6978c6f0f1a2ee2277c00f2095125e0078b7716d62fa45ac449385f603ca244c1110d3d11ce24a899488e320543304463902e11141f882eb092e215a22ac36b15511146131845108a9117600789ff16122dac08280ff01e5116e2ab8a94889f))) (q (q (ReplayFast.packedGroup 6 0x1aa433886a70332216c6f889d313b624ac42983a502ea323407d851f1246249c25e893d01fa15d4295855d02f610ac0ab80b70c1d05ee338847902eb05ec0ba805488f3166c6f889d3125619c464680fb0a3e248c25e80fd0aea14ac1d9c7830bbd0e9633286710b161ed4198839706420f142eb88cb0a8610ac0ba82b508f21c0416a4199902603fc12f867508ba00bc14e86330d621abc35486a703320ecc1d786650cea05ec017859b053a1f244e989d9125625642f586cf0cea00bc2cd80fd074a15d21d9c6a70332166c33286710642150c21587c913b2256443141998b361994338858b0f6a0cc419083c50a8610ac0ba87c903323412081c63308ba00bc379800f0de2204c07f825f0d621abc08183af8f022022081c675005e166c14e86a70f8a276c429833102050e9629583038efe177a081c6650ce2175c08181998bae1e043e9410386de0c842a18d11056903fe33a845d005e199432e845d005e1994210839f0cea166c40986330d621abc30186710d4e23b449580ff02061a1c2b881990aea0c0c8e241998ad61ed41e283ae820711740178665084219d42cd86710c661abc35880ff10da24ac1cf88130c061a9c349824d00561ed41d280e9033103fe49588ed0b361bc437986830d0203fc2c583210a86040c2bc876d076515c63b68571076503fe37886f30d0215dc08180ff00a90666017866504be108435886af0c0619d433885d705ee066435588ed07564b64341856923891aae017866504be197433a41998842066432ec9d3186d066617b88ed12560eac96c8199049a14c4427445d889a204c3538d0a8607097c181845c8917307c5b0441d9636107458c444d8c6617cc35485be874f18cc35585f286a706348df42478ef203562eb803f15a2154c99a40bd866607ac8798352807f00fc0438ad915a6175c06a8acb089a1ae44d893890efa02f484c892d0ece0f2205ec0bd101a251401f40bd889a035456585d715aa2b4c32a803f010e2b6456e86b72712450c35c403f8bae2b54569865501aa2b2c56b844d007e2b743fc83a70f1900fe1e480d51596113401f85d7017a20149838ad0817b0f2406a8acb089a00fc405872715ae175c56a8ad30caa27a43c689b1136e26bc4dd88ed12e62ebc42980bd0eda495c3d9877d15920f14563848b083637146e181eb075611d441d824711920b5205ec5d715aa2b4c32a844d0f1a26c456b83c91d7a0354565803f0cba02f4564465d873e55c205ec77b24a6008a01fcad70bae2b545698655271227a456c90212a921ae44018c1f1a1e26c44db819d190621b44ce8ca1007e35945f8959b1a36072426a889d114a22e425e85f103de093c0818533060202f404a448b8c1243f4956444d91be035606a877b0d99098632a8fb281ab1df406a826111422aaa130c5d7089a035425d848b04c112ee85394110039035606a84ba889b175c22690a704c2197406ac77901a9197632891e91032175c38685250eca0bac555848b8cba2622226c44d133e122a25dc2610bae1f744cf84bb214d122e8f4852123d90986245877b04c1122e51585d684c30f245668ac713d22b644a5848b083211148f4909909da09844c4494b8bae252c3c64a2b8ef62b344efc557251e2a3a375c6eb133d252e1e48acd0a562b1c40c87270bae277c89a877915aa155c5478a53002e4264b2e47dd803a206422682df12851d9e2959334891726dc4b989b10e4e1d9c3bd848b0ef22b344d5938912962b54a35913520411d9e99a8727158e206423383c90ece083c4a587dd0db21de456a80d514561c640c585f894571c9c4ef8add136e25cc4ce89b110da311c4f48ad7240a59449d295752bee511409882710b1a21023b3cac71032175c4f48aab0ece1f7436c894113111d9e555801d158e267c3b389898ef22b523b3c9af175e26dc4b985d713d24d6c0f3894115ae1b64371938f1592342451580138186004a245c3c90ef62b34295877915aa20643ee848b0e321d9c56b90991d79252e4cf85d705be252c1c789469297267c22688190bae127c0c989478aae2a3a4a1c3452136429a47fc30906ca262402b8aa691e71cdc274873a8ffb2c3c3328557152a073e93282e7047a073c050404990ea410448c88751d3623cc5658365152a012429b86498cf21ccc2938e73019f464435f404995960d9454a8e9b10ea23cc48c8345128e19240249041006a033c0088b171636196458a894311fe2c843fe8a350b6523fe58b8b1b0cb22c544a1899f11fd250e4a58943146b26b4698962292970f2426d94d923622c6247fc7fd128523764e08a868ffb2c5c58a8b1b135a25cc4eb96230af9192643a8783161e14ec4798b17162a18045658365152a246443a8783161e251c58d853f0c9236844b18bcf18462724a9f8af90ffa2c7c44c830b0f491ff647f803316421ed468b94f91631192658b860116362b2c35386b711ba44e43da8b2100663e147538af88c871f9c4a542d98c920b6201fc041007d078632b81e08ba7190c2df45a5840a4c822c1c9950b490e2e0b8838a891329bc24440018d5600022b0c5610ba500562b080148243158409044dd8ac2137202cc58300b116062c08058823b047402c457b8af60162087c10f00b1045608a80588237046c02c45c78b8e01622dbc5b700b116ce2d980588b6316c402c44db89b6) (ReplayFast.packedGroup 6 0x2340a787170db20074014834d048e2b7c01d82f110ea0d140c991f51f7a00d405589970efe1d5e8cd8167009e294c0288230829f007433c871700520d3400e824715be19cc7de4105829e150c4f081050ade1f6444d47178f161c5a3a4c11b0d2e122238bc01d00520d34123820f08c6126c38b80e70efe476a38bc49b1792118c00e8029069a091c56f8add0fc20bc443a8345032600d44cb896123b61adc3bf8de52336145c38b449b803a21d40d8c2eb05e219e41ba81b12af9118e01d930d10e90d2e30e86250c0e09ec446403b90ea0074178803b068a0bac193432988c6177a193c0350cf234a4149824285e300a4853834b0bad030e06180c110a10b1e37482d281ef168c29582151a9e0bc434a407f8ef2216a01dc03b00fe1b449e2887480ff21d401d93d900fe0d1443a801d007603dc33a83c90052175c17a85f312c2085460989c107921dec2ef852b11321de4300885a81ef00d40c988190ef603da01dc01d00fe21d41a2803b058e44d424d8790858f0c9c368403b92b601fc2f98961003a21d41a2832900760b1c6eb85dd806a1a9c02782e505263984121823912c619cc0ee8bff1bc2216a2dcc2f51f9d00ee43a801d0052258403f895b29f200ea194c875003a00a44b0807f12b600ec0a285f3068a19443f9877f0b721fcc3bf806d12b600a42eb82f5065224b4a7c88368b73177c01a852b01562e9c33d93c70af90ca64e98d1729f218ca01dc675028a00d42eb85f30d4e0d1410a86d10f2219cc3bf85df00da0ca429189d30f82215464886d904be1064746803b04860b9436b45239906311c3d283110c450ca603685df1e8219d417a8671068a1da430286070652311c93b8fab0c6e389419f86290cf61604060809581f20252194c7691262274c6308e1d1922467c2858329096b245425a854c8977320c623886080ff00a443a801d068a0d34123807f23b61dfc011849b8efe00d40c989972336407c0b486730bf2014411886d680ff00a41a6801d179221d4a7c82c700fe2b44193c82509361b4a03fc029069a091c56f87e912c2175425d90e11a2e0c9c03f877f15aa37844b78c8319c512ee4ea8d9f19c5027608a94fd0139126e172829525fd120e26d857c882b136c2d9857c85bf1b6491540f781ee4afc2fc407182921d22014c2df00e2183c85384150efe00a45748bc910ea2bb44ad86e12bb2258432c87eb25520b1cadb875719c6177480d44158c1e429c0148022870b136c34e42df90ea007430790a7068a19e411ac375006a0bac12181b18362028203dc67905d601d4291968f0ba101c630790a7147a00a600e860f10ea0d140c98483046a0e140148af71032250c24d82e5027e497c20a40298f7200a43078483003a21d41a28235070a1dd4aec4029803a21d430780290a420d142418235070a01c400882df03f201ea16fc01d10ea183c1a28483046a0e14aec407183fa5762014d0a70906007401a887518f2064c1a284bb12b60b7c2dc807103ea00a48cd45b9806a31e40c9929102d200148cd42df85be1dd457644bba14e21d43ee899f23d90b7e0c993eb104a17fa11ac345003a00d443a819318f2059c8cd877f15da12ec603929112b616e40028c8b05be08d225dc01d10ea0d14290801128b20b7c4ad8c8b046b090411c8a7727d6209411a4483a14e007443a84bb29821ccc24183749007045402c47ef86120d8c03b47e78cc21eca3e9c6330be608540368e128f93177c1b28a968e9f0bd43a74767a71a2dd23adc11d0b011c362d187e71aa11446264851122750afe17182bf0ec51b3e17182bb0ec51abe08d85b70b0117ee29285b30bf51aae00886a982360ef2349c5b30bed1a1e21b84bc86970d2c2e7444d8b2e1602015c02b0d4e204c605844c805700ac2df4683878e097a340c77b005d197621880fe83d3182467c8df52a1207a40444357848a42ea152c2a506ad171e21f91828b171e0c3074571823a01622b5d11b09271dfc42d447985ea1df4307445d8efa00ba1fec5550bbd0e963c1869a8663132c2be41998c8a319c2a1417b8f062022006c5431236180c5f28cdb001a128c6818c730cae14a20b2c5c70b860042015c44d1026330c40986a700564b2c081c1030afa059402c41039e96137ca34858081ff1e0430740fd8bae183c43a91cc80bb19d431985df2ae61e0442d402b853a1994409863308ba113435886af0d5219d435380ff020603f40bd8675005e166c14e866508521f244e9892b13b6214c4ec895910da275447188d704be180c33881990b9e0cc405685d700561c0433b875b07fa1ed2015c8d70c0644c41b7840b067e222441d805d00550cc601783310c1e166c33286710bae21d4757913106de092641d833e8333018414e86650cea19c406f817d1cea1a6c07d87830c1e144c23b847b025237fc706417b805e166c21487c913a621b449589d504be18cc338858b0662102c19f85d71112162c301802b0ace3f0c02ec493113500ae02e8693049220ec01587ef113503f6081881301fe097c33a845d005e166c14e86330d621abc30186710d4e03f426987c113aa274c46b886d0d2605ec2c587b506620e5c1e285d7117e093c17c8ede82f7097c31984d30b361f044e9892b10da15dc34980f9048a00cc1e040fd820603fc12f867508ba00bc2cd829d0cca204c31986b10d5e)) (q (ReplayFast.packedGroup 6 0xcac410813b8a4e04ea195c0e9003a0cac332860f101200bc2e785f30bae0fe42ef9059072604fc12f83c717f632ec249439381d200741fd8393298e1d121fcc5d705ea173c7ad88e111c623544ea90e10c6604fc3418314865703a400e83f920b2176c09f90990f6627541958adf16422d74586857f8afe3eea3d9cc6f09364cea195d099003a4d3c3bf81371f7a3e1480083c715c22c0c1958b068bb703a400e80a70e1e0fec84c89a90e8a0e4c4ea88d718de0c541e39201171a2c521fdc03309ae421c3da43f987f203a43d789af175e0fec09f82fe87f703a43d789af0f66308c1fc801d027e26a48898acd161e2b9457d83c70bb504fe82c87c7027e0fec66a85e48f8f4b44a7e80a48f672ebc61183f901d2416402c858109b6165c2db80110f66398c17f47b38066360a1fcc0e9081a1ebc4d78c2307f24fc23d7d33b140e197c161440da0b210322b6c5bf0be618cc01588372c023e2c2b685b88eeb0a945f840e991f203a209ccb5108422bfa074c0e902711d5e54b8a931d3e2aa2388d4b316e91aae54b911315511a4e5ba911316590bfe5908aa915ee2c346798b3282730bfc09c41d594b6189209cc13903aa46cc51e41d5815a0752270c65516b9103602c8f4b0b010ff620681fa83ab075405783c283ab02bc349804f00d60ff4340878309c2075409c80a70efe26a409b91a729291a0612c95b900fa04821fec04f0b62040c34095b90afa34ac25b84de87870f0c3f343f987fa0fe458741d983b22c9a349c13903aa028a340c2592b7201f428c94c302421484349467b96a22c4c7d783cb15d115ae2b58b19161e44b458d456b8ad62cac59691bd15f515ae2d191131d6a4f348968b0688131c2c58343fd8b462efa1fccb2b15ca2cb40d8c42721c106be41d850a82af165c198413981d20bfc09c81570cca06bc07485f30c6646cc01785bf00d606c412f84210bd219dc0e8943a836316fc8d9802f022618cc2f981b10cee56f42f48999083221b4a7f918a83630dcc0d841af835e04e605683fd0b9e19d40ab866503aa10241fc845d04be0f142f981131b9a241c61187c70b3604e2204c1570efa1f9c1fed29b005e19d433285cf03aa10241e283f904be37344838c23186e040a0abce4902ad0bfe05792d082af055c01782ff01d246ca17fc0ad0cea173c1fe868102af18cc2df860f0cca0754213856b0be6044c870960113aa274c4ed8d9f11c624cc4368bf1015a0914265860f084e173c33d85df1eb602ec3b6821d06020bfc19c83f907820a8c07c81570b2e168c2be41578bbe02ec338854d1ab604cc0b881568cf717cc01585bf1b42124a2b5c1af0cea15ac2ef85550cf515ae33281d50cea183c21386330ad6276c42980ad0b9e05f423b83c5081357343da41d588120d1407480ad064602bc02781d510f9102633284090cee0d9c33dc0ad0b9d102633d94370812487233dc0ad0a2518d66cf8c6f1136187c186878c8c6339bc5cd8b7a8a47166c6c7450585ea0c5a20ecb15083a187226bc6d307d912ae2df86330056216c36d8db087db013c09f87b4827317543dc8597027230b4330426798720fb4616935704ce1f121dfcbe3077d118e3c08aee84cf30e42cb859d04cd0e4e3bf949484cf1ed42c0857d04ce132c9ab94950efe4b541c9960116550fb69ab87b90cc2314409cc7af0f660a5409c8580865313745f942f1805618cc017885b001e37c430493111a0643ac34595f70b420a8c25184aa85071a4434686f109ad08ee33c823a8363472c035416987da032489784810d55059e36c85f302261b8411f885a80f7015ca0e4051886e1bdc0f68630805307ac439401d803a21d40d880288077015c8f1402980f6014401782f1003a21d401488190ef6294a014c07b00a200bc1e48463042a19d438d85f30052175c17a803b12c21adc60989c1121e1dec1e482150cea16241948505106e1804265871110b5014603d8463042a17cc2eb82f1003a21d41a287b90fc60144015811312c21e4441b877f0bbe026c33a89b50a46274a04dc0ab0efe19cc01a81930eae265a028c0510b2e01ec23187b905e2007443a87910efe177c03685a3132e026c2c0405180f6118c3dc80510efe1e42028c07b08c61ee4178801d006a21d41a282830326265c8cd816702d256143c8867300a208c493245e38d6e16fa141c07b0bbe118c10a85f30fc61ee4178801d006a00a401d8875068a19d44b087910d6e19cc8fc867b05061e8c07b8d4f13821b64611823f1cbe097a141c58901921604141801089371dfc09b438589b6120210dc83b043618a219dc4311f69027692f809d009d08fe8978a6f0d3a136c240801124be045a115c6e90c69053e2f18e1d0c6a1f02073ce250b263522064c713070901ee014834d06762b2400e87dd029e0f141788875068a00d4339877f01ce2b440c9899700f6466c04d83bf1c0a08fc0fc80c880f700d43bf901f233501ce115807300f50cee24d802905fa0d341238adf0862118c56e87e10fba00ec3ba8bef1cbe1b647dc85970efe2b3419d911311de16048c4869e8eeb275419dc8e305e200a41a680e715a221d417e801d048e2b7c21887dd068a265c059833b03ba1dd2073c01d0fba083c2ea877f01cd1f76014834d048e126c23191da8e2f5814027414f80520d341238adf0e2e053c24d8fbc829f) (q (ReplayFast.packedGroup 6 0x2c9c109914687f32b34246914687ef1fb46118baf2abe0fb6851885e87b7288c59343d1a98616021e1c7c3084e3b0a1bfc4270d650dbe23d89e308ed0d7e3c0801c865f165c24141b191e606c2195c1330a86024448d927481030ebc8894067971a26c446a8c83097a10142948067010243fa16fc54507f10b0617c8528853b1e0c00e42918c062eb2143c78102190a1608a804e82c31c4c0ed816084c343bc00841db8b6e00420d8c4c50e75058638a871302bf004408d858082a717544f0411784ca045a09cc4730df1043e68b90e10dba38840aa8774821b211c58a8b5516ba2d5c0d88aea802b0054086810f05820432087ca3d0539043600a8847260e1f5a074c421078e0bdc189926b11a60b1461183f70ec101f645c82b880df0be40a94033ab8a2d9a00ac10f021a01f40748033048e199400a85bf079200746db885b04be0bdc30083c70a5601bc5fb412b85ee20ec42788bd07a20cfa087c77d00650436019877b06550056019877b0066495c0748247002a0cac33285df0d3601f43a285bf10b6180409b83c90a5617cc01584ab095e3f3c31985f310b61b6c838802b0ce20bd417c82fb0d6a229c087896f133220bc08681ee821f320c73040ed8efa57ea040c3db0bc101f63bc8033806601f45ae80e926e6253456f8b0d16420f1c00a8fff08ad01f6019801501d201f433a808101da1e0c0ed40ed810203a403e85d70cca00cc12f83c7084203b42cb87c513aa235c3c180fc81db040c2c080f9262e026438e810f1e4e096c16f408181d201f42eb86650066097c1e3842105ee005433a85bf00da177c0e68eb5092227544e985cf11ae23b43c380f901023484300885b065e03fa040c0e90bae199412f83c7020601642c084db0b9a0a140af8b9101f901f601980e9002a2464195807d01da020458a952713aa31bc143878c810303a400a8033065601f40768081123204ac4ea88d718de05843c6412b81d20054019832b00fa03b4a93408192322b4c04089d518de09843c640ed9232166c3bf952d16262d1457f8ad102722d1c32a86010f1a26c4476892d0ade4b6203ec07d065603a400a8919006603b44ea88d718de1e340958b15050f19543bf8b16825703a400a89190f1a00cc09581619ae62c0432a96648257098456940ed8b2e549a03ec32b0066040c074801512321dfc2c080f9262e026438e810f02c21e0c12d83c30aa242644d4922b078a03b425686d9036e07740958f431bb500ce019802f002a2d443cc807d0ab2113a019c015052201f400a80330cea03a43328837050e166c15189d513b6235c47188530f06166c319802b0bae1994338801d1012183c1b782f515063abc87a85330efe216c00781eb01e657fa151ccb50b150a1e074835e80fb0054151869a80670cac019807d13aa31bc2ac877f01d2005448c82a3115a2a7203ec37f0066166c195801501d20a1c151813e8067005419580330efe0fec4a286610d920fb412e963500fa1a5a1fdcb45168e19543c1867a87f33e3c05443a98016128c41e418f831e2c3a1bfc01501d20a441afc2a308190cae00a8022854700cc05583c285232514a77866083b7199412f85d7078e076a143c77f218904e609c8b1283b7199407e860f284a234a0c7ccb515c9050e33681f90c9d012682c83c0802b00543be9307009104f656685a30101012600a8783009103c63ab8a9481df0b0c5c68a068093005407480ef0092097c3918665005e175c2ef82f7078e108407880ab014200d41bf85b5009d03c62eb85cf20b20d7418a88d31846444c22687c4809303a400a80ef01e2012405580a1009e04f43c092d1174e096c0768929036d04f600a80e901de03c4081856b13aa367c637818f0f0204dc967878d06be1072078cadf164225345ae9373161a15fc053404981d200540788781026e050c2d180490279063e5698ad72a9226ac73040f181d2416400a85810f02165c09b813d028601264ea8c6f0f1a0b0c2ab89ff009248e454740ef80661ed410b8745015602843c083fb09ae063c3408293051e14842d9857d0bee303407880ef099254ec0ed4217827e41641fd418f8f6a22cc28c4143aa5e2b343e48b0f1f762bea051c35f00910056160832b002a208429385ff031e32046054015865603a405180ab0142085c38787fb028600544d481030c1e126c2b64217814202ac0278745174e096c351869f2c7a13742d8877f0b02500c98b40158656028c05080ab0286040c00a85da8287013c01982590d020eec2d8821709be15f2051c143014603a42eb802f0cca0cac3a280ab04be4b4402783c7050e03f491583f911a5050e07480a30bae183c17a85df0be600bc4048665003a18cc08990e11a6a27544718cdd018218cc87089d32c4a21b44ea86710b7e20dc2f48bf111360a8c0d285490a8e36241ca40a3865603a400e80a315be2bdc17a87fb0e8a0a42051c32b01d2007405181430e8a4264148c0e90156013c968829101420f146df90010ca204dc1d484c68e8b53e496541438656028c06f80e9003a17545698acb15b226aca438acd0d7226c44d789bb11da308c42990b301564b441e2803308ee59d484c87f102860eb2051c0e9003a1a0c3a29099020615ac4ea88d71dfa028a3a2c0e9003a00cc05146839f722b2c56389ab07950fe661186d9269d0e4ea43891e8657) (ReplayFast.packedGroup 6 0x17fc8eb8004821f000c563801d0a4e14dc56e8adf0fc217542d894c12322521c3e189e10db2434c38b9098820720b48f582eb005a1a9c71686d90d2e060c39740df8896048c55640a7941a2b92041c3f101bd005e41686ff0cd6149c6f58a4305c6013c0c889c30bf6076a00ac003162a2d6c0c68b9a800715ac00b8e49002e020c00a84030006043c1488ce7014e17cc2638c630f6a00ac31985bf106e00bc08186dd009a15b40dc89d3189a21b424383570d19043e0878633106e16fc0158675000619dc00b802f0b360a442f984c7028a345ca4280ad13aa34542e78d2f04221554181865a835f14c429982fd034e0ccc19a81e303be02dc0d741a7885e10b442e8865044e1ad209fc1bd043d013668a861f2a7204fa00bc04d0006005400e810f0cee175c0d3880f1986005c34485bf0be614f412f81c51e2e0f140eb41a7821e000c00a826d0f3605140d3872325962e9c055869a84db043c2eb80030cee16fc0e2802f0cea00ac3198837052217cc26381451e2e34544b18cdf17fe25ec2ef877f05e1005e00b8014821f005466180a681eb1fac2cf86f11b1d0136148877d014e01341d985370b550136053802f028a16fc00186770be6175c391810f048a01342ef81a7022618cc78b953917e1013605385d7005e16fc33a80030cee17cc02692dd0c6501360a280a700061c8c00a83f3087e37bc1b440038522029c001845d014e03d431985bf05ca04dc02687b9014e17cc2b5806d028a3e2a07ac0a70be60b9442d86e1026e16fc02680151d8e44d43ef806d0f8227546cf826d0d4e03d2136d30d0029000e05385bf05ca216c3008137009a177c30783b70056000c01783c90a56020c2dc85d68107020c00a4003814e17cc172885b076e18cc36d802b0c1e04dc2df804d0bbe19c4107801508ce1ee42b5867500da051466f8d8700a2521446089d503d609b469782d3294a2314464886f0006303a1dbc0152552013400a91350d350b96053801505ca4f1401742e5814e16fc2b583cf005618cc41b86730cea01342ef85f3002a337c4ea8d9f076e0e3c01a80ab009e0b946f98622879f19cc2b58015076e0e3c01a80ab174e013c28386a10c9a13221dbc69b009b0134148ccc30029085e0c58449093d037e240849c809b17842b5877b0f06029c2df81a7005e18cc0a285f3002a183c3bf885b026e30b426b80df0f6a01341c785dc834f0514053802f002a4aa43c1860f0efe216c06fc015185a029c2df85f30f6a085c3538da104be258c6118cba81a30c840e38316814f029c9e28014814f03442b58b51269a02b406f80d10ad6051400e80a7034e034455480d10ad60f3a133cfcd0a51090e285883b0b5d08e60dc8504821f005421f90bc81bf15ac50e40d18ad6287406880ad01be0edc00e80d1002a30b411c40df81a202b406f8aeb021e2c04218856b003a1acc0468b5281bf0344056810f01a2037c2b58145003a42645c689b1135e308c5d78243076e39b42cd810284872ba457f802321a610c45cf85370011043e06880ad021e0edc00a83f301a2007411cc56b028a08e46768822847315ac5ab8145002a0e3c3da86d305ca0a4c01a8243047219cc0ee93bf0915043e06880ad076e043c5aa8aeb0ad63dfc0688145003a099c2638ab92602363c4db92d512e64d6c7a342678ad6051400a838f16aa0fcc3da80350da60b941498243047215b4328867303ba13cc4ea410f81a202b41db801d0ad60e7c0a28b8d1362320c43689b7133a26bc611810f002a0fcc2b582670f6a10646eb83bf17521c72087c65f028a2d247d6955b15a235bc5f88291033e043a226c16502bd0ede06881a7a5520052068c56b203215ac0fd856b194a1134743856b028a2e344d78c2301a2069c133843129e9069e5d78c2315362bfc2418c25095503462b590190ad603440fd413fa1c21b7420c835717e103462268e870ad605145c689af184626dc4ce89b110da320c068813f073e131c00a81a70b6a099c20c8ba1217602bc1db45b59692556c14881c3083b06f408741a7a2a62af2068c44d1d0e131c2b58145002a4c044d888d501a22d5c55f8ad91066364a068c56b028a113426393011362320c09f80d115d62bbca3f8ac681a311342b58145098e4c044d88c83027e26bc611886d0ad607ec2b580d1002a0fcc2638145034e1ed42b786a7157a3d7456b41a78b36107468b82f5080a2af209fc015034e04fa241cae915fe32ec5a3415f8906057a226c56b028a008c0fd85e1003a113480c8b8d135e308c2da8217020516d62b581450b6a15ac0a284d704d60e7c00e877f026e4efc4568c5d136226dc5a58ae91692556c5a3886d133a25cc68f810e889b15ac01185e1003a07ec0a2877f115a26bc61185e9042e11322f4c56b028a04fca23859b15d22bfc7928b9e889b05143bf944720b211322f0c755002916d6736859b0b69176e29786b48b6b28c457f457f95e22b645b082f51d4115be68b815720c515b6870841917521b4a2b5ccc100291546ac3868c8a93041c2bc45478056440c319454583d6094c439451f9e62286449644df8ef62c9a090c121013113165d5851e8387180c35881c30c3d12ae3bf8b24894f33645754491a28e0c0a239ccb501fd006e00d8d8513d1115e3c09230889f20243e1441d95ae2e14568440d85ee0f1c2538cd287f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d5c5ad89f70c4e1a9c0c6867f01be19443bf8b270a56168c01182e30a4e2c549a480e904fe13ac2728ff3198d03a64788b15157209ac0e082ed01d244bc580427f8b4614ac50886c51c46163c4c289c10e1a2634aee883e81bf000c5ad89f70f1a31bc06f84031629037e0018b5b031a1e344d88c47125619fc4fb80df168a166c13f852b079d037e1718b568037008400d800316f62b1462989b111aa071406f83db8ee62c8206fcb750efe0b8c774401b8042006c06f848b098e198c4f3808d0baa0b8c55883dd17ce271c4e089cd11ae24cc6378c23121e214caaf84d7112223141ec808502ee010c0c085570efe0f6a26bcab12abe189c43c898d09921d0c37f877f156614ac2d191472226155c8a28cb5055a1be420c8aaf09fe3a34062c54d011603120bbc8c512760ae4042858f02ee049c2ad852b0b4615d2264d55f13ba21242148bee8917189c3c68d4b136216246238b9b03e62adc2458ab0897320b4a71800483e7352c2c7878d1362320c8ad858d188e3eac1cb88cb11562e6c4d78c23136e22d446a81c50a0a07ca06fc003003625249e581d48037008406f84b90036198c30a8ab113ce1dfc559852b10d640e200dc6c10d86189c3c689b1135e31bc6418c4711aa24ac02b8c231c46006c19082b9110613241ee82792abe283421485430b4e363c27d8d1d155a358408387830af214ac55944c98d861b043c689b1188e388c1cb88cb115626bc5d78c23136e22d46418ab103e6112c23f44b9800610b6010894927961e344d88c8311aa36121c9c7812a8d037e010862708ce0e4c3c68781136226dc4d789b91906311c46a88b518462ebc4ac801b085a1b0c3608e2301be0c8423f8aad2ce6150c63e85a709162adc2c485eb0ab2283a245c2e3157d11fe361878d1362311c71186c1072e232c16b833f11560c8435689af175e308c4db88b5190607140f9821f17ba59cc0ef87a10a8620ec2d3883e885b000c3c689b111aa4f2c2828af48727131c128c77f05c6008a0f9c1c529ba0b5c10f81f30c0e188208ac13106350086001862715ba27a45698adf0f022b1c1c9820f09721c9c35b8b8d136226bc6238c230f4a09dc0108467084e32d434193b90f86165c36c857d0b02057c08a811d09122f04027402184ee26cc35b8b8d1362311c3d28131135e308c8e18baf136e26744768c830cbe00842c88251091509de4d986b7171a26c462387a5026226bc61191c3136e267432f8dd90b1a09dc190848b2abe10b213bc9b30b1a2e344d78c2323862ebc4db899d136224ac64186b70cbe09ec13b91ad1a1e1cdc3b4876b0c0a434c216850b12361f6445484d908fe0ccc19b87bf1da512e61c98ad90efe2b344a384ab8cda073a24fcb9f0d1a09c443340838a4a0644041448b8f1a26bc5d78c231362320c1908867114e0bf42188a7321460f9e52c81f08727000c3c08ac715be2b4c4f48add1556198c62989b1136e26bc623899d18460e4c35b89b3059a1e9409883e729b62e5465a85d913f50f9e0018add13662aac62989b1188e1adc3d2813113d22b7c16689af1846470c5d789b7133a23b46418663004217542c8878510ce094613d8624804304c435b84870ed6180c30390d3085a221445d88f5126e1654022825107ce10c40108eee8727000c5698aab18a626bc61189b1188e320c3318781158e2b7c4f48add15b20e4c24f8acb290e536c65a87c318ce51742cb86d90956352c3d293b90b02045425c94d3090e0c840cc8c7f09160a6422644b99f7e38b424444ab975e308c313818d0d5a1b0415c898d0df20a64851815f2131127e001839315b22b4c5558c53135e308c4db88b51362311c64186630f022b1c56f89e915ba189c233849f1a961e941e2813109561e145688ac90b223874433827b0386537456b885f0dfe106411f8e2d022a429440144ab80062b745698c531362311c3d283c50cc6352c56c89af175e308c64189e90c4e175441684870ed63efc30190d321461bfc42f841908622b2411f86a91c5a1054008819124b9127e0018ad9175e308c5638ad315ba189c353818d0d5a1bfc11f8ac9213210c486983ec87272b4c5558c53135e308c3c08adf093e1dfc1c9449f80062b645698aab0cc62b74255849f1a9512ae001846715a62aac62989b912b226bc61186630f022b1c56f89e915ba063436084ab189612e43c28ad11086166c70e812d055a1e2225ccad90dfe1a9c41684828957000c56c849f85c61702166c9b30d6e2e344d88c470f4a04c44d78c230cbe37644228c130b1a0b3443382b90fe2557c25e42cd971a26dc4ce89b11906197c1668f2f0e79122e3c689b119064bf2243c1310c3e534c13d875085c719ac94793fb006e1c2425c8deb05c60042241c5270cd61d7222ec83708f22262224c3e3038e414a216c543045631f47f04403941a014a1f9c06122ee06c21e7c77f164d0c9e0df885080e71e041938072876f1bfc11f43b3864e47aa1b4c0350e66146c2888e16864f0bac1c7832686af0f8c0e38a62866b1bdca8d42f1824a388c71685b10e921602172d13110dd0a467c7804b0fc2311c7d5915900ae24ac2d18e2322260ae44af883d0be2128c8be426d87ca4002113c9b10e9e24b2108c58103c70454716874883af16c429391690bee160441694c2830735e4496414585ea3ca2091c52722d2) (ReplayFast.packedGroup 6 0x46600187270b05037e001803100362d6c5c689b119061c9c4ca802115864ddc78b86af16da016c353800315863d745ad403180620232029c6bd0b1a352a018c5d50036008402980a700621dfc58a89f70042189c59385a30f022bac3378a0d084e276c46b885303fd00c6010801b0baa014c05380310ce6026c54e877f0701029e32f80de80a7000c00d8b5b171a26bc61180531eca000c0e04053800600c4339809b024d00c62ea801b0e4e008441481ad0f1a37644d889af1376311c611885300a6388c11080df157200c473f803d162a4d240a3858d0fe25742018cb0113ee1e344d88c470442388c4d78baf184626dc4ce8dd90baa119c05381191a961e942c683c506422494018907d0e7a08ac162967315d610fc3bf9109140d04664fb86a70d7a0ae4190892500623a9425e81412ce6485c57584892935029e00189f7135e308c4db899d0e4e2d5499e8f7f1a2e438405383f30b5225d206fc78d1362311c1108e23136e26746418dd92c261adc4d9915b0b1a0e5c19088cb124a00c43128fe10e7a07141634053800610b45ad401b811a006c5ba877f1666014c25593dc80a7000c00d8b5d16ea2dec0108ac505c62c8410c8a168037006c02940c98d5e016e0648ef080a7000c06f8b1b13fa2dcc010878111d22bc200dc05301be006c02d808d039e1abc384866d0956149c07485b3002207f417081190f020e6c2608240839f4ee433684ab0a4e1e044d480e90b2e16dc2d98df700221a9c938818c81d30f442fb405b839e014a022c003163e280458593cf05ee0f1c5108d771d6a2894a9890c308ee0a844c888c505aa010402290f51ffa016a029c00301be008431380e913ee2d6c5ab8b1504fe2e6c4e389cd11ae214c029829f884e07fa13fc00316b60a7c2f6827e853f000c10c8b5a81d3000c06f802101d2131c5b98abf1636221c3c640e981be006c074808c84ff1a9c0c686ff0cd61a7c521875f055e0bb2074c77f0baa0084074821904de198c5588ab30f020f7455684272cbe3902137c78d1a9626c46418c4722b62f9c7d587a504de2ac210cc6a7031a080637f869f0cd6149c241876104024762074c00312924f2c59881d500062c7c4a4878d135e308c5d780210a1a26c435380e92ca61e0457a954705ea32d49ea911481d31bfc064912f14de076c3ad40df81d2037c3bf8b570d76008a0c7d2371b0503d62188a7318ce296452e40df803603a4010808d0efe000c35d89fd01be175459680ef136226bc6418c4710da015c6118baf1f562c1c3c0818f15e21e8c3d282f5214659cc1a884e301ea194404d8aa3179a106410c8b69047f02945d486d68433180c5f686230d221bc40b0c1bf054903d60018c470baa27f402b8b07031e1e941e2862711262da442f80a5083257546f7811d077d03be3c680ef0ca2026a06fc00301bd03a60b080e881bb000c5ad878d1362311c3d283e3135e308c4368d4b0b2616444fb80f501ba092c1bd95d083471a9c1db818c831f1a9c052818c82c31dfc0b08022830b06fc30b8177861e21bc496416185c6000c00d85d50042131c5b989fd28962afc3c681c51362320c62388d511263eac8688b69014a1a9c3d181150ea1029611f912f02c1006e010801b014a2d7413f877f00062d6c9a48b15164e14ac2d181770f1a000c5ad89f7041e189c33389790f02227c57595fb084e21ac6fb81a3129d05de4d78c230f0219ba053c00316b626c44d78c4718462ebc71187a31476112cb39858d2ba2169c37887c0814b000c00d8021014a2dd40c2878116de2bdc30182f5011a1aec5908631138e226c295927c814b02340c780a70f1a086401080a50efe2c6c1ee8b2d0a56168c3c0923115e237dc30a8eae814b1dfc05240b182ee271c46b83d8814b17540c780a70f1a194410c801b041e00843fe83471736271c4e089cd11ae308c42983d92abe05dc05887810dfe0ca471683c30c4e029487182a110bd029620c89a91d1a0292058cb2b0b461e04058417797362704611955f07ba271c46b829f139a214c48789c91302180c26488c502ee133c5f686910de61bc4658913105aa0a94871434784320084053878d0ca2063c00d87fd07ba1a9c0c686ad0c361e0437f832911a60c6a194c62718462ebcaaf83292226217c2258ae48653189c21384291d8604e434e84ed09b9063e053801b011a1e3432886bb01361dfc077409b871e02ac35f809a814f086400d8021136226bc637827f014e27f458d845704f1029e3bf805712562354623866d031e1ab43c080a713de0d1c4f540a78cda3eac7118c23014e063e5cd87fc814f189c0c686c10f020e5c20589931112063c2d180a7200d063e3e082ad1cc6063cad095dd0df214ac04584fb0a9109fe00d808d0d761e043bf82c3071e026a128c66d0d4e063437f91f48433000c00d8b73039f000c336877f1662155c0e78aa683830e4c88941279e422a9a06fc6bb16e503163bf89ce8037000c010801b16b62d7455c80df01d24d240018b5b162a2f9c4e38c6f1382308caaf89cd10a6243c49988d70c4e0f3c29585a32a0a03142c68695099e20fa062c0030f1a2c545ad852b0b46444c2ab93c3018a163c20b85750432049c23e40c58006451c36c85a3055a32d4295955f16b627dc19082b92ba221ec26484ed09fe2d5419480c481d309445ab40df8006)) (q (ReplayFast.packedGroup 6 0x28040f4853703fe2dcc9bc86b31b1e0554077850a83d3000c2ea820f16ca1954300878d135e308c5bd89b712e60cd406f89b114022cc409e8b7326f226b43598d8f02aa0b7a09ec02d27f61a5a06fc00316ca2dec3c689af184626dc4b990eb136228049b28b6d0c32363c3e181550ffe142c48d80df166203be2d7878315ea0bd46fa87aa81bf43ac28588a910da451c0f480a88033000c06f80ef00321edc38387e1256e043e0ff8b328033043c07780df003608bc4d888d5027a2b140e283db045e26c46418b67158a07147a68b75248a015c5868cab136e22d4233882d040600640918b328033320c0e28f4d188e43447d58e23064221644638f570aae006209ec01b0baa491406f80ef021e08bc4d88c83188e2354655813d04323d047a28abe84ff1134137c263048311045c4423f949259cc11bc7832bb108667d58b61157626cc0e290d1022a029c3a8413d803608bc4d88c471f5649146418cab1376214c4d78baf184626dc4b98057027a086411b823f155e2ac417883dd2186292211fcc471f56015c46a81c50ee62be41788a49047b59cc80a42378c0243ac19a87271e8a311c7d58ab31562374c69d895f097a28a44574219962e08dc55d413d83fe491411789b1190632ac4d7892f184626dc4b988b500ae04f430090eb04322abc55981f30405086611789b1248a26dc45a89af1846320c6558f45027907ce300852b125a0bec148413d88ce1c9c02b8abb16060714a6e820308fe07ca087c00301de037c00d924523b64e2456a813d04322b340ff810e844f30044d78c230fc2082c15c83e11eed043e5658adf0fc230044db8973135e308c875804b155626c46418d57175e26744f4867f0f062b1ca43863d28d632d4a2e810f0b52190a10ccac915be1f8460089b712e626bc61190eb155626c46418d5713d2277c5658dd312be04941f0945d1c5a312c20c858f0e92420c0274203905a1abc8b4915d0b66475c008413d81be2b7c00d924515aa30044d78aab175e26945638783027907fe4168122827b000c1cf80df00362b54555924515be30044d88c831aae26ec42989af1846456462387e113d2476c2ea8acd13be2b2ca2993b9027a10848e88750839f14b429786b522d21eb462840ef8006037c00d92450baa4b3c07781410f6e1c1c3f087f90fea2dbc5628ba3038a258c4b58bff175e22dc61792b716661e0c5b3913715ee4d0417a81e7179634dc0a88313043e29fc3768864835b0ae407988b916fd05060c692cf248a08bc71989b113ce224c55e40ef831a006c9228adf15aa46ec60040df8006037c3ef87b70e0e050409180ee8283000c5bd80df0e0e1edc9e5801b15ba4914077814112de19a20a0c00301de23540a283168193000c064412791920b5a077c00301922cc206fc00300362d949e58ac327da08ba064d28f27c1006e3bc8003003608143db8707014b1aec171401b8ef2006a018c52b27c5008600182268037000c3138021003600c45bd8b5d2c26197c35b89b3171a26c44db89af1906311c02b899d175e08843d283e5014a139c86894d31fc21cf4312876b054210943c082d315ee2314199806911f6054421e40a580062dec5c689b1188e08844d78baf136e26746418a030cbe1c9c42b85d51126584c35b86271eba1e0457b82f5009301242cc873680930e5c4c98e1f1082380c37e4031811a029406f803100361c9c01081ad0282049c32880491602015c07789d3039d012600180c92baa013c14a825d051e0a4c11e804881df006c3938127093605044fb80a501be00843138057150e24244d889c701de1e0446b8b15053e27ca0e7c6a70e5203243c093a2824f05044fb81ad00621754052820f01be006c010878d136226dc4d78c4700ae26746118baf04422c04357805b0d4e352c5cd87a507ca1e044fd8aeb2bf641f4093873c8283000c01881ad0baa029410780df00361c9c01096130cbe1adc4d98b8d136226dc4d78c83188e26746118baf26be08843d2848707ca27ec7f0873d0c4a1b6437486e7058a0b640dc8a27118a136c25e884b028259cc045801122f2080c9dc844708bd06b62ea80a501be00c400d8727004206b43bf81cf13aa274c6378c4701de00520e7c0030042006c01880df014a17540d687271efe1dfc5938b55267a345c8708c610b2e16b40e7839f0afa132c0ff89b1188e21b4345868f0c22088415241ff80361c9c0778286839f1e0495241ad80061c9c99e820f2c26197c4d98b8d136226dc4d78c83188e26746118baf26be0884992848706a2224c3b584e71fc21cf423181278dd21b9c16c90d3104d029604680df0062006c01085d5024e000c414878d1362311c39381ad014a2c04357921700b61a9c5cd81cf1629029600185d510521e344d88c470442320c39381ad0d6e26cc8ad826f0f4a0d4427390d120fa2abc36c80a5039f289c36b84db038312045d44127800620a43c689b1188e08846418727267a4c94116935f07ca27ec83e92fd1efd031600180c481bf000c7b2800301be4be208cc0031ec9037e00180df041e00c400d8b5b171a26bc5d78c23136223b446a8c830e4e265401086270efe2cc463081190cfe049c58f87f11ba6018c45588bf03821abc3c0805b15ea551c35383e7150507060018b1f16164f3c2064127800619cc3bf878101364ecc9eb8419047d) (ReplayFast.packedGroup 6 0x20647d587a516062d7c1e284450efa2bb417a83bb0092098c12e820f2cfa0bbc50587188067000c5b285d5010e205401989a70282019e29385ba808b1dec4ff40339142000c0438b65031a4b3c1e4924515761dec3be8b2915da14aca9b40198006175400d8019041e011401987b7026e476c3c689b1190632ac03380a916ea02c40539598815318043c689b1188e3eac64186b71366516c7a687a529a606fc098824906a1029e00180670baa1edc09b878d1362320c655889300ae57944d7892f175e308c4db89731e822da4053827f00061edc09b878d1362015caf285d5190632ac4498f4116d223548f980a907ca57c462595d9022a06e4161874b0326032c5c840a98f1a26c48ac8601188e3eac4d7892f184626dc4b988d514920ae419f82e5125a45f4257806e814f000c09b87b70c0243ac6238fab190632ac0f98e23047e4d42033c0030baa1edc09b878d1362320c655889300ae57946238fab135e308c4db899d041e2d845b38b5f2c261adc4d995990f4a04c4033848713f63f8439e86d905b2289c46284db10961204746808a80cf000c5b087b716ce175405340338006011400c85d50036019c38380330caa18043c689b11906311c46a8cab053e02a456f8b2100ae18c45cd8d7d161a1b0408781e30ea21abc2c095f10d2e16cc57b84510021043e32a878d1362311c5cd86c10c02320c14f88d5041e388c01c833f1156033c5998773037e20ec0c140cf8caa1e344db8973136218042958f8f125a0bd403784af1b960aac0f740a98caa1e344d78c2313621c9c10785d5015202c4565805711262be458c86af03c616042cb85b30f8a062400840b18caa1e344d78c23136e25cc19a89b122b218046418c47053e26ec42980b1029210aca2e87cd06dd02c632a860121d60cd4524806307c2232ca958c4a815319543c689af184626dc4b9860121d60cd44d891591906311c14f892f175e089c56581f31c462c3c11e895e8067000c0338707008a006400d8ad516ce2c5c054890913621e343288527006602c42d885f702de4a343c194768163149c58b89ff0a3616cc06785f728ee05bc94640338006006c0338707008a2d9c05489b10f1a194458b890915aa0f744e990c311c21c9c00c820f006602c433f878315da51dc17a83ec816317540c68b5f01622f9a019c0030a4e2d9c3838b2913fe168c01a851b00661afc74891908153006c56a8b1707ba27e42ea8c4700ae33ac7d58be71a762c0c5af86c101521d4435781250d2e1c5a054c01b15aa2c5c6238be711aa27e4393810f165202a430d87831a0e2bb2054cc471f5627e45f386c11c46102c444803913260cfc19088d507ba4554675805712561e343b989af137631bc0df8c2310a624d441d90c3085224b46b482fb00de169c054410f988e3eac5f386c11c46102c444803913260cfc19088d507ba455467580571256168c295892d05f601bc05481078c360c6a054c78d1b1e26bcaee8c23020e1ddc268857880cf02a403380190522043a06fc531025502a606f865500ce00640548044855f382c18e429f8d861e9413d861e852b195460089af184626dc4b989b10fc2040c1eb8f768207311c3f08e890caa1804875915912be1e3c89140df80ce00640ff80de81531f84081878c80cf20b414a80ef052a006c02280670fc22d9c32a8b6f15be06349678019053e25bc001853716de2b7c501818d005a47ac36c86391cd21b544b1896b04d625ec61787832b362fb457b80a9099e0bd44898e1906410a7e32a8a03190621b45fe8d6f037e00b43c186d915ee2fb417a84cf053d06b641681ac853f235475e8e1904910a5602280670fc2006459982918aae0ecc55441ada4be207a033c045031a019c32a91bb0f19019e0d6882d01de006c5af8b6715aa27e400c82eb105a011403389b113a61e343288deb0db20a3eb3187c080cf4b3c41685d5188e21b4449822d0ca237ac60486d90e4a2fb414c856700cd06b6022818d00364b3c2ea81ad0caa352c3c689b1136e26bc6418c4712e6308c4978cab17fa534c3d2827b06a20a3c56f889316dd0a3e32a90eb07f207cc4498b2a835b006406fc01b076627fa033c18d188e21b402b8f8f125a3eac1168e2305f616340d640458006006402287b70e0e037c0ff8066850f000c64186010caa2804285806f03d324b473e883a81bf000c02287070f6e006c00c80df12de320c001821916c9037e0018b6d00362dec9b280450e0e1edc3ef8b650caa006430c806701de07a406f89d51b3e086690d91ea83d3000caba8f2881bf037c0f491eb0d4e48eca9c959a83d314dc32a8601092a245c054d1eb015212cc353896309aa3caa077c5b122d1037e00185a90f9610e479440a99a7a47aa033c00316620ecc9f040458006006c5b286010caa2dec56e8a010032083c2ea878d136e26bc4b98c23066a43ac06f80ef163e01145b993790d6637846c78155084e0b04033404580062c7c32a878d135e308c4db89731362235456e8a010e4e44c40548b3103d216c4108804483d3000c58f86010caa43ac19a8add1402557c285883b028b051449640a98c0219543c689af184626dc4b990eb066a374c32a878d135e2ebc4db8973136218040548dcb08de0bd42e2892c81df000c2ea820f16ca1954300878d135e308c5bd89b712e60cd406f90eb1362))) (q (q (ReplayFast.packedGroup 6 0x2c344d78baf136e25cc393867f0f062bdc09a841909020ccc88a84ed03d6023c37d8e110c5104d632a8467026a10f419981eb107604aa09ac67f122a1804393805f0df6532c31c40cf8d8216446a540c78caa1e344d886011906311c14f801b195626bc61189b712e624ac00c915921d6012c0638e2514920cfc023840b0b423874454891512421f146f8814d004614dc0678033025e3f340f794cb1b9504be298858909b215da067c0190caa1e3400d89b1190632ac3008c47053e015c4d78c23136e25cc0638e251492168470e87c500461064233892d021e48ec0c680cf0257078cb17410f8b121e4a067c7832131031e32a878d136e25cc4d78c23136218046418c47053e2ebc01180c704da2924b398f3c818f0bd479e40a78006009c01886550c020064102878d1362320c623829f003632ac4dc8959135e2ebc61189b712e624ac233872715be2b448ac90eb0096031c3b686cd0a6e029c76e85931592369411687a7078a04a409680c903c6327456390d30a861184067889f1f9a083c0e48620819f2b1c3b68aab145a079c19b84a5011e14d2064c5930b3614c42bb85eb098a1362063c00300322b4456f80310caa006c102878d1362320c65589af188e009c23386cd014e3b742c98ac9045a1e9c1e28c2703c60ef46c1848102ca02a626d8584814f000c5688adf0caa1804102878d1362320c623829f135e308c4db89731492168485a8d8f15921234001915915a2195452488671c3a312c56385c1009311340f190ee8063000c0138019040a006c5b38031136222b4600822f071e194411a40318062006c00c8ad500462d1c46a80490ca2491417580a713aa31bc45687832afa08e457640a78036006456a8023168e00c4024924505d619443b680a705321e0c57685d121462ec445640a7803600643938ad5004614dc6238fab13f22d1c31b8e25081600c446a833f0092194492282eb01523f3402b8b030cc60ae420888b90642263c47e88a710da119c0f8824f018e2d7c09781e310be029c20c843b115a51bc192957d031e1742063c7690d5a1a442548282814f26bc5d789f9064223f443d876d0e4e029a054d1311075012629b84670e4e30044d78c23175e0124225905c8093311c7d589f90c6e3894190898f180226bc6118c83009239940974049988e3eac4fc86371c4a102c49580570642263c15c888300923f34453803303e230044d78baf184623f443d876d014f04d442f843b066e023c2ac80c6809330044d78c230b36148c2a785330b120ab437c84fb2bba095a019c76d080900c600d801915aa008c5a380310ca249141758033136222b4021c78306ea17440fa80a0806700c446a8033125a185c18b403193f21c9c60089b1135e311c02b8c23175e18dc7128fab16060c8415c898f006200cc49692cf0c06212c0f1812f0086167c6b4844b29362bb2021d5a1011500ce17a905c8063308c2cd854f0b1204bc41f40278006119c3938019040a006c56e8b6516f61954300878d136226dc4d78c8311aa21b44b98c23175e43ac19a80230a6e00843b6924100620e7c013878315ea434c230849500c63f3449088bf049e00cc33f923b0caa1e344d78c230c0226dc4b990eb066a2ebc3b690d3092a262c23088f71362320c46a92410d8e010c1f483148067000c5bd8b6d26ca18642528cda804f000c32a878d136226dc4b989af18460cd430090eb169e009c70e8f288063000c5b286550f1a26c464188d500421db492089b712e626bc61183350c0243ac5d788ed169e2c2c85a846100c6222445f878315ea4f5c5398eef223630e40f5816c804f14c4143402180062d9432a878d136218040a240198006006c2ea80190792091c01986550092009c3ed878d1362320c62388d51956008471180a91f562c6c01c8b9b11561b0419f881b019e2572010c01b0032091c0198049004e1dec00186550fb61e3430083c9166214ac010402780321dec064802700322064024801b048e00cc32a80a713621e343fa80310585032600c877b004e012400d8019048e00cc30086550792029c4d894510fea2afc59681c50a561df457882f52a6e22643ce9250814f009c00c80490036091c0198655079217546418cab0efa029c2958b2d0fea02a2053c57f0fea1adca2d40278032012400d82470066009c3bd800310322cc42ab8aa700631df452940278006091c0538b7307922b0c9e58031004d029e001874e804f000c300892d13621df45c68af503ce009a024c01b0032091c01980870092029c0c6877b010e180432a824707921df406489b10f1a1fe45878ae3019714ac2dc40c98c0219546418c4717fa0324496852b161e52d459540c985ea0c3c57187f90f49029e02480190036091c01980a7102a019a053c003079200c40018ac3163e180432a824700424dc43be8af5098611ac67e40498032006c12380491142021c0c680330ef6029c4b788e11162119c04387270caa03245598b2b038a32dc957877d12d62b949cf8c2f05ea130c0f386ed062629fc19b821f02a22192064c6010caa0f242958557019254dc95340c98efa4a3c54840a78c020f246418cb70ef61df45598aad0a564fd2024c003003203249f1403380060f243dc85d516ca27e4019813712e22d843c696130d6e26cc02989b1136e26bc58b858f188e015c449899d175e) (ReplayFast.packedGroup 6 0x2d542cb802700822c5401e87f117ce1af4113875102be16044578115023a39fc0dc8a148083000c5a98b5716ba548c5ad87f5171e26bc61191870b2e00045aa86b3083226c402b8b0100e22c9cb11804080e3000c5a98b57026e2d74a9186b316b61fd45c789af1846461c0aa859700022d5420c89b100ae2c0462382210082014c7118dd92ba2470c11b40419c16057a013c0030d662d6c3fa8b8f135e308c8c381551362311c11089b712e626744fb8a8b0aa6389408595d1067e0aa448a80e0802b000c00d801915a62d6c00a83c9010e03b4967818d004e2c543fc8b9b138e226c29584de804f006400a808700364b3c076802700060f245ad8087031a2c9c295889b138e010440b8a070562064ca6086eb0da901060018b5b168a268c6fc40278ef60056001801b00322d4c5698b5b16ba1f84038808b004e084c9678b55031a00544e489c11302308c34583fb02ae37c2013c0030032022c5938071004e2d6c5ae87e1003601044d889d30a2a281c29387330a36143c284857d0b4643ec3374041800619fc00c808b164e01c458a80270baa2d6c5ae87e10e4e006c5a98ad3188e2f9c3538041180214543288a070a4e0da2020cc47198e2f9c27587e1135e26ec6118853223e374c1968543097a24fc44886c50082295c2ab81808117000c00c8b5b00e22c545ae87e100362d4c56989f7011626c44e98c010f062bac21387bd0c5a1f0a045c003003201c446a87830ba501c600c8071004e4a3c5034071800601c4013882d00322d6c5ae87e100362d4c56989f70116084c9678b55014e274c063d6631be1029e0c68c4710da388c1168a3b0d16163419f84d50ace01bc496409f8fc230046c78d4b1362158ca48408b83fe009a03ac82d055d01c6013801900362b4c0218b2700e249141d98f7c80e3000c4168b5b16ba1f8460089b100ae2c0402482132cc6363a024c1e302560e1402c4043905a03ba013c00300322d6c5ae8ad3168a009c58a93490086162469d8023188e0122021c00300322d6c013934915a6008c0018b15168a2d6c5ae87e10092311c02180148093000c58a8b4516b61f844e9878315d619bc2138f8c8087000c5ad8c4700ae331c580839100922baa013c02300322d1400d80270ca249140fd803385d6010a013c00308ce00645ad8b5d0fc21c9c00d8b5315a627dc60089b1135e26e46238c2312b2389454580270a46166c2c48df919ea595437b8a1109d217ac2ac8070804f000c00c8b5d16b61f8400d8b53180226bc6118a8b15a626c402b8b01175e14dc233872713ee00cc0f1803124be53f457595fb004e0424869860b0c1a150c04586b48067000c5ad8b5d0fc2084c5aa818d1b1e168406e403183c6526a013c00300322d6c60089b1188e1f8400d8b5315a62bacafd802707c61e9413e8bdc804f000c5ad8c01136224b43f089af18462a2c0848baf21a611847e684bd1122150c44f8c471c4a26e44ac89b712e622d446a95d110ca164465f84e9004e072c28240279342079c11285eb066e03940bf402185ea180419f8397107622fc0df85448033006451e80030032006c102802710ae04dc66691db0f1a26c44d78c4710da308c5d7802116ca2d8406780571f56389435b8c1319a257943d283c50ade2d7c018844d004500c603a829904c635a428c967315d90086001801b004e04dc00c82050f1a26c46418cab135e308c4db897323b6333442b860121d60084b2c8645006254a46c787c325de1e0caa34031988e3eac712895e8043000c00c802710ae006c09b82050f1a26bc61189b712e60cd430090eb1362476c6668467006254a46c787c32c6e168424a891700420e7c4ba82f5298900860018019040a006c01381370f1a26dc4b989af1846215c30090eb066a33348ed80312a52363c2d084610b3a4bbc2918b730c761f0c2d295e5041e008421882668063000c42b8137040a1e344d78c23136e25cc4d88c8319562ebc6238ccd1f5638945249673143a5762013c0030032081400d802700622d945a38ad516ce2c5c01183dd0066274c3c18aed28ee3e3465a403380062d941ee8c4700ae371c5f38b030b120e440c6804915d900c600180270032081400d86550f1a26c46418c47195600c45bd8adf16a22c8402b8dc70c622c342c481e300b2160426d8033002205ac48e4033800626c45bd8057161a0f7487785e715ed00c600182050caa1e344d78c23136e25cc4d88c47190618040188add15a22b2c14f864523462922018c003040a00c45a78b1f004619543c689af184619142ac85370caa1e344d78c23136e25cc30090eb175e26c4019876d014e109c3e1809f2229029e0018f288067000c0a2403180461c9c01886550f1a26c446a8c471c4a0f945898c4b0162071408a40318caa1e344d88c470c02320c14f89af184626dc4b98c6f149200c4589842b126900c632a878d1362311c3008c83053e45640238921135e2ebc61189b712e62924b39805721d624ac2d086451b1e1f146f88b1915f22b8c36c8419029a00c4019812f1562114422640318006015c57c810f03c62472013c0030032081400d80270062029c0638b510e4219543c689b1190632ac4d78baf1af204d47cf81419c3e07b40b141358c0219543c689b11906311c14f8e25019e0e5c4c98903067e015c73486010caa1e344d8892d0a6e)) (q (ReplayFast.packedGroup 6 0xcca08ec43f193a37bc08e40ed82da17cc7d586710c6e3894190814f01fd00ce0368205005e175c0b680ed04bd00a600a80270bbe01b4102802f0cea175c2df816d0ce200a431381fd04be068c01e8633106e00cc4e389c11b3e308c8d682ad0f8206fc37887810c1e0bd46ea88990a8614b42ed40338b7e175c0b685df0c4e068c01e8633172620dc33880eb0c6e389415c803313aa274c6cf91ad037e05da019c16d0b7e18dc2eb85df0c4e068c01e8633172619c471282b9006603fa01ec7270cfe00f44e08c230f8a106409585890a560d1a0d1c16d0d4e00ac0d186ff0b1214ac244869d099615cc49588d113a6272c3e28c750f4d07f6102802f02e7175c0b7c16d01db01ec07f40298bae05b4338885b0c02006c1cf802902c218cc007957313a6311c0764161873e119c01e89c118461f1420c812b0b1214ac83a80fb85ea1e4a01ecdf9009100a61cf860108ce05b4338802b0052270461187c5083202a409585930a560ddc3c9402982da1b0436186ad00560e7c30086711c4a0ae445c803d0c1e0bd4028825301f627544e9889b10de06fc01440fb9516375425e403d9c4a006436086c30e4e00c42c4803d0f4d02a6356839f0e4e119c054812a804f0054013808b8efe08d202fc6b713aa367c730404783fa1c5422082632155009e00a85bf0116009c24940339c3a092c3e087c30b3e1a1a013c651040a00bc33a85d70c4e180432b86770066009c0158633001e03ec1cf8047138e27244e08d9f1302308cafb8a8b1be2446c2d08623038e0582023c39f0a6e05b43388fab0c6e38941cb8047064222fc48b805f13aa274c697886d2bee2fb483c8c7309ee128c259405f951637c488d85a10f06150c21b860e804f173c30085d702da19c433f805f01f60e7c0138df9045249dc4e386f50dee18b447089d311ae1e0c30782f521a60cdc2858543016a086c45d81bf10e20c4c138825281f7175c0b6825f0b16018602b88e1007618b4539405f8cfe195c33b872708ce05b4338861b06d2097c013805f138e270446b8c23224202a202fc59b02da1624338836904be1b0436186010e4e119c71287a700320f1403888e30152274c4ec895900be01843c1860f05ea008444d405f8ce21c9c0b685890b36017c07d85430bd605bc071882b0b8e183a02fc05f02e603ec2f540a98032166c2c486c10d862a2c15680fb0152150c4a9950e80e3255c4ea8a8b055a01c21b4c6c10d86015c7f189d300322a2c85a878f0c5e150a1a3c90f107e05342ba408b802a16fc04584928007000c3e940f7800603da194c00311fd0c7600195e4862f000c27743158006125a187c0031ec10bc600195d4800f000c00340eb800603aa177c00310ad0bb6001861885cb000c74242e180064de216fc0032bf10b5e001879485a3000caa342cf80065962163c00310610b06001891c855f000c8c742ab800647ca154c003130d0a460019632850f000c3e742838006594a13fc0031071047e001811e84fb000cb1b427380065672136c0032bb1099e00191da84af000c6664249800625f2123c003082508fe00187da847b000c977423980064d9211bc0030f6d08d60018790840b000c102421f80064df210ac0032679084e001936683eb000c9eb41f380061cb20f7c003279d07b6001871e83d3000c38d41cb80061c1a0c7c00314010626001867c8307000c5b64181800617ba0bfc0030bd905e60018af482db000c10a416b80062c7a0b2c00315b9058e0018aa682af000c5b9415180062d920a4c003169d051e0018b7a828b000c598413580061b52097c00316b5045600186d08217000c56140dd80062c2a045c003040a00bc33a85d7042a19c4313808b005618cc00780dd01da042676789c681db08a45c986010c6e38941cb8321117e03842cb859f0b4215f42a184cb2bfe2fb415492c512fd03866f88d8713a641e4a3a40dd8c020bdc02b83d3007626fc4b789d314c643ac67c8335216a06fc294408b800600bc30082050cea175c10a801b004e022c4c18df88117000c33a802f073e19fc30087270a6e119c10282150ce21b0404589c71382272c6978c2312b243ac19a80a901ba12f449d80030b3608542c4873f0bd605e42ae40dd9c3a162a054c59b18461f1448786c10d86162402380191242150c70e814d025e1e4a045c003042a1b0436186750b1200bc39382050ce238943d38019007b0cfc2cd8601007a25544b789d321d60cd4038c7c501f6541c2a1403d8c02320c0f488d519060c3c6c240278256078c24085c30151006e00186010bae0854338825f00ae25bc4e990eb066a42d42a18fe3059e00663618a70802b000c00d801913ee2d6c5698b53002a2d5c09b87f5171e26c44db89bb188e23544b988530442009c1e480531c460cfc2058321112a00f42ea8041162a4d245cd872b00e22c9c29594a500de4304189851f04e648d4168814710fd01c63bd80268083009c3be8003004e0f2400c8b5b15a6006c5a9801516ae1fd45c789b1007a1dec593852b103227dc6238221026e014c711833f135e2ebc57595fb2182201c55c8a53140d00f6001801916b600545ab87f50036009c5a98b8f1362311c5a2877b0aa61e5a013c00300322d6c569801b16a600545ab87f5171e26c402b8b01188e08844dd8853135e308c46a813713ee2d74a918001230e) (q (ReplayFast.packedGroup 6 0x8d412f82f71426015c0dd89c711c2274c6cf8f8901fe434c07a4017802a177c00d801f002e168c0b9825f05c600a637f882d05d619b48408765010638b200bc0170035007e00d882d002a177c2eb85bf02da216c300802900be097c101801f0b1a259a00fc0150bbe006c2df85d7105a216c014805f04be080c295816d06ae18042338671003e19dc0e28cb72a6e298c4b183e518462ffc4978899067e444c88f833500de25d4257917c803f00542ef801b0b7e175c33f882d10b600a402f825f040605b41ab8671035a0bac02385cf1c5a04940c883f1003e12841bc860e80bf05b4300867105ee015c1e98a8712de274c53189c72a1206fc0e7889a805300a400d405da2d6271a023d1eb003500a63538027905a149c8ae93fb03221a5ca024021802a00bc010808b002a175c00d85bf02da00ac1ab88370efe175c33885d502da18cc44989d312de00ac42d8043001e446c67c90eb1a060cd46f885a90ffe142c45d87830c1e0bd42188df520f220ec2a84021802a00bc0458021003600542eb80430efe16fc013816d06ae216c3c186010c1e0bd402880290f4641d44e389c10a6614c46cf88e31a5e308c30f90d321d60c9a014c25f0cfe05b4338858d0b1e00a400f85ce804f19fc0b68671004e124a014c82d1e0a497c25c40278c020bdc02b83d3150e25bc4e98a63138e27048758335038e06fc6cf889b11d6009ca6980de8043006c00a816d0b7e1adc0ff85f2803f0ae402882f50c0200a401088e112de007a014c76f112e24b44738973003f274c86790eb0979006e00a85d70006006c0f4808708f220dc015801f0cea05b41e485890ef6177c29588c308ba23444e089650f5203e41e283d3077a092200dc0150b7e000c00d85f300fe05b433a83c91826271c6cf86b71b41009e17b907510761904872401b802a000c04388370cea021c015816d0bae0f242c48479122241d2001c0150b7e000c00d82350cca00bc0b685d70be626f44e08c23040a00a200dc01b000605fc00a816d1002081401785d70b7e009c05480150b7e00bc102800302fe006c013866500531dfc0368472804f05b440085d7004e27544e988d7188e041c3d2402790b618040b688010cca19d42eb867115161914014806d0bbe32d475a87c5055a1f04013825f0832003c3158b9b138e2704499890f006616242958965113615340488555110100ce0f182c08053199433a864510b62a2c300816d1002175c02380331736271c6cf80290c66003c88d8be90852150c31188bb038e06fc12740298bae19d4332804704be00a415186648067011c12f816d0ce200cc015401b800605fc00a816d10021994102802f0cea175c2df8671003601b42ef805d10b6017c054c9d3188e015c07587a504be18cc35386ee80bf216c2ef8205005e19d41d78c9080bb180402e89d513a6276c6978c4710a6542401e82b50a8610a437b90fd2441017630087271516191465a82ad004e034c2858a671736298c46289c7139a071c0df82d51a5e214c237847d095e04cc0ba806f0a5e164483a401b802a19d4102800302fe1dfc00d404782da19c417b8421119d006e00a802f0b7e216c00d831702da200433285d7008e27544e988d7188e35f42c4844d03c643bc07e40478e4e1994017816d151619140238a671736298c4e389cd038e34bc4298335097a231416a817b21c5011e332802f02da19c4019c0270053165c2cd8210804f1b0436186a70c8a2a2cabb87c101a605d42a186d9057200f407389cd0a2e214c4864003840a005401786750bae16fc0b68671004e01b42ef8029006617cc11a84c70d6e05bc12f87810c1e011c31988370006337c02f835a808f08d40b685bf0be61adc2ef806d040a00bc33a8047015201744e98c470f4a0f140af8e2f0b9a485c26d8bf30ae101763e287c12b42106402e40a982da16fc2f986b70b1203da02ec6d91bc6059c34c8570807b3eac31b8e25064100ce0148015004e177c0368205005e19d42eb85bf02da19c4019862703fa097c0d1803d0c6601744ea89d311ae311c0758fab0c6e389415c81850f02030202ec01502da19d40178205004e01b42ef85d7005200cc31381fd04be068c01e88370c6616fc33882ad0f821bc402e89c711ae1e0430782f51baa226c285852d0a5e44c4314405d805e081403687c102da19d42ef862703fa097c2eb81a3007a18cc338824b1baa017430740338bbe01b4102802f0cea16fc0b6867110b61804019802b0c66003cab991b913aa017e4e985910b26367c62380eb1f560ae40c286228067017c12f86570cee180432885df00da0814017867502da19c40b0861b0152275446b80330183141430740a988ce1f1420c80a9025638941f285930a56270407d8ca280bf195c33b8651040a00bc0b680610c1e00ce447869a8053005401385df005e19d42eb85bf02da00a42f9823500660304319805f19bd03060b685f30d6e177c0368467040a00bc33a867101da271c4e489c11b3e235c4718449133a308c15687810c1e053c7ae8c611baa142c45484bd118a0bd47a086b705b2295439e83370e8203042c991310fb218a4296907481db05b42f98f410d6e119c3388fab0c6e38943d28df905720c841e288a501da27544eb8d9f11c6267408e860f05ea3d740bbc8c702ee1cdc70682d282ef1ba41158a550872) (ReplayFast.packedGroup 6 0x19c33b402988f20f240e2865712223e82010c2f50d6e284c02b833b007601ec21889c711c2274c15386e7252e30940824017802e00542eb80210f0200a2010c0910035005e0028651002a00bc00d85bf10b6195c33b80170fbe072c01680210c1e017412f813d01164c8c0304073890212dc69583c080c30bac29380d90bea30242b0405d8bae00b436c816d00ae10c44e996630f95008600a816d0bae006c010825f00ae274c016837905d6085c34b86330182302400fcfa7003d005e00a885b000a00bc2eb85bf02da19c400b860f05ea017433288090f7a253c316861b0abd017600a816d0bae00bc002885b002e183c030825f003616fc32b86770c0219c4416802d0db204f4319808b014e274c14740178036005400285bf10b6195c33b802f0bae05b400b825f00421994400805d005618cc007831517362fac4e389c1139a235c611885307b2430c3e0911b09f20a9417c80da80bb05b440086650bae00bc33b801704be216c39386710f06020c2ef852b0b4619242e780d3173637dc4e389c1139a10a421588d712663f0c611885304160f6491a88c502660214071854c804320b48f582eb06f210fc14340178a4e1c9c0b6867100ae0f4c4e980170cca20b401686d90f82165c2fa4005802a175c2df816d000a199440080210be608d44de89c711ae1e0407e4021800a00540b68665005e175c33880210f0200540028665005e175c2df816d0ce2216c30080730bbe0174307880905ea057413c852d11c634bca84888a80bb00540178005039619c40b685bf0bae19944008727002e02a403985df10b6097c00d80830b46031c33b81c514ce01742c780190596275446b8d1c818f00542ef801b0ce205b42df85d70cca2004393801704be02a404185a3018e034c6fb8419061d034e0698453061d034e33c85270d4e1a5c537876105ce1792063c6490035017602e87a68153005418b40838d5e078c20a826080e700542eb80050f0600a6332802f02da19c4010c8e90c1d005e17b8057084224244e987c521c61f0c4a790c313220a840e281c71451001600a802f0036175c00b8237004200143bf85df00e6020c30782e305ea097c29585bf02da094401481ad0c6620dc2e78e3d1f42225c3dd8439038e06fc4c0868d054a134c5f640838f020012039c0150efe177c00d87810c1e0b8c00a816d0bae015c4708c2500e6173a002c015005e005c11b802108ce175c2df816d10b602a40158633001e001433b81c5297a258c4b58c2317fe25ec4878c2f1b3a4abcacd8c030c1e1e0c2ef85a30a561f2c4ba814d0aea1e7c18d4005802a00bc054800f0c6600ac2df885b002e08dc01087df0bae0bac00285df0b4614ac041825f01a6183c21f837924be1262002c015005e02a4319885b002e08dc3ef80c704be006c6208481003600542eb87830c1e0bd417586330b7e05b406f80052a66039c5d4813481cf037c00285ff0d9e0afc1dd82eb078a123c11d81b91b6646b206fcc410bf206440c5928500210366175802d0cf245a4604800509020aec5c440d385ea18047d091c50aa2225c0e381bf08720a944c0959a818f006c00a85d702da015c4e980c1a2d2165c997858a8153005c11b801b004f45740c88e2d004d008600d802101230b8c35d801a8043005401086330056175c2df816d10b6003c0488677038a32dc4b1896b17fe25ec6178d9d2bee300c30782450682097a048c021002a006c02187df0106097c045d15d22d247ac0c885b30382013a041c2eb002a216c2ef86330036175c0b6805711c225bc67c81dd251e19e460485cf003e3094307402180361f7c00a85d70b7e05b402182030bbe097c010885b0116020c33b87711435020e37f801502da175c02b88e10cda1e04521860f184a020a045c6ff0b7e05b435382510d3e19dc1228a1b11a623ac32e949e810749942e74021802a16fc0b685d704be008433b81c5143623645e79002804304f400d401f85d60de4b41966d04760d0c24c821701b248da00bc467002a00bc00d85d50bae16fc0b686710042177c00b802b0c660d5c449899913a6007c2f98113225a345c63087370b5a45dc25e88c505b23c5c4b1897b0add007e00a85d70ce2006c2ea85bf02da18cc44989d311c200ac1ab8837003e168c2959113228e0ab436c800f0de205cc12f808b0cee0714a5e8a631f42258c1f282f905f6243c079883c803f006c4168727002a175c33885d50b7e05b4319889313a62384458802b06ae20dc233801f0106097c3578709011619dc0e294bd14c6258c5e783c512f627246d2835109c61a2c34886f30de20914a5f860f2a6e3754296852f10ca310c428408b803620b400a85d7035a0bac33687812102173c307813514f6497c1448419215a1ec2041c5d702da0bdc54389c71382226c7f380fe803f18cc063885a802f005401085df005e006c2eb85bf02da19c400b85f3046a1adc1ab801f008e020c33b81c514c60f94045860f01ee1634190807f13aa367c312408b82da16fc2f986b7010619dc0e28a63078a10fc64e81110775020e0b685bf0be61adc1ab8f4108ce19c410787810c1e0bd407b858d0b1e0c84453807f13aa275c6cf88e3133a05da03fd1471baa08aa02fcc23125e318481540478d5e105490b801109024e3a00fc01502da16fc2eb802f0042005c2f986b71e82))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac2df8601211626f2020c00300be0102010c58d0b1e0ae4427802080db18048458e1a80d31dec005405f8efa002e00b800b0469010643a80148017005c133800301460052001c003003a1e04001801d0efa0102001c00b0ef2000a010c8b92851002e005885b00060f2400b85f30bae05b42df81370c021adc3be877b0c1e032c2ef40038082005c11b800b005e175c338816d00be000c3198113106e029c4e984908007017c005867102da005c11b85f3000a20a4001802f0082175c3c0860f0baa16fc328809b0b9e008412f82f50d6e1b7c3bf85df01ee02ec295858f0b1a01b48a389d511ae238c44d882b00d20344119406d8b4614ac17a86270ce205b436c86e90dce1cc403689d511c624cc44d8fc3219e181403d406d8b461adc3e2807f08320c846f18fab07c6071c12282811399017e005867102da005c11b85f3000a20a4001802f0082175c3c0860f0baa16fc328809b0b9e008412f82f50dbe189c3bf80470bbe18cc08988370176017c3e0856f12fe14e444d405f85ea27544e988e3113621b4b12882b00d214bc5f881a50729015e1f78e288083002c00b82348017002c020403f886a448a016c19d03e1002e00e8781001500666ec805300a9004e0f389b1135e25044968baf0dc6004c19b400b805a006400540318ef6007e2ab81448017002c00b815702ca005414e8145003a1df41708147003e04bc0a88659006225bc4e9827d0a7e1f02018c60100d9007e09781510a7614e44d68d31230d006e3bd82c28017002c0168019802e0b5a005c015003a006c005877d16cd002e00d8031002a007456a87ef06ca2a7c1a28019002e04dc5a986b70016007c21f878316522b544fc85d5002e265c0388c4711261e945af83c51bde028200fc43f0f06064c1928467003e00d416d809c803f1abc1cf86b7165227e42ea8b5f277e224c4cc89d30e6e3184037949522ee16b44ba400b8032006c5a986b70062005456a8365153e005c09b801d0fde1e0c594836308ce2c0c15482f700ae284c4cc89d3138e27046308f8900c2367c46b88eb097a018c2858543132e231445f891501660c640e381bf05b21cdc36e94291822266c049949f00161efc02f401b8062005c00d803f04cd006e00c8015003a006c00f87830efa2ccc2958b5d0cb2180435b8635138e1e9418583111f41007e00c8659002a1fbc1b2801b003e01d47a086e1003a10fc01885d5002e577c13989f7228e168c29589d513a6275c4998c47133a265c1108e23016615342588085036101d614e8014803f006400a801d003e1e0c00d801700ea14ac3be8b0d26e62d7430086b71132237203ac77d0555007e00a80190f720d8c03a401b8792007c0188015003a01dc1b28aa9087e006432c80171272180435b84bb133202ac00d87670e6e0216162925f2211006e01a84150035007e00a801d00ee0d9400c834500023d040188a9d16aa064c01a82db003d01de1e4801506c6006432c801d064a01dc58693731406015c4b78783166624e430086b7150e271c4e48d9f113632847a6853b0a5a14bc0df8703192501de1e4801506c6006403ac01d064a005c14e86e10cb252e4155805712de274c8c394ed00c2318429f863f0c7206a429440358d5e10540084019802e2b6400c87ef0029006600a801d0efa005c018801515b20d94551829d165a265c5b08b570c021e2c4fe8b75006a14ac00c8e5d00e201b6496830d00d901c62d189d3063e025a036cc830731006629585a30c020bdc7538d2111361bd43d689c7150e388c00c4035802e00c456c801506ca2a8c0c9801d053a2cb40558187006a1e2c1a6834500da10fc92f8231003d01be82687c1082a004436c938e80db005c5ba8b6116ae180456c8031063a0a4417b805712de274ca84804b00c201b40df831911b22f3c310406d841e14a43888415145e013a030c5ad086a1f1201ec77b028900ce0f58df5066e02dc3724031943a00b600e8014803f0a14a4d4017802e00743c08017003a1df40188033007a02142eb80170b9e0d74332882d06c219dc175802d0cf2302400b8345105a00741758217003d00f601985d7002e00f4380806d0ced00ce037808500660182037c017007a3a6c036c0850062192400e403da51e00c2019c031002e0d943f780a307662a7c554801706ca1fbc05183b302c61f84416801d153a180432a803d2cc600ca01ec36513ca058c1a2882d0fde0bac10b85d50652224c25d843f15421a9c34b80748067274c50287c08063021434d80850122216c2df806d0bbe19d401785d70ce205b41028017003a00c43808665100219dc3a984f5081e097c01986332b3e55ca019c03313a6311c6be858902bd00ce30080170e4e1914abb87c5109a150c285841908da00cc01e85890a56271c4e089cb1136243c4ac806f0ae617ac266873e806316fc3008675005e175c338816d040a005c00e90fb00ee073432b825f00620b9431984bb143d00c62338601064a1c9c01881610b1214ac08786c10d862704712803d0f4e01c4185889a81230214011408b988e3b7485a8a48810b0a7400b40838cfe284203dc0c3096a142a033c18b105a149c2de85fc80c3251c566405d8aae058a01dc86d06621a2a014cb2919f22caa00dd25f009e095428c4017802e1de400a8017010e00ac41b85d7003620542df885b0052) (ReplayFast.packedGroup 6 0x13c9698fdb22761d1c12340158006001c03380070082000c00581cb0caa30044d78c230c0226dc4b9804b1362320c623829f195626ec4298007002a0a54045801d00c22924056845b0842517200ecb0f164a0f3421090c302a5002e0018007001605142ab80ad02c5002e001800b0fc2001c00e406f80d6000a005c00b000e1722005c003000e002c033c0ad140d002e003800b0083000c05689fe8017001c005803f8006007659980ad27b9002e00a8007000619543c689b1190632ac14a9159135e308c3008c47053e26dc4b9808b001606347a08023015a0074161800306e2550a00ec4192d060cbc3e24015800e2bec00180ad268d002e32a878d1362320c3008c47053e352c004c3510f49001e00a800b000e054406e814702161e0c0bc81f505fa2f5c3598bb30306055c0ff81ca800f000c0059245002a02bc00381cb046e1fe43f087f500be02b45b38a03161a2d745628aa90c021e0c57b82fd03ce013c135801d056634dc00484ff12c625ac5d78899116e0cdc07281ae803b079c300896f12ee24b445b88e7066e03941128223037a20ec5e58f71024d00260ff8e68800f002c922878d136226dc4d78c83116a25cc5d78cab0f06001c5b395e915ee2c345ae8ac50566503423382fd0c02079c6ab8bcb02820cdc69b892d085e13fc252808f10ca142c09f8628800f1e0c00592450f1a26c46418cab135e2ebc61189b712e623b462380150a6e00744d48e63000e019c004806f15da4b941e685651bb9001e001934f0db249140578537015a00fc020943700d6001c0e98738807f2c0c5578b0115f22b84549804b119a02dc0a9401d8f06002c922878d1362320c65589af175e308c00a853700e20074422803f00122aec576820d103a0bf45cf8a731dde169c851813903be02d42a18f330d6901c600189af184626c464192450b6201c40208581286e01ac98b81d304b63fc2038c0430639019e92289b1190632ac4d78c23136e25cc5818aaf16022be48ac804b1aae089a00ec467135e308c4db8973063a2c0c557882d0866048c582400b800600540058151028e00743aa81ca803b04bc300865501ba063c2ea85370f1a26c44db89af12e6308c5d794ed21d61e0c0bc82fd1cbe29cc869892d03d6090a005c003002a02bc03487830016072c11b838305d600747f5823b00ce322a034c4bf00050076a8f80028017000c3c1801500d2002c057801d009e09ac3aa80ad135201c42708b6680e31fcc037807116a62bac03a89c71382238c6118a730c5a4d3a03ac9f718aa46fc2c7858d01060632038c3cd0caa2bb454f82fd00e223844848eef01c611da038c3cd188e23b462a91bf075a1854849406f93de2c5c14a8b14803b00143c1801500d2002c3c689b1135e26ec6418c4711da2ebc4298cab00de2d9c57b8b5d05fa1804798829f281a2dd400e89a927ee2c8405e81eb079a31548d6802080df1e344d88c83195626bc5d78c23188e1e0c00a8069001614dc422800916a62bb403782fd08620f3467583f6801300fc14a8eff15d6540c17e843114e60024798846880df000c3aa8b1680d3083c18e8b0313da2c3458087270fc202c457c801d8caa1e344d88c830431002e001820f002a02b4005805f003a075c09b405f8fbe03bc11b401d800602b43c689b1135e26ec6418c2310a600745b3893924761adc0eb8b74803b175429b801d079a3ad48618d77084211d428082a10b5d01060c692cf27a218746a18b9e803b000c056875503ae5662005c015063a2c343f0800b00862be200ac0050a6e08143c1805f008208bc92289b1136e26bc4dc8c6f1906311c4958973184625646558069002a0c745818ae1161a2abc57f8b010e4e3bfc8ac8d9d1aae38747d48ce50b12166c4af812d02520072034d245040a08bc4d88c83195626bc5d789b712e6311c034806f16ce2bdc5a88939158a0acc30082fd019e3b746ab8d3717960c8427f885c80df4914102822f1362320c65589af175e308c4db897300de2d4c55c89a515d501be62382051d1201bc5a38aed041a033c76e90b505fa428c2cf805480df311c744808b156e2694574406980062bfc05694f480bf08140a880dd028e04bc0a4817903ea19543c689b1135e308c5d787c3216a15640044041841e0814020800b00be000c0568d010caa2d9c1e68b47153e06546d3405f80060f343c18467135208143c6851d136226bc4dd945d1906311c6118853195646fc23a8477236a13ac19088350801010600b8040802b08143c689af184600545ae8b4515d610c461c4015840a1e344d88c83195626bc5d78c23136e25cc623801507aa0f5c02f8b6715ee0bbc5a8860105fa1c9c067854f028224b419f83971076264c2a5405f840a0a545a3859b0419010600180ad29e500b60568002803b03240da40178eaa000a00ac2050f1a312c4d889b7135e16242c7897318462d1c4fa8b5102062d12005c31d160627b45868b010e4e02c2002c3090007000c020801c80070054001805f005d000e00a80690bbe1ee400b85f3000619942eb867102da002c313823f0b7e001436f89bd138e270446b8c231ba631843f8850b1152010430787bd005a341a00ac00b06be005200cc7f1003101a63bf800a80bf1de400540418f02002e00580d500be010430782f510b6005c2f980030cca05b41e480690bbe)) (q (ReplayFast.packedGroup 6 0x6c107802d0f064cec28989b1135e352c6418c23195603d45a9893902332c542538b5481eb311c3d281311906187c14f94d301b2102c7e681a11259039600b801b041e00b4003878301fe4cec28989b1135e352c6418c47184616342c787a501ca2d4c5ae8b151dfe557c19685ca81cb352c2c780b18b1a03d200dc02d031a006c3fa80e50162021c16140e58ef602c600b81ca803700b400d87270136006c35b8b530e4e00b43c1877b04da029caeb86b3084e005c58a401b831a00b40588087003502b6072804b00d101ae056806a80e300b403841119bda0302087c6d9020f29bc03741058b5210e43e240b1831a083c016810316c22d5caeb8017013227f40588b1a8207001c068c0d1012d03fe0f180c71b06113207ecb270b4619ba00cd55f0031016e353805b0429001600282cc81f7001413b404d800a127a001c04d000503d6002834a81e305a400140efa636000a076c5ab000503a60ad800281cf001418340e58762000a071d3090005037e342800281bb30f400140db9fba000a06cc00511190356002886681a70fac00140d185e6000a067c7390005032e985800281930ffc00140c7a2fe000a062d1810005030e62680028183254400140bd86e2000a05bc005039102d61fa80028167074c00140af83a2000a056c373000502ae7308b18813b000c0f1837d0069021600181d10e95004e04289fc800f001c04e8013005a1df4289409d800e02ac0168513013a1e0404cc099059e0dac16f40ab802e001c0168e8700a602743c080a98146577c1b68406814f09b41ac82de8147042c1b68162813b004c04e8007005a144a04ec013000e0274016887c81432a741b58b14813b001c1a2806a81331154590406b8006012c035804f00d207dc173823a8027000c0038017002602465348002811f16cc0ed4053958a0db45544013815a3a1a003c0070ef2004c10281cb00a608da009c0070ef2004a030c163008b155c08c4013802601840ab812f171a26bc5d78c23028e0374003804502f2397c777877f0a820512030c0910026051c03081ef01ba001c062878102f20bf43bf81451a420a0c03d808e8123004c0308007018a01fe3c0807f0125012e05780028043163c2c682b900960082042cc2126bd00ce3bc82368027001c3bc8003002602140228091006602b439a87af136226bc6238c23175e084c992934f1b921022048c003013200cc0568085008a26a400987350f5e26bc6118baf01e21a4c17f855713e2024204cc003000e011400980850e6a1dfc04e84c70e0a1e344d889af188e308c5d780ad08120bfc35b8e630f4a165c1e285810e72582c04c409d80f6001a04dc2c30d6e281a042c0070ef2000c0428013046e001c3aa82f1022a131c3c68781135e02b43bf8baf00de013c12d81d3036e07749b0929f14e634248448b32810b0214003802d002608dc3bf8348812321149b040858006001ca1b806b04b6074c232869e8027001c3bc8003008a01840098007010a023c048802d073a550409a4091800e004c0308045010a149c335802d006e236c04886470ec102460018091012f50dc00140938006149c33580af00de02b402781d3073a03a439c8bc30b6e0a34b474091851a0a2c39c408f800602bc7168200810b000c003801300c201144d481cb015a1dfc03d818d00fe0214355808f0db2000c335806f03f2050ca1b84c11209023e0e5934f176d021603080070cd6274c6239361237e1ff203fc0030a4e19ac05680e9015e01bc2db8069009e07e438481b705ce0a2415e407b80de000c0fc81d1036e096ca1b40618026014e0528006808b1e0400340338efe001a009c08d000f01ec02280130e6a001c1e481370f1a26c44db89af1906311c4b98baf195628cc2c6858f00fe1c1401680610d6e1e9415780851a7e014c70d82fd06420cfc58b80330c0220ec8604085808a04dc13f8b0280c32c1c3bd870a80a72a5470d8a9c8027000c003804500261fd4056801a8027000c02281370f1a26c46418cab188e001c3be8467079202b4042805300c234fc0098b53153e2bb44d982fd0b1e01bc15c833f033620ec86086051096213c53e4013800e01143be81370f1a02144d8846700c20f246418cab0ef6000c4d88c83281a1d545758b2715720bf4009408b8ef6281a030c045026e001c1e480530f1a26c46418cab188e2c0c58090650c0226cc3d2858f00c1021600180ad008a006c00340838f1a3124992407f8efa001a022c04500f7001c033c02d0062058a022c02d000e021c022858700cd01de54a85571b5d01d63fc807188b62c3a033c003000e0f2403380710caa2d1c2ac887680e3000c05681fa80cf07cc0c6878d1a9626c42c48c4716260d4c57f40458006001c03380ad0089019e0018007010e4b3c0c683c900ce4914056877d0ef6281c9b0929f05fa01c491d8fcf12c614ac5d783b480e3000c056877d253e0bf4057804f04d6119c0438727079248ec7e7896312d614ac299853112f62ebc45b89f115662cac54b959b034e079c0728d0880cf001c4508a3c80c30014580829f10cd00fe20f91ae802b1e0c0a240138a56004a005c3230005001e00581cb000e054406e8147025e05ac0f786550d661e340ab89af184635dc36c8239000650dc3658e6700d5001e00a8007007d012e18285f0803b000c056806f0a4e) (ReplayFast.packedGroup 6 0x72c0b5836b07961e346c78c1f136226dc4d78c8310da25cc611833505da43ac88d81550ffe018c00688bb123622ac83c89d10111004e00083c9028e00b40b1801303da017c00f4013800200141e481470472001c0a8812f005a005c08580a300ea307c0f38178800b00b40008163008a0004043802d02c6004c0e5816b06d61e344d78c23010e072c0028147000e00640a285a3004756840374019800e021c0e581470f060b4402587c31c5a043a009c001010e051c009802703d9004e00080a702160544003807502f2079c01680a3000a021c0a3812f02c6063c1cf8c53136226dc4d78051125625cc6118dcb09fa04142ab850b028a24540ff81490b3630e40f084b310760ea2002c007009201da000c0050ef20002002c001000a072c11b80a5040900160398001005a001c1cf8035031a008c02980290026119c3c08e87000a1e346a5808316ba280c5b789b10b1e163430180d51906311c14f40138052014c0118035031a01cc0168007073e21f43c68d4b010626c44d7858f0b1a320c009802507be4fc4611802d00320b0a029c053004700d40c68073000200b43bf805b00e23a1c3c689b1136e26bc6418c47133a308c0098023073a04340698b6915422dbc58c8b2b157a15546308274804700d403980010efe0454011800700de012c02780b3170e5154061808f219101c63c0800080b7000401a877f00e600b43c0801703121ebc4d889af1906308c086874d00021dfc01687af135e308c4d88c83031a2efc055859701521604a6185f8806b0004016877f006a016c3c093f1000b01cc0008627005a3a1c3c689b11906004c1618387005a3a1c00280fb1559016e01a8053800e00043bf8073005a014c05687810f5e144c4d889af1a96320c6238c230b1e004c3d282c300e20f7c00c93f080a701cc016809a806b001c000877f00e600b43c0805b006a3a1c3c689b1188e1e941e28053008e008a029c007005a0e7406781b301b6081a01ac00700a600d413180ef00dd016e3c086a700b603c4897811b02be31a4066402595622c540128b1880e7024c045818d00e600b406e887d0f1a26c462387a5078a26bc6118c8300021dfc3c08e69019e03f40dc81d4812701cc06e80010f02024c000808b00e600b406e887d0f1a26c43c0839d0efe027c4d78c230faa034c0508b6e81bb000404bc00700de02bc0fc9481012d02a60c6802d267626bc6118513014202a496a866e8153180c08e40a195de2d2465c8b2a813f01cc016933b1362320c045818d01562c52045c00700021bfc039802d01161e041ce80db020e001a045c07b000101de0038103018d01ce00080a500a7008c014c77f000100960e180d48037012c38b4001805a000401487f900ee006c0008029000e0f2492f80dd088a2e24025805303d20094505812080a7012c3ef80070ef611145c4802317c60ac2014c01b00021df4014802d1d0e08bc4d88c830ef6281c016877b058650344ff40298002021c0c6801b005a1df4743822f1362311c3d283c5190632ac1e482690b1e16349678029019e06e430f808a8053021c0c687a5000e00b41cf84670ef6035414f8a068003006c014818d259e01cc11b800100a6450c1174053805a02a4029407380e600a4967818d003600b404f887d03960474050409f80524b3c016801b000e027c3ef87e1040a2b145b38aa90aae2ccc02587830a4e013c57b82e91cd2258c5ff8d370db21d8c14480db01634ce45c4409f80524b3c0c6801b005a027c503811d005a0244743409f80524b3c0c6801b005a027c5ae80530239027e0398029259e063400d802d0f063a1c08e8b551a86027a039c029259e063400d802d016221f40e58073023a075c50340b1800e00a4967818d003600b403a8e8700e620b40259169009e01bc0478259048101ce0168205023a07ea014c02d00520b7c058801b00e600b4003804b009e1e0c05a825d073a0366b1583bb01b64caa039c02d00520b7c05880290036001c03a800724be00b416f855904ae012c027805704ba01ca032c0750b9101062fc86af240d00a601480d90036072c016887d045e01044d88c83005a001c503806f0c0248ec31086a7037229bc0328d7e818f078c06383c1077a06cc067833d0015036601480070036012c7168783041201bc6bf8265214229dcb15402783fe009a04cd25f01be110c08b4027804e008a03ad25f297e06cc0714029800e012c0378e7904ca037c34b401b805a026405380750052029c04c801b005a1df4503802d0a26047430089fe8053029c04c801b041e00b407a802900d60392014d2cf039600b4289933b1a9626c44db89af1906311c4b98c2319561e94098811929a60a7c30f80d9033a068444c81230baa121c2958029166504665a9811916b9048e0e5802d0a264b3c08e81d9153903d604c802d0206039616f80b18aae0aaa053c0ad000d02663bd8007013202b40e54099803600b407280a7259e005c04c811d00032d5c5a98b5d00022d52053c0e5005a1e0c13680a7002e02c45ab8b5316ba0dfc58a40b1803600b40728783014e352c3c689b1188e1e9400b81311906083c0588c470f4a0f14003844d1b06098c87386a501de15ec3ad40e5803600b400b80e5259e03d405087830a260472050d2cf005a2d745aa8d430142027a08ed1430f1903d696780170a6e))) (q (q (ReplayFast.packedGroup 6 0xb400d40218002177c0e58665005e00b42e7801b228e2754471806f010a02bc6bf860f0a2620240ee90f68037001401194db0db21bd437b802100361e8a010c005000e163c2c6801b06420082011c0010bbe168c4e08c230045008600080050b9e177c2d185430eee10ac0b880b913b237dc43483c501f253f4037401b8d4e041a004c0050002001c00980190bbe0e7c00681cb0cca216c2df8601005e00b42e780090cee031c32b861303ca0d9c319802b001e008433a80270b2e37c400d89d50fca367c2438028804f1604a6191f6803737c407089d5117e34bc6028062801300040028007002600340e5866510b616fc300802f0036175404e86330056003c0358809089e25a4aff89d309c6311ca6d8008803703b400cc0010b7e00bc00686650396216c00c867700261e0c30780790db2006c0074019800200140038019002600340e5866510b616fc300802f0f06183c40480d10c6600ac007911b12d257fc00ec9d513a6163c2b3889b188e4bc418094db01e50066000801900020014003802d0b9e00340e586650b7e00bc42d87270cea05f400e86770c2607941b380270b12166c3c1860f10120d3c67282dd0eda274c4ec83e1125625641c68572804f0014000802d0b9e0034332801d0cee0d9c2df802f0396216c0f286130cae19d4009839f01fe00860008005000e216c2df8601005e18cc015800f004210ac3f285a112d204c4070859100f900860008005005e003c015863310b616fc3008021021208b2010c005000e164c2c88397064222fc2a1859f01c100760008005000e0034332802d0b9e19d40be81cb0b7e00bc393820f003a16242cd87830c1e144c4048ce51aaa0b744ec89db0d861b041f0895910a60c8473a847b118e2494aa8401d8002083c0068665005a173c33a817d0026072c42d85bf0c021c9c3c18513101203fc0008005000e00bc42d86330056003c15b911b12d204c41ef89d313b616441cb886d10a6232c346847b05360dba00cc013001a072c42d85bf0c0200bc3c188090002216c2d8809d0c6600ac007911b0076274a009c001000a001c00681cb0cca216c2df8601005e097c21080210cee195c30981e5005a173c01385df0026168c8899145224e27544ed86c10b1e34bc1c583212a12150a009c001004e0084016803700260034332825f00321054293913b009638b47ed87590039009e0008005004219dc0068665005a173c1b385bf005e072c42d81e50026175412f8421079a14dc3c1860f102211c447088e3188e23b448589d518aa377401f856913c10086000800d005e072c01380210bbe14ac2d1806b029500860008027001a199412f8019002600b433f885b009638b43c185130002001c002821d0c1e00bc332825f08420f340e585270cf2013c13582e70ec21b64163934f1a6a274c0f588ed1e620082013c013005a075c03585c880270004006801310b500660008005005e00ac00791d2802700040178675039616fc01683a50002001400385cf0cca097c210860f043a144c6c8922d1b4e242c48384eb0d86164c4718c230642108c0cc400d8002003400980ad005e009c000800510b616fc33b865703fe1e0c319860f1b3a0e844b740138002097c00c885b0b7e1804017802d0b9e004c2ef852b002e19dc048860f043a10c41aa8d5880270004006802d0b9e097c42d85bf005e1e0c307821d0862005c33b86570a0623944b98d9d03fe18ca006c005000200642df802f10b619d410285890b3600a400680010cea166c2df86010026183c01886770cae00d436c801a806b52b43e04031a4be006c34b84432c5e05640604029800200140178633001e46e200cc0190086009e04885c8804b0914afb401980020034102867508ce16fc017885b0026183c00b86770cae00943198d9d1a5e275400c402581fe019200cc001000e00142df89c70c6e25fc42d86010c6600ac007822d01d6164c0264013805a497c21f8c9d022201d2006c001001a0874307825f040a19d4017885b002e19dc0098015805a173a009c001000a001c2df865700a2079c21883550a0634d447088e30dea320c62389d51aae18dc76e90b500a900360008205005e216c00b80010b7e19dc32b80bd009619d401687830bbe00343198e2d0192032c02781b305d258f4074400d800a034c50f4007800219c2002c16d0003004c0168007000200341ce80c5009601bc059804e8003004c00084c7000a02940464013812e0012006c781000b000492281370ca200141c4800c800b0014000802d140e19544ff4005800a000492287830096013c037800704b202d4077962a801b000401683fc800b000400b9244800300040068001025e0014009806702a2055c016816302d60dac35c89af1846051c17081890d66461c16885970f06051411e85a3005a010400340138026000400c8014803f015c6f785e4802b000409781510c0200140ab8007046e0b84056810b00ea315c0bc4005800a004e000800d805a0182002c001000a00340098015003300f4000802d00b90056016800102c605ac1b58147039608e46c783cb0b4600540bc4013800200b40b18031000e497c0008151000a04bc0a380a70122087c4b78c830096013c174811f247606e4353829704b201ba006c00102a200141418183025e00b40b18007073e0f240a382390026) (ReplayFast.packedGroup 5 0x127435283b900b100560068013001200040028007002a097c01785bf0d6e00842638677006619fc00d860f043a10c416480230bbe168c07b91131a4237dc2c7858d13a6181430383d5057223b442788b9205d008e3bf800c802b0034000825f005e1e0410e80150012003400080050026001c3bf85df0f02183c2df86b70042131c33b803301760d54777864b11c2238c6418c4713aa1e8c3d28b9f1cbe3754243822b0b2e1da43ec80950b01008603d800c80371e0400640198026001400085e2801b00240098001000a001c2df86b700321994010860f10b608fc01286330db625b433b8023046a0f242ef852b0c0204dc0258069009e09ac0068c83188e24b44e2803911450036004800100260014003801b016a16fc35b80190cca216c11f80250c661b6c01180ed0baa0454300813712de266427885471fc20b148218297001a2722012c0090002008c076801b046a0064016804b009e097405a890107820eec4cf94c308b21f44835401b801200040028013000e08d41e485bf0d6e04dc010860f0032199411f885b04be087470d83cd08364a5403689c7139227047868d9f1a5e26744758bfd09e20eac0cf864080330014000800910b6006431983a700360f2409b80230bbe14ac0108025002e19da012c0130002183c36d86091f2634dc10e896f088a2e24436802480471dec00d40198002216c0108017003616fc300877b0bbe0004307867703ce00041e4852b0c1e012c016804f0b9e0d5405d8019088a015a010c77d0037002400082348027002400085f2801f1dac30e40098036001c0028001005a173c2df80090c4e00bc01086650396008c007860f0a262024037819b0026177c2d1852b017628244ea89d311c624cc436866b1eb60ce42a6830103ba12b46ad864f0db21bfc5f6863280470084011807f001100860108023805a004c34d4021814a002200dc7790011004e3bf8008801f1e04004c02d0012004c40a800f02750066000860f04be08748488d08801f000400480130efa0f2400785df0a5616fc40b885b010e18cc304802b003219dc32b85270562012c02780c905120a4c7e7800b0162087200cc0091142004e076800f8ef60022006c98123a900260008005000e00642ef802f0012168c2958013073e00340e5866510b616fc300801b0c6600ac0078df1181e27544e98d9f188e21b4a6d80390d1a228c45f81ab01c2195c05b86228037001c00085df005e168c295839f039619942df86010cfe008433b865703ca006c8a3807913aa274c4ec8d2f113624ac78594a50c725424073832b005a040405f842b0b9e05c4434401b800216fc01781cb0cca)) (q (ReplayFast.packedGroup 4 0x2b42638467106e16fc11b8da5264a163c2c6877f01aa177c13d8d152259000e000800f0012001400380110032004c00d802f022608dc2df8837002a097c00186651012113caf0960113aa274c2718d9f188e21b4a6d932517e20f141f08245072e58ac45f8299049e067c3114003801a002400980010032003c008801504be20dc08a85bf046e00bc016877f002e131c00181b90d360034357925f0096002c027806f01ae45e4a2a808f0a42121200ac00f000a001c00c8013000200440068009106e16fc00d860f005e044c11b8f390862274c1d195e12c02311c43684e3264a3a245f883d70572093443783028023003c0008632801f00343bc8009000e004c0028001001a0044011802f0b7e008433b80330efe177c00786650fee0202007c009000a004c000800d005e004400a877f0bbe168c2df86b70042131c33b8033005a01d42e7860f06aa007c20c911318be27544b188e3001e2f3200fd25f003d008e00680090002004c00280150b7e1adc0198c1324ee27044e98009000a0034000802f0b1200cc3bf85df0a56444c613925f075d00460068013000a000400a85bf004219dc3c0802d0c1e173c1aa80110cca01bc404839d0ca609941e280d88023003400480150042011c92f826f01e202640c082f1242e00440cb8a4709b6) (q (ReplayFast.packedGroup 2 0x6004800f000200640098005000e0044001801b0c1e00bc08982370b7e20dc00586651012113caf0801d2c01002e0008009000a00640098011002a097c2df802f046e02b433b84c70016271c4e489c11b3e26744c08c23038610748d6400b801e0024002800d000e000400980190022005412f802f0006) (ReplayFast.packedGroup 0 0x87790019))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474032 : (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) p2474032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  intro h44 h58 h61 h100 h106 h110 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u98 := (R (R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z421 74)
  have u34 := (R u98 Z1693 98)
  have u97 := (R u106 (R u100 (R u98 Z1721 98) 100) 106)
  have u102 := (R u106 (R u100 (R u98 Z1730 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1733 98) 100) 106)
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3281,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z3935,Z935,Z935⟩,Z1519,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3437,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1079,Z4009,Z1079,Z1079⟩,Z1615,Z2703⟩,⟨⟨Z593,Z3610,Z593,Z593⟩,⟨(R u57 Z1232 57),(R Z4083 u114 114),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1978 7),Z2834⟩,⟨⟨Z761,Z3806,Z761,Z761⟩,Z1411,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3304,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z3953,Z974,Z974⟩,Z1538,(R (R Z2565 u34 34) u58 58)⟩,⟨⟨(R u106 (R u74 Z451 74) 106),Z3491,(R u106 (R u74 Z451 74) 106),(R u106 (R u74 Z451 74) 106)⟩,⟨(R u7 Z1120 7),Z4027,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1639,(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u74 Z1312 74),Z4101,(R u74 Z1312 74),(R u74 Z1312 74)⟩,(R u100 Z2042 100),Z2856⟩,⟨⟨(R u1 Z800 1),Z3833,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1429,Z2392,Z3178⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3973,Z1002,Z1002⟩,Z1562,(R Z2620 u59 59)⟩,⟨⟨Z490,Z3525,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4045,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 (R u98 Z1829 98) 100),Z2770⟩,⟨⟨Z686,Z3735,Z686,Z686⟩,⟨(R u123 Z1366 123),Z4138,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u44 Z2177 44),Z2887⟩,⟨⟨Z856,Z3873,Z856,Z856⟩,(R (R Z1479 u89 89) u125 125),Z2418,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z3989,Z1043,Z1043⟩,Z1584,Z2660⟩,⟨⟨Z532,Z3574,Z532,Z532⟩,⟨Z1196,Z4063,Z1196,Z1196⟩,(R u6 Z1909 6),Z2811⟩,⟨⟨(R u71 Z723 71),Z3774,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1389,Z4154,Z1389,Z1389⟩,Z2276,Z2908⟩,⟨⟨Z902,Z3899,Z902,Z902⟩,Z1497,Z2444,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z948,Z3941,Z948,Z948⟩,Z1525,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4013,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1621,Z2713⟩,⟨⟨(R Z602 u5 5),Z3615,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4087,Z1269,Z1269⟩,(R u71 Z1997 71),Z2838⟩,⟨⟨Z772,Z3816,Z772,Z772⟩,Z1415,Z2332,(R u44 Z3069 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3308,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z3961,Z978,Z978⟩,Z1543,Z2595⟩,⟨⟨(R u74 Z459 74),Z3501,(R u74 Z459 74),(R u74 Z459 74)⟩,⟨(R u7 Z1127 7),Z4031,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1658 1),Z2754⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1328,Z4126,Z1328,Z1328⟩,(R Z2061 u102 102),Z2860⟩,⟨⟨(R u1 Z808 1),Z3840,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1440,Z2398,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1017,Z3977,Z1017,Z1017⟩,Z1566,(R u123 Z2638 123)⟩,⟨⟨Z501,Z3547,Z501,Z501⟩,⟨Z1170,Z4049,Z1170,Z1170⟩,(R (R u100 Z1850 100) u108 108),Z2781⟩,⟨⟨(R u7 Z695 7),Z3743,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1377,Z4142,Z1377,Z1377⟩,Z2185,Z2892⟩,⟨⟨Z866,Z3877,Z866,Z866⟩,Z1483,Z2422,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3380,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z3997,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1589,Z2678⟩,⟨⟨(R Z548 u10 10),Z3585,(R Z548 u10 10),(R Z548 u10 10)⟩,⟨Z1204,Z4069,Z1204,Z1204⟩,(R u6 Z1921 6),Z2815⟩,⟨⟨(R u71 Z730 71),Z3780,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1393,Z4158,Z1393,Z1393⟩,Z2283,(R u57 Z2926 57)⟩,⟨⟨Z911,Z3907,Z911,Z911⟩,Z1505,Z2450,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z3945,Z952,Z952⟩,Z1530,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z385 1),Z3469,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z4017,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1626,(R Z2725 u61 61)⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,⟨Z1280,Z4093,Z1280,Z1280⟩,(R u71 Z2003 71),Z2843⟩,⟨⟨Z781,Z3823,Z781,Z781⟩,Z1419,Z2343,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3312,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z986,(R Z3965 u114 114),Z986,Z986⟩,Z1547,Z2606⟩,⟨⟨(R u74 (R Z468 u66 66) 74),Z3509,(R u74 (R Z468 u66 66) 74),(R u74 (R Z468 u66 66) 74)⟩,⟨(R u71 Z1142 71),Z4035,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,Z2760⟩,⟨⟨(R u6 Z653 6),Z3718,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1339,Z4130,Z1339,Z1339⟩,(R u57 Z2081 57),Z2866⟩,⟨⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1453 u61 61),Z2409,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3335,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z3981,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1571,Z2647⟩,⟨⟨Z507,Z3559,Z507,Z507⟩,⟨Z1181,Z4055,Z1181,Z1181⟩,Z1863,(R (R Z2800 u102 102) u114 114)⟩,⟨⟨(R u7 Z703 7),Z3757,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1381,Z4146,Z1381,Z1381⟩,(R (R Z2218 u105 105) u108 108),Z2897⟩,⟨⟨Z873,Z3881,Z873,Z873⟩,Z1487,Z2433,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),(R Z4001 u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1598,Z2682⟩,⟨⟨(R u74 Z565 74),Z3596,(R u74 Z565 74),(R u74 Z565 74)⟩,⟨Z1213,Z4073,Z1213,Z1213⟩,(R u7 Z1965 7),Z2820⟩,⟨⟨Z745,Z3787,Z745,Z745⟩,⟨Z1402,Z4162,Z1402,Z1402⟩,Z2294,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z921,Z3919,Z921,Z921⟩,Z1510,Z2471,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3300,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z964,Z3949,Z964,Z964⟩,Z1534,Z2548⟩,⟨⟨(R u74 (R u65 Z399 65) 74),Z3481,(R u74 (R u65 Z399 65) 74),(R u74 (R u65 Z399 65) 74)⟩,⟨Z1110,Z4023,Z1110,Z1110⟩,Z1635,Z2736⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,⟨(R (R Z1294 u10 10) u58 58),Z4097,(R (R Z1294 u10 10) u58 58),(R (R Z1294 u10 10) u58 58)⟩,Z2019,Z2847⟩,⟨⟨Z789,Z3827,Z789,Z789⟩,Z1423,Z2383,Z3158⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3316,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3969,Z998,Z998⟩,Z1553,(R Z2615 u59 59)⟩,⟨⟨Z481,Z3517,Z481,Z481⟩,⟨(R u71 Z1150 71),(R Z4041 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1778 100),Z2765⟩,⟨⟨(R u70 Z667 70),Z3724,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4134,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u44 Z2171 44),Z2883⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,Z1468,Z2413,Z3211⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3352,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1035,Z3985,Z1035,Z1035⟩,Z1576,Z2652⟩,⟨⟨Z522,Z3568,Z522,Z522⟩,⟨Z1189,Z4059,Z1189,Z1189⟩,(R Z1875 u5 5),Z2806⟩,⟨⟨(R u71 Z714 71),Z3762,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1385,(R Z4150 u114 114),Z1385,Z1385⟩,(R u44 Z2242 44),Z2903⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z3885,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1492,Z2437,(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z315,Z3422,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4005,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1611,(R u100 Z2692 100)⟩,⟨⟨Z580,Z3603,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4077,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1973 7),Z2829⟩,⟨⟨Z752,Z3794,Z752,Z752⟩,⟨Z1406,Z4166,Z1406,Z1406⟩,(R Z2302 u61 61),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z928,Z3927,Z928,Z928⟩,Z1514,(R (R Z2484 u108 108) u110 110),Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3282,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z3937,Z937,Z937⟩,Z1520,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4010,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1618,Z2704⟩,⟨⟨Z596,Z3611,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4084,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1988 71),Z2835⟩,⟨⟨Z768,Z3809,Z768,Z768⟩,Z1412,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3305,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z3954,Z975,Z975⟩,Z1539,(R (R Z2566 u34 34) u58 58)⟩,⟨⟨(R u74 Z453 74),Z3495,(R u74 Z453 74),(R u74 Z453 74)⟩,⟨(R u7 Z1122 7),Z4028,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1653 1),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3689,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4123,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u100 Z2043 100),Z2857⟩,⟨⟨(R u1 Z802 1),Z3835,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1433,Z2394,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3321,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z3974,Z1003,Z1003⟩,Z1563,(R u123 Z2625 123)⟩,⟨⟨Z493,Z3534,Z493,Z493⟩,⟨Z1158,Z4046,Z1158,Z1158⟩,(R u100 (R u98 Z1837 98) 100),Z2771⟩,⟨⟨(R u7 Z688 7),Z3737,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1369 u89 89),Z4139,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u44 Z2179 44),Z2888⟩,⟨⟨Z858,Z3874,Z858,Z858⟩,(R (R Z1480 u89 89) u125 125),Z2419,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3990,Z1045,Z1045⟩,Z1585,Z2662⟩,⟨⟨(R u44 Z534 44),Z3575,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1198,Z4064,Z1198,Z1198⟩,(R u6 Z1914 6),Z2812⟩,⟨⟨(R u71 Z726 71),Z3775,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1390,Z4155,Z1390,Z1390⟩,Z2278,Z2909⟩,⟨⟨Z903,Z3900,Z903,Z903⟩,Z1499,(R u44 Z2446 44),Z3266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3292,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z949,Z3942,Z949,Z949⟩,Z1526,(R u57 Z2502 57)⟩,⟨⟨Z368,Z3454,Z368,Z368⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1622,(R Z2721 u61 61)⟩,⟨⟨(R Z604 u5 5),Z3616,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1270,Z4088,Z1270,Z1270⟩,(R u71 Z1999 71),Z2839⟩,⟨⟨Z775,Z3817,Z775,Z775⟩,Z1416,Z2333,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3309,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,Z3962,Z979,Z979⟩,Z1544,Z2600⟩,⟨⟨(R u106 (R u74 Z460 74) 106),Z3505,(R u106 (R u74 Z460 74) 106),(R u106 (R u74 Z460 74) 106)⟩,⟨(R u7 Z1129 7),Z4032,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1659 1),Z2755⟩,⟨⟨(R u6 Z642 6),Z3701,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1330,Z4127,Z1330,Z1330⟩,(R u57 Z2076 57),Z2861⟩,⟨⟨(R u1 Z809 1),Z3841,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1450 u61 61),Z2399,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z3978,Z1019,Z1019⟩,Z1567,Z2639⟩,⟨⟨Z503,Z3550,Z503,Z503⟩,⟨Z1172,Z4050,Z1172,Z1172⟩,Z1852,Z2783⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1378,Z4143,Z1378,Z1378⟩,Z2188,Z2893⟩,⟨⟨Z868,Z3878,Z868,Z868⟩,Z1484,Z2424,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3382,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,Z1591,(R u100 Z2679 100)⟩,⟨⟨(R u74 Z555 74),Z3589,(R u74 Z555 74),(R u74 Z555 74)⟩,⟨Z1207,(R Z4070 u114 114),Z1207,Z1207⟩,(R u6 Z1925 6),Z2817⟩,⟨⟨(R u71 Z732 71),Z3783,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1394,Z4159,Z1394,Z1394⟩,Z2285,(R u57 Z2927 57)⟩,⟨⟨Z913,Z3909,Z913,Z913⟩,Z1506,Z2459,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,Z3946,Z953,Z953⟩,Z1531,Z2511⟩,⟨⟨(R u1 Z386 1),Z3470,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4018,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1627,(R Z2726 u61 61)⟩,⟨⟨Z613,Z3644,Z613,Z613⟩,⟨(R Z1291 u58 58),Z4094,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2004 71),Z2844⟩,⟨⟨Z784,Z3824,Z784,Z784⟩,Z1420,Z2345,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3313,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z987,(R Z3966 u114 114),Z987,Z987⟩,Z1549,Z2607⟩,⟨⟨Z474,Z3510,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4038,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1768 u36 36),Z2761⟩,⟨⟨(R Z656 u10 10),Z3719,(R Z656 u10 10),(R Z656 u10 10)⟩,⟨(R Z1344 u59 59),Z4131,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2083 57),Z2868⟩,⟨⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1454 u61 61),Z2410,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3339,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1028 u5 5),Z3982,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1572,Z2648⟩,⟨⟨Z510,Z3563,Z510,Z510⟩,⟨Z1184,(R Z4056 u114 114),Z1184,Z1184⟩,Z1866,(R (R Z2802 u102 102) u114 114)⟩,⟨⟨(R u7 Z704 7),Z3758,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1382,(R Z4147 u114 114),Z1382,Z1382⟩,(R u44 Z2229 44),Z2898⟩,⟨⟨Z876,Z3882,Z876,Z876⟩,Z1488,Z2434,Z3245⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),(R Z4002 u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1601,(R u100 Z2683 100)⟩,⟨⟨(R u74 Z567 74),Z3598,(R u74 Z567 74),(R u74 Z567 74)⟩,⟨Z1214,Z4074,Z1214,Z1214⟩,(R u7 Z1967 7),Z2821⟩,⟨⟨Z746,Z3789,Z746,Z746⟩,⟨Z1403,Z4163,Z1403,Z1403⟩,(R Z2297 u61 61),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z924,Z3921,Z924,Z924⟩,Z1511,Z2481,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3301,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z966,Z3950,Z966,Z966⟩,Z1535,Z2554⟩,⟨⟨(R u65 Z405 65),Z3483,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z4024,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1636,Z2742⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,⟨(R (R Z1295 u10 10) u58 58),Z4098,(R (R Z1295 u10 10) u58 58),(R (R Z1295 u10 10) u58 58)⟩,Z2025,Z2853⟩,⟨⟨Z792,Z3828,Z792,Z792⟩,Z1424,Z2385,Z3172⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3317,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z3970,Z999,Z999⟩,Z1555,(R Z2616 u59 59)⟩,⟨⟨Z484,Z3519,Z484,Z484⟩,⟨(R u71 Z1152 71),Z4042,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1780 100),Z2766⟩,⟨⟨(R u74 (R u70 Z670 70) 74),Z3725,(R u74 (R u70 Z670 70) 74),(R u74 (R u70 Z670 70) 74)⟩,⟨(R Z1348 u59 59),Z4135,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u44 Z2172 44),Z2884⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,(R (R Z1476 u89 89) u125 125),Z2414,Z3220⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3353,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1037,Z3986,Z1037,Z1037⟩,Z1578,Z2654⟩,⟨⟨Z524,Z3569,Z524,Z524⟩,⟨Z1191,Z4060,Z1191,Z1191⟩,Z1892,Z2807⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1386,(R Z4151 u114 114),Z1386,Z1386⟩,(R u44 (R (R Z2245 u36 36) u42 42) 44),Z2905⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z3886,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1493,Z2439,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3424,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4006,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1612,(R u100 Z2693 100)⟩,⟨⟨Z583,Z3606,Z583,Z583⟩,⟨(R u57 Z1226 57),Z4080,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1974 7),Z2830⟩,⟨⟨Z755,Z3801,Z755,Z755⟩,⟨Z1407,Z4167,Z1407,Z1407⟩,Z2317,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z929,Z3929,Z929,Z929⟩,Z1516,(R Z2485 u110 110),Z3278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3283,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,Z3939,Z939,Z939⟩,Z1522,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1619,Z2707⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4085,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2836⟩,⟨⟨Z769,Z3810,Z769,Z769⟩,Z1413,(R (R Z2328 u105 105) u125 125),(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3306,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z3959,Z976,Z976⟩,Z1540,(R (R Z2567 u34 34) u58 58)⟩,⟨⟨(R u106 (R u74 Z454 74) 106),Z3498,(R u106 (R u74 Z454 74) 106),(R u106 (R u74 Z454 74) 106)⟩,⟨(R u7 Z1124 7),Z4029,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1655 1),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z633,Z3690,Z633,Z633⟩,⟨Z1322,Z4124,Z1322,Z1322⟩,Z2045,Z2858⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1436,Z2395,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3323,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z3975,Z1004,Z1004⟩,Z1564,(R u123 Z2629 123)⟩,⟨⟨Z495,Z3545,Z495,Z495⟩,⟨Z1163,Z4047,Z1163,Z1163⟩,(R u100 (R u98 Z1838 98) 100),Z2776⟩,⟨⟨(R u7 Z691 7),Z3739,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,(R Z4140 u114 114),Z1375,Z1375⟩,Z2181,Z2889⟩,⟨⟨Z860,Z3875,Z860,Z860⟩,Z1481,Z2420,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z3995,Z1048,Z1048⟩,Z1586,Z2665⟩,⟨⟨(R u44 Z536 44),Z3577,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1200,Z4067,Z1200,Z1200⟩,(R u6 Z1915 6),Z2813⟩,⟨⟨(R u71 Z727 71),Z3776,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1391,Z4156,Z1391,Z1391⟩,Z2280,Z2910⟩,⟨⟨Z905,Z3903,Z905,Z905⟩,Z1500,(R u44 Z2447 44),Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3293,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,Z3943,Z950,Z950⟩,Z1528,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z379 1),Z3465,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4015,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1623,(R Z2722 u61 61)⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨Z1271,Z4089,Z1271,Z1271⟩,(R u71 Z2000 71),Z2840⟩,⟨⟨Z777,Z3818,Z777,Z777⟩,Z1417,Z2337,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3310,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z3963,Z984,Z984⟩,Z1545,Z2601⟩,⟨⟨(R u106 (R u74 Z463 74) 106),Z3506,(R u106 (R u74 Z463 74) 106),(R u106 (R u74 Z463 74) 106)⟩,⟨(R u7 Z1130 7),Z4033,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2758⟩,⟨⟨(R u6 Z647 6),Z3703,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1333,Z4128,Z1333,Z1333⟩,(R u57 Z2078 57),Z2862⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1451 u61 61),Z2401,Z3199⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3331,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3979,Z1022,Z1022⟩,Z1569,(R u123 Z2640 123)⟩,⟨⟨Z504,Z3551,Z504,Z504⟩,⟨Z1176,Z4053,Z1176,Z1176⟩,Z1857,Z2788⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1379,Z4144,Z1379,Z1379⟩,(R Z2196 u59 59),Z2895⟩,⟨⟨Z870,Z3879,Z870,Z870⟩,Z1485,Z2430,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3384,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z3999,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1593,Z2680⟩,⟨⟨(R u74 Z556 74),Z3591,(R u74 Z556 74),(R u74 Z556 74)⟩,⟨Z1210,Z4071,Z1210,Z1210⟩,Z1958,Z2818⟩,⟨⟨Z735,Z3784,Z735,Z735⟩,⟨Z1395,Z4160,Z1395,Z1395⟩,Z2287,(R u57 Z2928 57)⟩,⟨⟨Z916,Z3911,Z916,Z916⟩,Z1508,Z2469,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3298,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z3947,Z956,Z956⟩,Z1532,Z2542⟩,⟨⟨(R Z391 u10 10),Z3472,(R Z391 u10 10),(R Z391 u10 10)⟩,⟨(R u70 Z1103 70),Z4019,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1628,Z2729⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,⟨(R (R Z1292 u10 10) u58 58),(R Z4095 u114 114),(R (R Z1292 u10 10) u58 58),(R (R Z1292 u10 10) u58 58)⟩,Z2005,Z2845⟩,⟨⟨Z786,Z3825,Z786,Z786⟩,Z1421,(R Z2351 u42 42),Z3096⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3314,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z990,Z3967,Z990,Z990⟩,Z1550,Z2610⟩,⟨⟨Z477,Z3512,Z477,Z477⟩,⟨(R u71 Z1146 71),Z4039,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1769 u36 36),Z2762⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4132,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z2086 u42 42),Z2880⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,Z2411,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3341,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z3983,Z1032,Z1032⟩,Z1573,Z2649⟩,⟨⟨Z516,Z3564,Z516,Z516⟩,⟨Z1186,Z4057,Z1186,Z1186⟩,Z1869,(R (R Z2804 u102 102) u114 114)⟩,⟨⟨(R u7 Z706 7),Z3759,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1383,(R Z4148 u114 114),Z1383,Z1383⟩,(R u44 Z2230 44),Z2900⟩,⟨⟨Z882,Z3883,Z882,Z882⟩,Z1490,Z2435,Z3247⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4003,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1609,(R u100 Z2690 100)⟩,⟨⟨Z570,Z3599,Z570,Z570⟩,⟨(R u57 Z1220 57),Z4075,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1968 7),Z2823⟩,⟨⟨Z749,Z3791,Z749,Z749⟩,⟨Z1404,Z4164,Z1404,Z1404⟩,(R Z2299 u61 61),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z925,Z3923,Z925,Z925⟩,Z1512,(R (R Z2482 u108 108) u110 110),Z3275⟩⟩⟩,⟨⟨⟨⟨Z88,Z3302,Z88,Z88⟩,⟨Z972,Z3951,Z972,Z972⟩,Z1536,(R (R Z2562 u34 34) u58 58)⟩,⟨⟨(R u74 Z448 74),Z3488,(R u74 Z448 74),(R u74 Z448 74)⟩,⟨(R u7 Z1116 7),(R Z4025 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1637,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z625,Z3665,Z625,Z625⟩,⟨(R u74 Z1307 74),Z4099,(R u74 Z1307 74),(R u74 Z1307 74)⟩,(R Z2033 u36 36),Z2854⟩,⟨⟨(R u1 Z795 1),Z3829,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1426,Z2388,Z3173⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3318,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z3971,Z1000,Z1000⟩,Z1558,(R Z2618 u59 59)⟩,⟨⟨Z486,Z3521,Z486,Z486⟩,⟨(R u71 Z1153 71),Z4043,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1798 u97 97),Z2767⟩,⟨⟨(R u70 Z673 70),Z3727,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u123 Z1355 123),Z4136,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u44 Z2174 44),Z2885⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,(R (R Z1477 u89 89) u125 125),Z2415,Z3221⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3357,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,Z1582,Z2656⟩,⟨⟨Z526,Z3570,Z526,Z526⟩,⟨Z1193,Z4061,Z1193,Z1193⟩,(R (R (R Z1900 u69 69) u97 97) u102 102),Z2808⟩,⟨⟨(R u71 Z720 71),Z3767,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1387,(R Z4152 u114 114),Z1387,Z1387⟩,(R u44 (R (R Z2247 u36 36) u42 42) 44),Z2906⟩,⟨⟨Z898,Z3895,Z898,Z898⟩,Z1494,(R u44 Z2440 44),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4007,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1613,(R Z2695 u114 114)⟩,⟨⟨Z584,Z3608,Z584,Z584⟩,⟨(R u57 Z1229 57),Z4081,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1976 7),Z2832⟩,⟨⟨Z758,Z3803,Z758,Z758⟩,Z1408,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z931,Z3931,Z931,Z931⟩,Z1517,(R Z2486 u108 108),Z3279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3284,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z947,Z3940,Z947,Z947⟩,Z1523,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1620,Z2710⟩,⟨⟨(R Z601 u5 5),Z3614,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1237,Z4086,Z1237,Z1237⟩,(R u71 Z1994 71),Z2837⟩,⟨⟨Z771,Z3811,Z771,Z771⟩,Z1414,Z2331,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3307,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z3960,Z977,Z977⟩,Z1541,Z2594⟩,⟨⟨(R u106 (R u74 Z457 74) 106),Z3500,(R u106 (R u74 Z457 74) 106),(R u106 (R u74 Z457 74) 106)⟩,⟨(R u7 Z1126 7),Z4030,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1656 1),Z2753⟩,⟨⟨(R u6 Z635 6),Z3691,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1327,(R Z4125 u114 114),Z1327,Z1327⟩,(R u100 Z2054 100),Z2859⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1439,Z2396,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3325,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z3976,Z1013,Z1013⟩,Z1565,(R u123 Z2637 123)⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,⟨Z1168,Z4048,Z1168,Z1168⟩,(R u100 (R u98 Z1841 98) 100),Z2777⟩,⟨⟨(R u7 Z694 7),Z3742,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1376,Z4141,Z1376,Z1376⟩,Z2183,Z2890⟩,⟨⟨Z863,Z3876,Z863,Z863⟩,Z1482,Z2421,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3378,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z3996,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1587,(R Z2670 u36 36)⟩,⟨⟨(R u44 Z537 44),Z3579,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1202,Z4068,Z1202,Z1202⟩,(R u6 Z1920 6),Z2814⟩,⟨⟨(R u71 Z729 71),Z3778,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1392,Z4157,Z1392,Z1392⟩,Z2281,Z2911⟩,⟨⟨Z907,Z3905,Z907,Z907⟩,Z1502,(R u44 Z2448 44),Z3268⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3294,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z3944,Z951,Z951⟩,Z1529,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z383 1),Z3467,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z4016,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1625,(R Z2724 u61 61)⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨Z1274,Z4092,Z1274,Z1274⟩,(R u71 Z2002 71),Z2841⟩,⟨⟨Z778,Z3820,Z778,Z778⟩,Z1418,Z2339,(R u123 Z3083 123)⟩⟩,⟨⟨⟨Z141,Z3311,Z141,Z141⟩,⟨Z985,Z3964,Z985,Z985⟩,Z1546,Z2604⟩,⟨⟨(R u106 (R u74 Z466 74) 106),Z3508,(R u106 (R u74 Z466 74) 106),(R u106 (R u74 Z466 74) 106)⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,Z2759⟩,⟨⟨(R u6 Z648 6),Z3716,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,Z4129,Z1336,Z1336⟩,(R u57 Z2080 57),Z2863⟩,⟨⟨Z814,Z3858,Z814,Z814⟩,(R Z1452 u61 61),Z2404,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u102 102),Z3333,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u102 102)⟩,⟨(R Z1025 u5 5),Z3980,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1570,(R Z2643 u113 113)⟩,⟨⟨Z506,Z3555,Z506,Z506⟩,⟨Z1178,Z4054,Z1178,Z1178⟩,Z1860,Z2794⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1380,Z4145,Z1380,Z1380⟩,(R u123 Z2213 123),Z2896⟩,⟨⟨Z872,Z3880,Z872,Z872⟩,Z1486,Z2432,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3385,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4000,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1596,(R u100 Z2681 100)⟩,⟨⟨(R u74 Z564 74),Z3593,(R u74 Z564 74),(R u74 Z564 74)⟩,⟨Z1212,Z4072,Z1212,Z1212⟩,(R u7 Z1962 7),Z2819⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,⟨Z1400,Z4161,Z1400,Z1400⟩,Z2289,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z919,Z3913,Z919,Z919⟩,Z1509,Z2470,Z3272⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3299,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z962,Z3948,Z962,Z962⟩,Z1533,Z2545⟩,⟨⟨(R u74 (R u65 Z396 65) 74),Z3479,(R u74 (R u65 Z396 65) 74),(R u74 (R u65 Z396 65) 74)⟩,⟨Z1105,Z4022,Z1105,Z1105⟩,Z1634,Z2730⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,⟨(R (R Z1293 u10 10) u58 58),Z4096,(R (R Z1293 u10 10) u58 58),(R (R Z1293 u10 10) u58 58)⟩,Z2011,Z2846⟩,⟨⟨Z787,Z3826,Z787,Z787⟩,Z1422,Z2382,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3315,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z994,Z3968,Z994,Z994⟩,Z1552,Z2613⟩,⟨⟨Z480,Z3515,Z480,Z480⟩,⟨(R u71 Z1148 71),Z4040,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1777 100),Z2764⟩,⟨⟨(R u74 (R u70 Z664 70) 74),Z3722,(R u74 (R u70 Z664 70) 74),(R u74 (R u70 Z664 70) 74)⟩,⟨(R Z1346 u59 59),(R Z4133 u114 114),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2170,Z2881⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3862,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1462,Z2412,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3351,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1034,Z3984,Z1034,Z1034⟩,Z1575,Z2651⟩,⟨⟨Z521,Z3566,Z521,Z521⟩,⟨Z1187,Z4058,Z1187,Z1187⟩,(R Z1874 u5 5),(R (R Z2805 u102 102) u114 114)⟩,⟨⟨Z709,Z3760,Z709,Z709⟩,⟨Z1384,(R Z4149 u114 114),Z1384,Z1384⟩,(R u44 Z2233 44),Z2901⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z3884,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1491,(R u44 Z2436 44),(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3403,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4004,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1610,Z2691⟩,⟨⟨(R Z578 u108 108),Z3602,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1223 57),Z4076,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),Z2824⟩,⟨⟨Z751,Z3792,Z751,Z751⟩,⟨Z1405,Z4165,Z1405,Z1405⟩,(R Z2300 u61 61),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z926,(R Z3925 u114 114),Z926,Z926⟩,Z1513,(R (R Z2483 u108 108) u110 110),Z3276⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3303,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z3952,Z973,Z973⟩,Z1537,(R Z2563 u58 58)⟩,⟨⟨(R u74 Z450 74),Z3489,(R u74 Z450 74),(R u74 Z450 74)⟩,⟨(R u7 Z1118 7),Z4026,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1638,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3668,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u74 Z1309 74),Z4100,(R u74 Z1309 74),(R u74 Z1309 74)⟩,(R Z2034 u36 36),Z2855⟩,⟨⟨(R u1 Z798 1),Z3830,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,Z2390,Z3174⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3319,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z3972,Z1001,Z1001⟩,Z1561,(R Z2619 u59 59)⟩,⟨⟨Z487,Z3524,Z487,Z487⟩,⟨(R u71 Z1155 71),Z4044,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 (R u98 Z1828 98) 100),Z2768⟩,⟨⟨(R u74 (R u70 Z676 70) 74),Z3733,(R u74 (R u70 Z676 70) 74),(R u74 (R u70 Z676 70) 74)⟩,⟨Z1365,Z4137,Z1365,Z1365⟩,(R u44 Z2175 44),Z2886⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,(R Z1478 u125 125),Z2416,Z3231⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,Z1583,Z2658⟩,⟨⟨Z527,Z3572,Z527,Z527⟩,⟨Z1194,Z4062,Z1194,Z1194⟩,(R (R (R Z1901 u69 69) u97 97) u102 102),Z2810⟩,⟨⟨(R u71 Z721 71),Z3773,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1388,Z4153,Z1388,Z1388⟩,(R u44 (R (R Z2249 u36 36) u42 42) 44),Z2907⟩,⟨⟨Z900,Z3896,Z900,Z900⟩,Z1496,(R u44 Z2442 44),Z3264⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3427,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4008,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1614,Z2700⟩,⟨⟨Z590,Z3609,Z590,Z590⟩,⟨(R u57 Z1231 57),Z4082,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1977 7),Z2833⟩,⟨⟨Z760,Z3805,Z760,Z760⟩,Z1409,(R (R Z2324 u105 105) u110 110),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z933,Z3933,Z933,Z933⟩,Z1518,(R (R Z2487 u108 108) u110 110),Z3280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474032 ok2474032)
