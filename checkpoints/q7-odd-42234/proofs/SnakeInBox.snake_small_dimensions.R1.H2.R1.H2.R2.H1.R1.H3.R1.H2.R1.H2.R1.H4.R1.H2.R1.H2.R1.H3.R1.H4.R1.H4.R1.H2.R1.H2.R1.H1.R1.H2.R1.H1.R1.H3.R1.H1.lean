import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16980476124) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035923583015338118) (lf 524305) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377247941) (lf 17114587355)) (node (node (lf 401425) (lf 3408159) (lf 401425) (lf 401425)) (node (lf 62126769446953) (lf 15704948788) (lf 62126769446953) (lf 62126769446953)) (lf 1053955576194228418) (lf 1044961022799544484)) (node (node (lf 13745439023113) (lf 3440987) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 131955757547606) (lf 31339772813337) (lf 31339772813337)) (lf 1744981) (lf 1071986469458690250)) (node (node (lf 14966595743) (lf 14362001413) (lf 14966595743) (lf 14966595743)) (lf 851282596235411612) (lf 119311441666201) (lf 62129856946257))) (node (node (node (lf 1122437) (lf 8523849849) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 16107044881) (lf 129205167038635) (lf 129205167038635)) (lf 118211393167559) (lf 14967087313)) (node (node (lf 12013756563) (lf 3178801) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 138550679928886) (lf 12148170915) (lf 12148170915)) (lf 15906480325) (lf 1071984270166999238)) (node (node (lf 101715631349897) (lf 3539303) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023577) (lf 139653278580836) (lf 66524816023577) (lf 66524816023577)) (lf 990910679573217476) (lf 130307900350669)) (node (node (lf 725166411895472272) (lf 17046741118) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866551) (lf 104576584825608357357961242) (lf 1085497268139327664))) (node (node (node (lf 900799099506311300) (lf 3293443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992683) (lf 119856968712216) (lf 12684992683) (lf 12684992683)) (lf 48933703852041) (lf 6778806339)) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 14362001472) (lf 101716973740181) (lf 101716973740181)) (lf 14966972619) (lf 66528037642341)) (node (node (lf 120407060603027) (lf 3506553) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 103367511432038389123694614) (lf 9298240007367613317292)) (node (node (lf 29139809902627) (lf 13422362631) (lf 29139809902627) (lf 29139809902627)) (lf 4362592289) (lf 999919527894007962) (lf 8523817079))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 15301640232) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 47832446984211) (lf 3244369) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091763) (lf 136352864600136) (lf 105015777091763) (lf 105015777091763)) (lf 6107603027) (lf 136905372803301)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 48934106603545) (lf 140203907735759)) (node (node (lf 1026919682161262724) (lf 16643981319) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1613893) (lf 14832804045) (lf 16712007896)))) (node (node (node (node (lf 1204359) (lf 139104060407996) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 14227767313) (lf 57727112241189) (lf 57727112241189)) (lf 8412670172895966150788) (lf 14967038111)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (lf 5436448837) (lf 108203214782563847118798918)) (node (node (lf 84628054252200188107210772) (lf 3342691) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 125358956118106) (lf 66524816023607) (lf 66524816023607)) (lf 12544200349672429731860) (lf 1071985919098699946)) (node (node (lf 12819095703) (lf 15301910628) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 14564368537) (lf 7583965233))) (node (node (node (lf 1105927) (lf 8523817025) (lf 1105927) (lf 1105927)) (node (lf 129205167022243) (lf 16912449553) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 14966988961)) (node (node (lf 29138736029715) (lf 3473717) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (lf 5436465223) (lf 1071983720075411622)) (node (node (lf 7969822186296669536392) (lf 3359091) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614297241) (lf 138553901154406) (lf 136901614297241) (lf 136901614297241)) (lf 990909030104334484) (lf 139104396091621)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 121510733439179) (lf 974899))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906250925) (lf 131951596797976) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485877768) (lf 13060754226330580041762)) (node (node (lf 117110136316053) (lf 3408193) (lf 117110136316053) (lf 117110136316053)) (node (lf 846777897163571364) (lf 1916992) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 66527500738601)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276715) (lf 122609976631495) (lf 62129856897071)) (node (node (lf 29140078370853) (lf 14362001415) (lf 29140078370853) (lf 29140078370853)) (lf 6644392003) (lf 51133398294557) (lf 8523800679))) (node (node (node (lf 1433745) (lf 3260687) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 16643981352) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443753096) (lf 13134550210374361710628)) (node (node (lf 118207768879251) (lf 3424597) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (lf 6107586627) (lf 9150666052579048063176)) (node (node (lf 14832345237) (lf 1089576) (lf 14832345237) (lf 14832345237)) (lf 35738221977629) (lf 66526426865737) (lf 131407411994799)) (node (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 46734412161093) (lf 16980353181) (lf 136904768684216)))) (node (node (node (node (lf 1597587) (lf 8523735103) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 14630469649) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 82814444134824463330082835) (lf 3408169) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557187603) (lf 116560447045686) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 108203214782563297027211302)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953542185) (lf 136354072559706) (lf 35737953542185) (lf 35737953542185)) (lf 119311307530437) (lf 62129722662957)) (node (node (lf 1318945) (lf 1917061) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 16711885001) (lf 132507192074449))) (node (node (node (lf 581639) (lf 8389533761) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 10200875032) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 122060556402896)) (node (node (lf 29139004497941) (lf 3408183) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 57731273498697)) (node (node (lf 32437539397651) (lf 3506547) (lf 32437539397651) (lf 32437539397651)) (node (lf 136351858475160) (lf 16913350780) (lf 136351858475160) (lf 136351858475160)) (lf 52232775720983) (lf 139104396091565)) (node (node (lf 12013838499) (lf 12080021511) (lf 12013838499) (lf 12013838499)) (lf 1144019321196232862) (lf 122610245066907) (lf 811091))) (node (node (node (lf 1286277) (lf 3383707) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 12080021544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035271) (lf 15369789603)) (node (node (lf 7822230218758660702340) (lf 3457347) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846777897163456660) (lf 17046683712) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448521) (lf 62129453998121)) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 999917878962176198) (lf 69826438291503)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14161584323) (lf 14832853197) (lf 7986798647))) (node (node (node (lf 1695879) (lf 3522835) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 102266661453876) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 128108474425509)) (node (node (lf 118209782145171) (lf 3359063) (lf 118209782145171) (lf 118209782145171)) (node (lf 855785096552530086) (lf 131955623329876) (lf 855785096552530086) (lf 855785096552530086)) (lf 14295916739) (lf 1117024664621465800)) (node (node (lf 2214846487) (lf 12214902838) (lf 2214846487) (lf 2214846487)) (lf 95509714830349899919622172) (lf 14564384981) (lf 140203773452463)) (node (node (lf 56628540137507) (lf 327697) (lf 56628540137507) (lf 56628540137507)) (lf 117111478853827) (lf 1826911) (lf 8523833435)))) (node (node (node (node (lf 73733) (lf 17114710206) (lf 73733) (lf 73733)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 14161191059) (lf 3162411) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 126456051843126) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 119309428007063) (lf 3408231) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524279119913) (lf 15705342052) (lf 66524279119913) (lf 66524279119913)) (lf 121510599237829) (lf 139104396091627)) (node (node (lf 88521357631641) (lf 16644087928) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705567) (lf 9150562459341049888920) (lf 1085498367919587536))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 4094042157) (lf 10201071640) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 122060287901856)) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363464594523139899412) (lf 138550948364346) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 62129454243881)) (node (node (lf 10404368998033204142098) (lf 3408249) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 94905178124558541550665770) (lf 139654083887216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 103367511432038939215151174) (lf 9298240007368016167084)) (node (node (lf 15235080355) (lf 12482723847) (lf 15235080355) (lf 15235080355)) (lf 35738356260897) (lf 8191345281055680184474) (lf 1859795))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 7449485359) (lf 13422362664) (lf 7449485359) (lf 7449485359)) (lf 128107668906181) (lf 15772442819)) (node (node (lf 47830433718291) (lf 3490121) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407855638) (lf 125357748158536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16174948553) (lf 128108608659657)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 999917328870719638) (lf 132507192090799)) (node (node (lf 125906229436579) (lf 1916935) (lf 125906229436579) (lf 125906229436579)) (lf 15235342531) (lf 139103053766869) (lf 8121147481))) (node (node (node (lf 927837191354318982) (lf 3408153) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 7896026202252887867526) (lf 3490135) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855784546461073558) (lf 119861129461846) (lf 855784546461073558) (lf 855784546461073558)) (lf 14430134419) (lf 131407546245291)) (node (node (lf 86441664369572614550798358) (lf 1089600) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021037) (lf 14564384969) (lf 9372026984762365821102)) (node (node (lf 127005338427555) (lf 12214255633) (lf 127005338427555) (lf 127005338427555)) (lf 125908377182403) (lf 69825364451359) (lf 8389501021))))) (node (node (node (node (node (lf 1204357) (lf 16980476092) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1187904) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7822338331541218279556) (lf 14967070879)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 91882494649641645491191824) (lf 131953475846196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053962173398221003) (lf 1062975421309026468)) (node (node (lf 18143619768329) (lf 3342685) (lf 18143619768329) (lf 18143619768329)) (node (lf 66524279136309) (lf 136353804124246) (lf 66524279136309) (lf 66524279136309)) (lf 46734814781461) (lf 1071986469458690218)) (node (node (lf 10671579287) (lf 14362386518) (lf 10671579287) (lf 10671579287)) (lf 1135011022429847708) (lf 136903762043033) (lf 7584211025))) (node (node (node (lf 1220741) (lf 8523849841) (lf 1220741) (lf 1220741)) (node (lf 102816082649251) (lf 16107315312) (lf 102816082649251) (lf 102816082649251)) (lf 127007486189767) (lf 14967087265)) (node (node (lf 14161240211) (lf 3375413) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 1071984270166999206)) (node (node (lf 119309428007049) (lf 3285391) (lf 119309428007049) (lf 119309428007049)) (node (lf 66524279021593) (lf 15705358438) (lf 66524279021593) (lf 66524279021593)) (lf 8117540287063797563540) (lf 130307900350637)) (node (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 104576584816600607743361050) (lf 1007735))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 99135754527527676485877828) (lf 6778806307)) (node (node (lf 117110136283283) (lf 3178813) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 14630469696) (lf 103916265447589) (lf 103916265447589)) (lf 16040714443) (lf 62129454227529)) (node (node (lf 120409073885339) (lf 3539321) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 122610110882003) (lf 1957999)) (node (node (lf 55528088969251) (lf 13422878792) (lf 55528088969251) (lf 55528088969251)) (lf 4362575921) (lf 1810525) (lf 8121147495))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 15435874344) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 59930162274341)) (node (node (lf 47832447049751) (lf 3342673) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 138551887888456) (lf 101717107957927) (lf 101717107957927)) (lf 6107619411) (lf 132506789388489)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 66526426882121) (lf 140203907735727)) (node (node (lf 1026919682631049348) (lf 16644104312) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 46734143692867) (lf 16980353237) (lf 16712007864)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 14228267092) (lf 26940786647049) (lf 26940786647049)) (lf 8412670172896167501956) (lf 17114587343)) (node (node (lf 1712273) (lf 3260709) (lf 1712273) (lf 1712273)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (lf 6241787981) (lf 108203214782563847118798886)) (node (node (lf 84628054252196339615170568) (lf 3375461) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 126458467762266) (lf 31339772715033) (lf 31339772715033)) (lf 12544182333624451366932) (lf 1941613)) (node (node (lf 14966579351) (lf 15435874309) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 136903762026697) (lf 111225344864161882050265136))) (node (node (node (lf 73735) (lf 8523751489) (lf 73735) (lf 73735)) (node (lf 837765199746654370) (lf 16912621692) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 14832836817)) (node (node (lf 46730922074131) (lf 3506485) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550824099) (lf 117660227125306) (lf 12550824099) (lf 12550824099)) (lf 6376005711) (lf 1908841)) (node (node (lf 7969822190145161576584) (lf 3391859) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136901614280857) (lf 139653412798566) (lf 136901614280857) (lf 136901614280857)) (lf 990910679573102740) (lf 132507057823949)) (node (node (lf 6644129827) (lf 10201653272) (lf 6644129827) (lf 6644129827)) (lf 860289795624386718) (lf 121510733439131) (lf 1007715))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 99135754527527676485861384) (lf 15504023779)) (node (node (lf 117110136348821) (lf 3440961) (lf 117110136348821) (lf 117110136348821)) (node (lf 846777897163571348) (lf 16107044928) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 57731139051561)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 122609976631447) (lf 69826572574799)) (node (node (lf 55528357437477) (lf 14362402902) (lf 55528357437477) (lf 55528357437477)) (lf 97322144410151951708749891) (lf 68725718556749) (lf 8523800663))) (node (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 16912449576) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 100615985504407) (lf 3473749) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (lf 6107586579) (lf 1117024664621465828)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 68723839311925) (lf 48933972287513) (lf 140203773485263)) (node (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (lf 55530505183301) (lf 139103053717709) (lf 8523849851)))) (node (node (node (node (lf 1597603) (lf 115457101795695841518534718) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 14630920282) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 131407277777123)) (node (node (lf 101715094462613) (lf 3506533) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 138553095848026) (lf 35737953542169) (lf 35737953542169)) (lf 119311307530389) (lf 68726792429645)) (node (node (lf 35736342749209) (lf 16107044869) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 14564270233) (lf 132507192074417))) (node (node (node (lf 1122439) (lf 8121098305) (lf 1122439) (lf 1122439)) (node (lf 3020251173) (lf 98966247473176) (lf 3020251173) (lf 3020251173)) (lf 8486466154191170060422) (lf 999920078052524192)) (node (node (lf 46731190542357) (lf 3424567) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608782372) (lf 15704997946) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731143) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 3539315) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858458776) (lf 17047568510) (lf 136351858458776) (lf 136351858458776)) (lf 48934106488855) (lf 139104127590605)) (node (node (lf 15235063971) (lf 12080701492) (lf 15235063971) (lf 15235063971)) (lf 1144019320927797406) (lf 122610245001371) (lf 811059))) (node (node (node (lf 1417349) (lf 3178761) (lf 1417349) (lf 1417349)) (node (lf 1433647) (lf 12214255656) (lf 1433647) (lf 1433647)) (lf 128107668906183) (lf 15772475619)) (node (node (lf 7822230220957683957892) (lf 3375433) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (lf 16174948559) (lf 66527500509225)) (node (node (lf 2214830107) (lf 3383707) (lf 2214830107) (lf 2214830107)) (lf 855787295844221082) (lf 999917878962176150) (lf 132507192090855)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15235326147) (lf 16980353243) (lf 7986667575))) (node (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 12080119860) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 130307497681093)) (node (node (lf 118209782210711) (lf 3408215) (lf 118209782210711) (lf 118209782210711)) (node (lf 855785096552530070) (lf 136353669906516) (lf 855785096552530070) (lf 855785096552530070)) (lf 14295916691) (lf 1117024664621449416)) (node (node (lf 2080595991) (lf 12482723845) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 119311441764553) (lf 9372026984762366017742)) (node (node (lf 56628540203047) (lf 1187880) (lf 56628540203047) (lf 56628540203047)) (lf 125907571876035) (lf 52232909938767) (lf 8523833403)))) (node (node (node (node (lf 172037) (lf 17114579134) (lf 172037) (lf 172037)) (node (lf 129204361732267) (lf 15436226662) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 15704965174) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 128108608413863)) (node (node (lf 88520954912905) (lf 3424615) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279119897) (lf 131956697071716) (lf 66524279119897) (lf 66524279119897)) (lf 121510599237781) (lf 132507057873101)) (node (node (lf 10805829789) (lf 16912449541) (lf 10805829789) (lf 10805829789)) (lf 96114251527134608856825886) (lf 1794139) (lf 1085498367919587504))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234853) (lf 109961363914776) (lf 7315234853) (lf 7315234853)) (lf 57729259987013) (lf 120960776274080)) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363464596172608667668) (lf 139650460008506) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966989007) (lf 66527500755017)) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 138555109113976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 103367511432038939215151126) (lf 8855504637150434525356)) (node (node (lf 12013887651) (lf 12483354682) (lf 12013887651) (lf 12013887651)) (lf 4362592317) (lf 999920078253867162) (lf 1859763))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 3154468903) (lf 14227767336) (lf 3154468903) (lf 3154468903)) (lf 128106595131529) (lf 15772442787)) (node (node (lf 30238650343447) (lf 3539273) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 126457259802696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8855378520966094717072) (lf 136905372803303)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 1777753) (lf 140203907735783)) (node (node (lf 125906229502117) (lf 1917063) (lf 125906229502117) (lf 125906229502117)) (lf 14161633475) (lf 121510733455517) (lf 8121147449))) (node (node (node (lf 1187857) (lf 3490073) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 7896026205551489900678) (lf 3539287) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 125358687682646) (lf 1515577) (lf 1515577)) (lf 14698569923) (lf 130307900137643)) (node (node (lf 10805829787) (lf 13422362629) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 16711885015) (lf 9372026984762097385646)) (node (node (lf 127005875298467) (lf 12215001142) (lf 127005875298467) (lf 127005875298467)) (lf 117111747322053) (lf 69825364418639) (lf 8389500989))))) (node (node (node (node (node (lf 1335429) (lf 16980345020) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 13422362641) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8412634141899923931268) (lf 14967038159)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 132503030849709) (lf 136351522422836) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 48930482233353) (lf 3318163) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558569) (lf 138552827412566) (lf 35737953558569) (lf 35737953558569)) (lf 48933972254741) (lf 1071986469458493610)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 1135011022027194524) (lf 14564368585) (lf 7584194609))) (node (node (node (lf 1351813) (lf 8523849793) (lf 1351813) (lf 1351813)) (node (lf 129204361715875) (lf 16643981329) (lf 129204361715875) (lf 129204361715875)) (lf 127008023060679) (lf 14967054545)) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 12482773050) (lf 12550856883) (lf 12550856883)) (lf 8707854109071898132676) (lf 1044962122311188646)) (node (node (lf 6789122479188201341064) (lf 3408241) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 131956831289446) (lf 101717107974297) (lf 101717107974297)) (lf 990910679573217428) (lf 139104127639757)) (node (node (lf 2885984291) (lf 1105937) (lf 2885984291) (lf 2885984291)) (lf 140200551866527) (lf 122610379350227) (lf 974947))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 126454038577176) (lf 11879686309) (lf 11879686309)) (lf 99135754491495030974873608) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3277119) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 15301640256) (lf 103916265447573) (lf 103916265447573)) (lf 14966972615) (lf 62129454227497)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 122610110881991) (lf 69826572574823)) (node (node (lf 29140078338083) (lf 14227767303) (lf 29140078338083) (lf 29140078338083)) (lf 4362477601) (lf 51133398294605) (lf 8121147479))) (node (node (node (lf 9961593105864873607174) (lf 3211535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702699) (lf 1916968) (lf 11879702699) (lf 11879702699)) (lf 8560262138234951729288) (lf 13134568226422340206660)) (node (node (lf 84023517438318590189256710) (lf 3375445) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 139651399532616) (lf 101717107957911) (lf 101717107957911)) (lf 5839151171) (lf 136904835899593)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 48934106505241) (lf 140203773485287)) (node (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 14832803997) (lf 16711876792)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582308) (lf 14362001425) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1630279) (lf 17114587295)) (node (node (lf 1204243) (lf 3211559) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 12214337590) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 108203214755541699262988326)) (node (node (lf 84628054252200188107210760) (lf 3391845) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136297) (lf 15705260122) (lf 66524279136297) (lf 66524279136297)) (lf 12544200348022960848916) (lf 68727060930661)) (node (node (lf 14966841503) (lf 15436128358) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 119311307448473) (lf 132507192107241))) (node (node (node (lf 188423) (lf 8389599345) (lf 188423) (lf 188423)) (node (lf 1053937981860438178) (lf 17046683665) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 14832836769)) (node (node (lf 46731190509587) (lf 3522869) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824083) (lf 119859250413626) (lf 12550824083) (lf 12550824083)) (lf 7449747535) (lf 62129454243941)) (node (node (lf 7969822190145161560200) (lf 3424627) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717040857240) (lf 16108044400) (lf 101717040857240) (lf 101717040857240)) (lf 1761367) (lf 132507057823917)) (node (node (lf 11208532131) (lf 327687) (lf 11208532131) (lf 11208532131)) (lf 1144019321196298414) (lf 121510733373595) (lf 1007699))) (node (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 138548666662936) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 15772459235)) (node (node (lf 6641530511650192507012) (lf 3522881) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 828761849185206420) (lf 16643981376) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 66528037642313)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 118211661586583) (lf 69826572574767)) (node (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 12839492372788972978204) (lf 8523800631))) (node (node (node (lf 1302663) (lf 3391763) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 17046683688) (lf 11745452199) (lf 11745452199)) (lf 1486230763086635074) (lf 130307766132963)) (node (node (lf 118208171548823) (lf 3490133) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841255) (lf 126458065109076) (lf 105015642841255) (lf 105015642841255)) (lf 14430150867) (lf 1080992019110461640)) (node (node (lf 8117414157133615939732) (lf 12080685108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 66526426865689) (lf 140203773485231)) (node (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 55531042054213) (lf 139103053717661) (lf 8389615707)))) (node (node (node (node (lf 873787397950718084) (lf 140203773386943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 15301640209) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 119858981978166) (lf 3691405347) (lf 3691405347)) (lf 14832738507) (lf 128108608643271)) (node (node (lf 101715631349911) (lf 3539301) (lf 101715631349911) (lf 101715631349911)) (node (lf 66524816023605) (lf 139652607492186) (lf 66524816023605) (lf 66524816023605)) (lf 121510330785941) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 16107217008) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705591) (lf 16711884953) (lf 132507057856721))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 7315234859) (lf 100065759117336) (lf 7315234859) (lf 7315234859)) (lf 8486466157489772093574) (lf 122060556402848)) (node (node (lf 46732801155093) (lf 3473719) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363464596172608782356) (lf 131953878499386) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449862223) (lf 66528037642343)) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (lf 52232641470535) (lf 139104127590573)) (node (node (lf 11476983971) (lf 12214255623) (lf 11476983971) (lf 11476983971)) (lf 9371806279240076607646) (lf 120410684874907) (lf 679987))) (node (node (node (lf 1679493) (lf 3211529) (lf 1679493) (lf 1679493)) (node (lf 3288719399) (lf 12482723880) (lf 3288719399) (lf 3288719399)) (lf 119311039013061) (lf 15504007363)) (node (node (lf 7822230220957885309060) (lf 3408201) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 30239992635415) (lf 117661166649416) (lf 30239992635415) (lf 30239992635415)) (lf 14027432137) (lf 132506789404901)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 972895731106496662) (lf 140203907735787)) (node (node (lf 99517413499043) (lf 15435874311) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 14832853149) (lf 2039929))) (node (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 130307766132933)) (node (node (lf 6715326495144419672198) (lf 3424599) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 828762948696850582) (lf 138552693194836) (lf 828762948696850582) (lf 828762948696850582)) (lf 14698602707) (lf 131407546245347)) (node (node (lf 4228112407) (lf 12483338298) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 136903762043093) (lf 9372026984762366017710)) (node (node (lf 88859811120685952352403462) (lf 12080021521) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117111747289283) (lf 69825364451415) (lf 8255135803)))) (node (node (node (node (lf 303109) (lf 140203706269886) (lf 303109) (lf 303109)) (node (lf 102815948431523) (lf 1916945) (lf 102815948431523) (lf 102815948431523)) (lf 118210990497987) (lf 9371950412022486253726)) (node (node (lf 12013723795) (lf 3244331) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (lf 15906513101) (lf 131407143526599)) (node (node (lf 101715631349909) (lf 3457383) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953443865) (lf 136354743648356) (lf 35737953443865) (lf 35737953443865)) (lf 119311307415701) (lf 132507057873069)) (node (node (lf 10805829785) (lf 16912523388) (lf 10805829785) (lf 10805829785)) (lf 105015911309487) (lf 52233044189211) (lf 1085498367919390896))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 40136939708425) (lf 1859683)) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447603) (lf 13422362688) (lf 103916265447603) (lf 103916265447603)) (lf 16040730831) (lf 66527500754985)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178115550791936065562) (lf 139654620758136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 103367511405016791359471638) (lf 9298240007368015970476)) (node (node (lf 8338730055520019054755) (lf 524295) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356162593) (lf 999920078253801626) (lf 1728691))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228243499) (lf 14362001448) (lf 4228243499) (lf 4228243499)) (lf 128107668971721) (lf 8634112179769926238370)) (node (node (lf 47830836387863) (lf 3244363) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 15705112648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1728595) (lf 132506789404873)) (node (node (lf 12684861595) (lf 1106053) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 48934106603593) (lf 132507192058063)) (node (node (lf 810742502000967812) (lf 16107044871) (lf 810742502000967812) (lf 810742502000967812)) (lf 15235375299) (lf 139103053766861) (lf 13872496543862660726840))) (node (node (node (lf 139273) (lf 3522841) (lf 139273) (lf 139273)) (node (lf 35737416622121) (lf 125356405981236) (lf 35737416622121) (lf 35737416622121)) (lf 129207314768067) (lf 1062977070778040516)) (node (node (lf 7896026205551422750854) (lf 3359067) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 126458199326806) (lf 35737953558581) (lf 35737953558581)) (lf 14698569875) (lf 131407411962027)) (node (node (lf 10805829783) (lf 13422862408) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 14564384921) (lf 9372022478413690945710)) (node (node (lf 127005875364007) (lf 12482723857) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 14967070935) (lf 14020088513050138345532))))) (node (node (node (node (node (lf 1597573) (lf 139104060407996) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 13422960712) (lf 22542605918217) (lf 22542605918217)) (lf 8412670170696942895236) (lf 17114587351)) (node (node (lf 1319057) (lf 3244321) (lf 1319057) (lf 1319057)) (node (lf 97318457409680) (lf 138550545711156) (lf 97318457409680) (lf 97318457409680)) (lf 7315497035) (lf 1892455)) (node (node (lf 84626873552489231146975240) (lf 3514795) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 139652339056726) (lf 35737953558553) (lf 35737953558553)) (lf 12544200349672429731908) (lf 1062978719843958954)) (node (node (lf 14966579355) (lf 15301640197) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 16711885013) (lf 62129722499121))) (node (node (node (lf 1613957) (lf 8523817073) (lf 1613957) (lf 1613957)) (node (lf 129205167055019) (lf 16644186232) (lf 129205167055019) (lf 129205167055019)) (lf 118211393151171) (lf 14967054497)) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 109963645616186) (lf 12282388643) (lf 12282388643)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136901614297269) (lf 136354877866086) (lf 136901614297269) (lf 136901614297269)) (lf 972894631594852500) (lf 139104127639725)) (node (node (lf 3422855203) (lf 1187975) (lf 3422855203) (lf 3422855203)) (lf 140200551833775) (lf 122610379350219) (lf 974931))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 15704719384) (lf 12685025453) (lf 12685025453)) (lf 99135754527523827993837576) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 15435874368) (lf 101716973625493) (lf 101716973625493)) (lf 16040714439) (lf 66527500738633)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 119311441649815) (lf 62129856897103)) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 96716463925156082222497824) (lf 68725718605909) (lf 8121147447))) (node (node (node (lf 1302673) (lf 3244303) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 16107044904) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769480) (lf 13134568226422340206628)) (node (node (lf 100615582834835) (lf 3391829) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (lf 5839151123) (lf 136905372803273)) (node (node (lf 12684861589) (lf 327685) (lf 12684861589) (lf 12684861589)) (lf 35738221977645) (lf 66526426882073) (lf 131407411994831)) (node (node (lf 30239321546787) (lf 16912539772) (lf 30239321546787) (lf 30239321546787)) (lf 55531042021443) (lf 16980353229) (lf 136904768684216)))) (node (node (node (node (lf 1335443) (lf 8523735135) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 14362484822) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 109963377180726) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 108203214782563847118569510)) (node (node (lf 84628054252200188107194376) (lf 3424613) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136281) (lf 131956025983066) (lf 66524279136281) (lf 66524279136281)) (lf 12544200349672429617172) (lf 62129722662989)) (node (node (lf 8191210140627843104918) (lf 1916933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211759) (lf 136903762026649) (lf 132507192107217))) (node (node (node (lf 319495) (lf 8389599297) (lf 319495) (lf 319495)) (node (lf 1053944579064430763) (lf 17046839422) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7896134315035445444742) (lf 14564335777)) (node (node (lf 46732801122323) (lf 3359031) (lf 46732801122323) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 125356808634426) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7449731147) (lf 66527500755045)) (node (node (lf 1269787) (lf 3473779) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 16644915320) (lf 136351858475188) (lf 136351858475188)) (lf 48934106587159) (lf 139104396091597)) (node (node (lf 11476967587) (lf 1105960) (lf 11476967587) (lf 11476967587)) (lf 1144019321196298398) (lf 122610245066955) (lf 1007667))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 139648178307096) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 15369789635)) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 846776247694688404) (lf 16912449600) (lf 846776247694688404) (lf 846776247694688404)) (lf 12396716465226540220432) (lf 66528037642281)) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (lf 102816351084699) (lf 122609976533143) (lf 69826438291535)) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 14832853205) (lf 7986798679))) (node (node (node (lf 1433735) (lf 3490067) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 100067638165556) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 128108474425541)) (node (node (lf 118209782161559) (lf 3539285) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 15705210964) (lf 105015642742935) (lf 105015642742935)) (lf 14698586323) (lf 1117020816129425608)) (node (node (lf 1302559) (lf 12214255621) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 66526426767385) (lf 140203773452495)) (node (node (lf 56628540153895) (lf 10201735192) (lf 56628540153895) (lf 56628540153895)) (lf 55531042086981) (lf 9298154428528259072156) (lf 8389615675)))) (node (node (node (node (lf 1089541) (lf 17114710238) (lf 1089541) (lf 1089541)) (node (lf 1342097980676988962) (lf 15302008932) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 12013707411) (lf 3522857) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 125356540198966) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 131407277777095)) (node (node (lf 101715094462601) (lf 3359079) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638497305) (lf 126459138850916) (lf 31339638497305) (lf 31339638497305)) (lf 117112149942421) (lf 132507057873125)) (node (node (lf 10625473221738958618640) (lf 16643981317) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705583) (lf 136903761928345) (lf 132506789224625))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 102264782405656) (lf 3288703013) (lf 3288703013)) (lf 8486466157489704943750) (lf 122060556337312)) (node (node (lf 46732801187861) (lf 3506487) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 136351925076026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448523) (lf 62129454243913)) (node (node (lf 50031738707987) (lf 3375481) (lf 50031738707987) (lf 50031738707987)) (node (lf 94902964506261946789871642) (lf 138554572243056) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 47834326425623) (lf 9298240007368016167116)) (node (node (lf 12013854883) (lf 12214919222) (lf 12013854883) (lf 12013854883)) (lf 35738356260913) (lf 999920078253867210) (lf 13651140118577370775602))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 4228259887) (lf 524328) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 15504007331)) (node (node (lf 1237015) (lf 3457353) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 119860189937736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16174948557) (lf 136904835916005)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 846779546229620890) (lf 999917878962077846) (lf 132507192090831)) (node (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (lf 14161600707) (lf 121510733455565) (lf 8121147497))) (node (node (node (lf 1695919) (lf 3375385) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 130307766132901)) (node (node (lf 7895918115861830975622) (lf 3473751) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855785096552431766) (lf 139652204838996) (lf 855785096552431766) (lf 855785096552431766)) (lf 14430134467) (lf 131407546245323)) (node (node (lf 6375858207) (lf 524293) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 119311441764505) (lf 8855513644349823500462)) (node (node (lf 100617059360931) (lf 12080783412) (lf 100617059360931) (lf 100617059360931)) (lf 125907840311491) (lf 52232909938719) (lf 2072701)))) (node (node (node (node (lf 565253) (lf 140203706269886) (lf 565253) (lf 565253)) (node (lf 129204227498147) (lf 1917073) (lf 129204227498147) (lf 129204227498147)) (lf 127007083520195) (lf 14967087321)) (node (node (lf 14161207443) (lf 3309867) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 136351656640566) (lf 12550840499) (lf 12550840499)) (lf 14832738501) (lf 127008828350631)) (node (node (lf 119309428007061) (lf 3506535) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524816023593) (lf 138553766936676) (lf 66524816023593) (lf 66524816023593)) (lf 121510330671253) (lf 139104127639781)) (node (node (lf 10805813401) (lf 17046683653) (lf 10805813401) (lf 10805813401)) (lf 105015911309471) (lf 104576584825608357357961290) (lf 1085498367650955440))) (node (node (node (lf 684626317392527492) (lf 3260675) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 48933166948361) (lf 6913040483)) (node (node (lf 99516339626131) (lf 3440955) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 14227767360) (lf 101716973740197) (lf 101716973740197)) (lf 13893198023) (lf 57731273269289)) (node (node (lf 102814874558611) (lf 3473785) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559987) (lf 139654889193596) (lf 105016045559987) (lf 105016045559987)) (lf 103367511432038939215052822) (lf 9298226494919463764140)) (node (node (lf 1351717) (lf 1105984) (lf 1351717) (lf 1351717)) (lf 4362592305) (lf 990912328639266970) (lf 15168323762))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 14630469672) (lf 7449468971) (lf 7449468971)) (lf 128107132035209) (lf 1876069)) (node (node (lf 47832447000599) (lf 3211601) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 131954818023496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5839167571) (lf 136904835915977)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 66526426882133) (lf 132507192058031)) (node (node (lf 1026915284114751620) (lf 16107233392) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8338874188302428700867) (lf 139103053766813) (lf 136904835801273))) (node (node (node (lf 270353) (lf 3277083) (lf 270353) (lf 270353)) (node (lf 35737416605737) (lf 126455917625396) (lf 35737416605737) (lf 35737416605737)) (lf 981897982156300482) (lf 1062977070778040484)) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 15705227350) (lf 31339772813353) (lf 31339772813353)) (lf 8043744303020015894674) (lf 129207851638955)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 136903762043081) (lf 1974385)) (node (node (lf 819750800901554310) (lf 12483436602) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377215173) (lf 14967070927) (lf 139104127525053))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c3f186ab0416040c10885870502033c511800f1869082e18e810f04160f1a688c1bf010e02141668289053a27ec182838905b2035c09289ef1a0615ec5074d0f8ab6042c01d8591140d343614982d89a170c9c14e82c89a130fac3324d0787ca103c2234d0589ca20d2681c289053a27ec06f8d0187120b6267fc69905f133f60f7868c99f7012c4b182c905a20a8c0674cf98db61f8a67bc831144533d629e843d021533ce000888d1073251c41c485b90b60192678c0df05b533be14582d899db02c415a4c2d816a30b2675c9a312be01ec16b82dd034e0a5c06d8b5099d30c54146835d0565339e0df870b1769216642c804899b3022c04486ab0d823362672c5f10c6d338e26f80b50a11338619189f299bf1b1c66ec3ed0cc920de5fb8664906b20dc41a4cdb882e14e266accd5128133663d08a2299af1b045114cd597f61422669c0b5056933461f6866517ea141a667c7bf07b632f42d48800999b2fac3334ccb8f5202d40e68317056d33261e784930811331e27785ba998b201440185ed1875314e26b8c529987027407a4cc1893a126433e4cbf8ebe07e43514cbd972e11fa65dc4a300ba17a439f4cb9893e100a65bc57b15f532d62c8857b15a932ce35f86b90d662c6c26c8ad89963127c2044ca1994232c452c86c515b132c636886c314c132be3af879e995b021c0458a0f0af618e2655cafb0d5a2bf2650cca1163532a63558025004e25f435f86cb194f26344c48ca58c961a02651c3170076043a650cadf0d96299a64fcc9d15b61b2c5314c9d8d621acc52c4b678bbe2d9a64dc763103932662c98638992f108c3504c958aee3032649c7a1192309ac3cc48d7924e235a210c6050842155a647c1fb05e932365f68938991721344a04c8984960172643c32b0fc532160f282f499071d5440b4c8192a6242a47ac93d11e92e6e3468b9b041d31fe5b6853898fb254c4784c7b86562eca63cc32b0fc931de140821298eb0cac639c5830fc931c65dd890a98df1aac36d86e1118b262c00f898690d321a449188c498db1cc41be880290d7105c344484580ca21144354c6b86ca0cea634c7bb0e0530fe27a8c3e98cf0bec3f24c658f6a142a631c3cd0861318619387e698bf0ddc4044c5d82920d6262dc72b00b9225e4278896912724f44494c5997d2242a62bcbf7176d007e00f801d17c531561ff867c98a71cac3d04c518e52200a61dc72f1875313e31f8688989b18fc3464c4b803e007400c87e10d561b9c36f86e512ce25dc4c9898b130e0a0431f82130cd231264868890988f1864622c76f102d310e21286a0988309cc03c48c38af6305a1b8c8c306e122964a688a4987f17f42a94c3d91aa24364a6890c98771cc402e4c3996b6223a43dc90710f530de37387e0927710942ab4849909224ea61ac6db040130ce1bb83529863007c00d8c2c985f100402e4c2d89be142a615c29d064e0bca614c8a9041e309e4258894984b1edc45189531251308e23d85c09843181c40d4c1f8e6a017260ec75b1031306e2158558929725344a54c198aea1f9260bc3270fc930565cc8950982715ec30386390aa6155c27b84b90fc211442184c118af61f92607c5750fc13036276855498172d6c4514c098af2136431c4c0789da15c4602c6070aa530062778c00980717a402e4c018b9e16ea456c84f11592ffe3ad881697fb142c5fdc84d11d92fe6206855497ef142c5fac911124e23aa5f9c8ed17e3241c4554bef91aa2fb64a688e697d72dfc4544be992a625425f3c6110ab12f9620a868897c718fc3344be191ae249c49f4bdf8b0e1f8245dc85111752f762128bc897b71b5c3f048d9909a23625ecc71f10052f5e2c587e097ab15fc3f04bd38f861f7225ac41b0a7212d43444bd191ea24f44ab4bcf8af61f825e6c6090c712f2e3e784e30be6106c29c4bc989da15cc2aa4bc7853a0c9c17a4bc58af62f0e36d87e097830a341b282b2977f0a2c17f81ef056e1a345dec8a31777254c48b4bb9893e01725dbc3ed0cd12ed631f8666976716543f24b97892a2e5a5d8c4ed0aea154a5d7c6810cfe1284396805c975b1a0433f84a108052e9e2638ba697571dc42638078975308a43844ba784ee01e25d2c497048601725d1c1e503792e861118358973f0bf435687ab0f460a040f781cd0d162e761068b9b922e2e664a9888e972f125c4004b958f7a0d1c2dd4b938ca21efa5c8c761102d2e3e07180e116a52e3616b868b171722d45c4c92712392e1e0df8682970b0e9430d881e970705242dd4b818b8620125bfc84b12212df606f82d88f5b1eb41f6855d0a0d2dee17d8b7983de0b5a5bbc53b0a122db65b688f096eb0d243df4b73908e229415a4b718ca61efa5b7c84711ce14225b6c85111c92dae0ee868296d3156c35587e096bb00040e78b5c96cf177402e4b6586f62d5a5b1c7030e12093c24b805c90cb2d5c401485b90ca20ee024883b10b520d641a800096c3196423e870696bf00045aec049106a251442c4b5b92a622ba5acc6c10ccd2d5e393872500b92d56212855096a707c40f98b518002019441c894710c92d3e4328064969b0f4c1e78700969703bc2aa4b498192149a5a3c31515192d16546831f14a52d0e1818a8d062a29ba181c303061229ca5a0cb41163a2c9c3568b3496832d0458b86b516352d0635786c11649) (q (ReplayFast.packedGroup 6 0x10240e682b7115621344768d0f0aba281c36f843708c1348e26f86e50dae281c50d855d082e31fe63f8d0e97c71a4c4fb82fb09be158405a8d0f11ca239c47588ed10a2211c425884d11e2224448888ab140627cc3f08be30a721f3c6658a1b0dae285a5f1c6ab17c6286c36f86d70db6281c50b8a230076073463b4be38d5610340458085082e281c3728461142e0f840e68be29a3f1f4c697469385f6137c60b8d37065627ec4f789f31406037c2b0853b11e223dc428884b111e239448e87e10d26281c01d8c8b1a3e285a645c6ab0dae1b8450d8a2303de2dde14082108d271aac04580850dca1b7c50b8a1b0c7e07bc283868d07c2103423045a581ae282c50784df0be2170c0458087010a2ddc4fb8693144e1f142af853b0b4a23c405380b510a227bc4728937025a141c17d83e11a451a4e50585c30be22ddc4fb80d70876283c26f8067134e322c4f780fb01ee158405a82a91a1e239442888f10a761f2c3e78a2f14361f843df87e50d260ba440c4c8b93ee021c042804b12c6322c073832901a604b2645c0d71416283c26f808b010e021403389a7009e258c4fd80fd0fa60a2c00780110126026c04e812d05f627cc5018c8b116e213447c853b0a8215742068a0708ce1b942048460991701a402682db05b207bc1c383930712286c51789ff10320d643b2822c96ef021c0428067134e2ddc6458a27182e03ec195812c9917035c50784df0116021c0428067134e1f142af853b11e2214447289370a0e0f8464580fb1a4a04b2645c3e1141e157c3e28c8b01ce27bc6958a0713e60c8c44a4d2b941e1f14045808508d21aac67087dc9a4b0bec691c7dd13e61aac3698469140d322e043808500ce269c07b80fd064a04b25bbc0d7141e019c4d380a7012603f460b8a270abe169626f87c516ed10ee5058a0f09be17c42e1808b010e02140358067134e013c02589630b4a17bc30e8d250c3e34cc645843b01ae027c07e8d29002a0f5c1e88461140e15746918c79064a289c09687c5014e2dda691ca0b0aba137c04380851a5a04b417d832913e6289c36987c50fba14ec67fcc7d126d10ee5058087010a10ec2af8561144e27bc0938c791a5910ee50587bd1a460bec0458087010a269c4b1843b13de049c05380991a5a343c00a8c791a6e239c1eb83d1144e27cc42384611272281c44ac6d30fb910ee50587bd1a460bec40184df0be2022c0428cff0a0e343c1f080a7016a27dc69b82cf037e34c440c8353140627fc6958937127e214442588f1112a14ec29c80df020210344fd846105f2281c0f289f30876083a695cd3705f634ac69a89fb11f2037c1c48293109a22dc16c4d319a6e0bec40187bd0be201a40268387102a34c447888f910a2213449b88b71a5627ec06f82d91a720a4c116835713fd34e602689630e3e077a695c2fb009a258c60b8a2713e6077c3ee86cf0e52288a67fca0b0f7a348c2f888e510a223c467f88151a7234c405a8d3713ed33fe47388471272239442888f109be20641a98a0313fe33fc69a89f706ba34aa67fc7c50fa61f3c51389fb143633fc3f04d3991da213445588e510a223c417d85f1102a34c43d487d31a6e27ec4fb83a1056a280c1ae89fe9a631ee450584df0116021402789630a7614e406f840d13f60b9c3548a1b082e281c23084670cea0f442044d2389be17c40458089010e02143f2812b144e280c4f787c50abe0c8466c8d0f11ca239c428884711e224e469887dd102a1aac419879f1445336605380b5059627da645c5a51a66013c025861f0bde019c035861d1a4a1ef43dc8a0b141e137c2f885c30ffe348c64589ef0ac234a469c87e51a62289c50188f10f8a0c8442888e5126e141c3ee83e10d56336433e8a169a7320640358ccf06b601a40268d2b13ee0ddc1158707143d34de3e287d3144e0c9c4fd4d3585f601a44d3853b01be27ec60b82f9144e27cc10087dd0eb61b3c5114d2b8ac202d46878bf31a5534ce033804b01460532698c7e505e6289c4fd87c51a5f037c29d4d2b80d2269c02682fb056a0a2c14689fb13fe0be41ac822d0eca0802694c067134e027c07b4c8b8f72282c50784df0116021c0428067134e01344b18d291a5a049c09680d7013e03f417d801506520f5c1e881dd144e118434187c50abe281c50b853b0d8e23e464587dc9a53283c043808500ce269c63c8a270f8a157c6948127025a027c19280fc9a53137c0438085014e34a2691ca0b141e137c2f8808b0112021c04288150f3a288c69589ef1a46289c3e2855f1a5e029c6968d299a1e0b14472812b10a2035c6944d2f810e021403389a7024e04b41748d2e9a47021c0428067134e1f9469183291a5a049c697c09f01f934b602589630132034a695c04d009615846938a271a4627dc1c080b50742343c4fd88e50fa6037c4288d2991e214ea693c8331405345668a82b49a4b004c00785a50c0e13fa691c06900ce0ddc60b83aa9a43022c04487550e321e7268fc3ed0a0d34761ad82b29a37180431b4d1989be141a68bc7430d11345663e88a29a2713f40a54c5998b2199a688c743102d343e26f85089a0707ec3544c3583f61a92466c5d31009213e24085c08417213c4664103940627cc4ff8d11014e15ec50781bf0ab601a44d3804b12c603fc18e8d0f1a06035c06f82c913f60d6c5e382f303ca) (ReplayFast.packedGroup 6 0x174c51586930a5a01a402689a700d610e46c387531046288a474c93d11d1361e32986a1085e004c27d847d0e121704115834f0f7d1a4e19086db144635d451588230d2532b615287be921f24f4487485190a2289c1908cac9b0b1bfc2e04d4f8c7e1acc6a74d178ae6345a45cc8cf1171358e326867c9a9b358c6a64d838dfe0d626c0c653143d35fe050814a9afb1d9440b4d7b853a1efa6bcc63f0e1a33726bbc3ed0a1d35d62e981029ad7026c1a94d5d8a3e049a69cc1cd056d34ce29c86891a532e2447b4d27855e1efa691c3770755040e081832119f7022c043863899b319343df4c338dae1a8a5f8c6710f7d27fe2068538922f0a8c3df491188fe1c1a2d2c4ed0aa1040e190804b009e040c5078cad0ae2289c2f785a51a7123b64768bf1056923c66938a228d2735ac51741038ab6284c190804d0096258c02785c309c6214451385870b2a164450585ef13de281c0818a1707da141c47288eb12a6249c47888fd122e24443498a2f0fe21f2c2fa85391a3e167c5b6840d13f611ac50d89ff1a96288c3618a1f0ca61a8435487df03f627cc0ef87010e161ffc33581cd19f627da4ffca1f0ea6350a349c8170e86357450d87cf082e1a4c62749518e3e287a457cd3505b1040e4288a27009e012c2c385ef0b22281c2ca89ef1416284c271855b00d2019c2e18103145e1fc43e585f5115e27dc501895113f60ecc06f83071a3e0e4c47988f9129a241c47f88b70b420b640978289052630ca4a8ca2f0f9627bc296806900ce170c193829d0fc6348c0538cd9059a0ddc33887bf076234a461548af8f9602d46878d2311ca239c4a9894d11e2254443c8539081a105c50d864b0d4227cc501874319460f044094103809e012c4288a270b0e17bc190881b070e205c2c88a070b2a27bc505852d0ab601a4026806b0b86280c08189ff074227ec18388af13ee0a7c1bb88030e521c7c3bb864b0f7e34cc1ab822d199f003c00984fe915f037c3e980b50516343c16c8b5b11c9040e50183211036156c03480670b860cd41d58ccf1a1e239447388ed12a6253448388af10f2224446488ab020627dc189835d051a0ad2081ca03064e1f8c35586e10dae288c50d89f30f9e0c74140803b0206084a667c321102e01a4026806b014e02d44fb8327053a0b2c16687e30ffe076437086d70ce2333c11587070eed35ce37187a09ae3213435a8a229adf0b645c782d690cf219c03245a5940620cc2d24d6d882e14f2428c8511a71211e4238a2a90a30c84501883310a135ae6ae881690a321445114d638ea6287a426c08b01121aac426485190a2205a6b0c7430f3935763b28a1e9a2f13b45aa484f8022052442743219aba28ac1908cf7944e211e4178a0286430c84423891d8b0e1f92423cd5d14560c842c3884690a31d5450f48478fc2358450788470f9e286c36d884b99ee280a423c3210fc21aac6b08a0f0be2173c50984e3108e27ec60b832913ee280c4f789f31062288c36d86e70dc2286c5038a17082e159431f853911e223dc428884b1216247468b8d62908f1fb427186ab140620c451186db0dce1b844f98a1b140e285c0f784170c7e1a3448c891d108e212c49588f70f6e150414580df13ee31e44f74b998f6e083c5cc89289ad31dec3804d67853e0d4a6b2c0c90259358e04580890fc21aac36d879d0dc2286c3858c81142d35863038d5d145628bc6afc825140535762f1832097f3035c5fc4d5b85160aca6acc35b0e16200a6a9c0a71aa5355e1c387431031355606182ce9aa70f842934d519a621efa640c1cd1769305664088ae86430c843038c149a9f073433446fd8dfa0d626a6c08b01121e7a6a5c08b0112352636d879e9a8f1b5c3bd4d458e16199269fc50717762392675c0b5056d322e0f7868a982b28bc1908a0b0be2170c30f85fd142613843f88d39144e1f943f08d45143630544fb8c8b13e6286c50b863f0f921aac0e68d3f14461b9c50383ed176e242c4888851109624a447587b70a1a0a2c05a89fb065227ba645c6e11a8522ce49e88b2982b1f2417d87f1182e31e44fd89ef140627cc1c98ceb142e1b943708a07144600ec3a28c8b182a204a675c1ef07261f2435587f109c218fc4158a230dce281c1f6856b0076141c47288e712a6211c45788fd122e22442cf868b0d1a083c2578751082233aa48dc93d123535163f086db1a8734fc5114d41839a0acc5f58bb69a7f20ac5014d3d9146242c282c2b70a0a19a266ac56d016a33543ee4d399a7228ba69dc719143d34e64148a02986730cc4ff4d37809a258c0d881dc9a6b23e448388b69a63003c008865c9a5f23cc4a6892a9a5b02d45f1c32713ed2db63e784df082e0fb429c8b6d0a0d1a4e35685a5944610ee6908a1e864310ec5058a0f09be17c42e1808b010e021430f85a50d26289c50187c50abe0c845f189371272214442388f111ce14e46878507081a029c1f0812708c227bc5038d1f016a105c1f689fb13ee286c50b8d2b853a349632587be97c720a44178a2f17c628aa190c087010a0bec190812b13dd2f8e3e2808b01121f743558833144621363cf87a10eb61ca450d86af142d1a4e3f285a5141e282c2f885c3010e0214025896305f61a4c4fb8be313de049c19480a701a627ec4f980110fa60a2c3f08a0b141e022c042806b134e013c4b18d23142e))) (q (ReplayFast.packedGroup 6 0x279e3f687ef1559278e11e8702939f0f3c1fa89ce937f003c15189be93bf01640a549db804a008c16849d7807200dc35449d391fa1a3429bc53705b5273e38089a50e8126760d7899c939707345e049c7952e0ca452149c38b4e176c4d2805c937f030c4ddc2cd0596092c0ef49b789de11f423a85a7080a14824d9c28d062226be0e682b2935711f41ef49a78dca1f9a4d2c70104861c224cec23f03b926160e58bb492bb1acc6cf49598aba2db200ac9950029254e4c18952929b25fc4a6494792f2251a4a2c971128924f64ce893c926b266449a4933934224ca498c991126124be4be892e925b25b4496492b92ca24aa494c98d1251249e4c48926924725a4491490992ea2422483c985120d01e64b18078920b258c48248ff92c223fa019c021006500a64ad8028918f005c46340418042010201fc021007d006603e802b003101e64ae8078801b003403c400b801601e2004c00900f100564ef801492a7272c00a494d938e00524a3c9bf002925164db8014927b279c00a493593c60052499c9eb002924c64ed8014925f270c00a492d93660052495c9ab002924a64eb8014924f274c00a4923935e0052484c9bb0029241e4e78014920b269c00a48ff934a0052037c06f002901b60368014807300e400a4037806e0052019c033002900a60148014918f256400a407180e2005201ac0350029012646380488003231c0004841920a2102421c923108520fe491883e9117248c445483d926a20f2444c9351111215e49a88569137251c44d4899928a2262438c93d10e123f64a6892a8123253404848f9929a23fa45ec94d117921be4a9886e919f254c47e4861919e2182460c8cf118121f6467887c90bf241c42f48d1920e23e21e5c92707951ede49987b6910324c43db4871925a1eda437c9290f6d21b649787b68c93242432443cb91a20f2a0bcc88102f10246436809090c321c4048485f90de0242024c8610091217642e80489087217c024400190860002420c841000120fe41f8000907b20f40004ba98cb62ea26b7c7d11add2efe3e88bbe87371d141cd4d418d963502638c63f18e133463588cd0896b1f3c25a4b8f805a2e3a5a9c02f16a535460508d5099ab1adc6bc431b86363352427c4fd109d371e3e98dc69b8b1ab46ec4cbf807237121d7c6d9075d32061538dce97571acc64042838cae32fa0fac0391755039601680e4832f020414140b980fe065a00dc01b0171074600e81d083a700740e9403d805e07d200cc0190079133e04184ce98c700e46314cb9804e32e2658c0271961330e01a8cc2886f00e421b442f807210ba219c039086510d601c8434886300e42184407804e101a020c0330081136e04584da819b008c06640d180460342067c023019d034e01180d2850f022414341a1810e068201fc033007d2e9e01c8ba681eb00d407a40f7806a03da07dc03501f503e601a80f8840b00dc10241ff806e07fa07ec03501f9100e013840281ab008c06a41e3804a078a101c0370405080601b82008813009c2044405804e1012205c0270815077e01281de83c300940f041dd804a07726c7c4931b1d33260138cc89c0f159c68f4e0580b60e12701c47b0b6d380623d87069bff10b43544dfd8f3612f43d04dfb83ca103435248a7927a229a6fcc71b0e3a0172431c22106a1019643180649bef090c1164df58c02206a6f9c60b103937c62fa84e30a7137be3de835298d31e6c24e879e907320e4000425798d20d4212ac25704aa0b5a6f6cc03100937ae2e188089bd306dc0da83509bcf037c51e4de5847e0d426f1c7d103e2191c345486989aa18ca1cdc7470e920194434839a9bc308a41a84d6b855a35aa6efc4f50f7d37762718ae89bb70ff433e4c5b86b20d440ae8b628e731cb462d47378e6e016c39c4d51814635426ecc63f0f921d143454dd785260e5419d4dd59baa1f343e98b069bab2a4c3e58aa29ba71f143e38a929ba32cac3e58afc9b9f07ec17c4dcd80b2015c39d4dcb89de17644028cc71b9316dc127815d172e01721d7c64b08461a921d6c3af00e60eb261ac6571869371e06f85650a7937161cf8ba69b8717b42f5805c9807179c6014dc180b2016c1c04dbf859a0b240b380ce975b2eb4013868099a318fc6684dbd860a0a4c6ddc38905ad36e614487be9b6f2bbc4a684e1125724ac3db4bef97de111a61ecc3d088d36d63708bce988300dc6204db38ec60e8c40c4db18c322e426d7c023004e149a6d6c57f186d304e21d8da50ec21d8c3aa875b13b601e430d881b02fe06246094dab8dc21a126d4c3a91035369e12383809b4b181c40b4da3851a0a2c5454da189da15d42924d9f839a36446404d9d93c601e26cdc1890ab1366600880131a4d365e2dd85bd07b612026cac63f1645364e0ae85be989331241074863928a218a6c8cbeb0565363e1e7848098e31a2463886649b1b008c0b38c3a9a5f1edc69785389b17008c01385289b130a341594bf58a0e2fd43344d3387420be2349c7cf1a65040e08185d30206173c3494d8785162df2473c6ad0cc91a4e51588510d260c8404580870b86282c31c855b0b2a16444f78a071096286c26f841711ce285c04580890dc21e8438b8a1e91cf0fb4358850711ce253446a8447007627ca349c3210116021c3498a070b2218e2349c8510642287c0818d7d145e) (q (ReplayFast.packedGroup 6 0x149c57b439b85161ab431f8bab12ba07bc485836b17762d6c34582db05ae05d41cd4fad90622b427d5cd6706ae09bc6fb4fa98f660aca4dbc4ef1ec6173c78785bb136e16fa7b6c5e3100220141278f6d00ba12747d3c6310c7606040d04f6d82c6059c7b64fa587420d427d1c3ed09c23e867ab866496bb071c5ae4e9f8ca63a7a7cfc643051e23f27cec32705e13e6e1b285c71f330ad45f985089f2f1dbc40f4f95830603d27c9c6550cae24c20bbc4b102ee2d3a130c2d904c20b6a7c8c4e5081e14f27c7c0a905220ad2617c5250a4e05ac6174f8d8016003401a4f8b8ea61a8a7c4c023004e14aa7c3c5551f0b13146314f838ade15945814f81856e2fac77f4f7f8f2a18ea7bec08300fa112c5024f7b8bea2bea2d0c4e10b413de62af8eb09eef097c5a74f7590fa23ea00dc1370266006a7b9c50b1ee32fec4404f6f8626334a7b6c5e30a5618ec31a84bb09321f8422b84da9ed7137c52d4f69849e0e027b3cda10a4e17847b2c44f079a10127b1c4ef0b9e14927b0c5e108093d7e5f9850a9ebb15ec57f4f5b8b223aea7acc6090c0a3aaa7abcb7f10d93d56015802f13a23d4e0e6820e90a3021c04588510c6d307e3998c1e9ea33b140e68a1499f7193438f8025004e1a0a190c32119f53d3e011802712fe178c2954321810e022c190863a9e9b178c7a5c4ed0a493d26018802d0a793bb62e985fd0c690d8e14683631dd93d1e1f7870f1b953d164d98b089e8702d42854f418d121ec429c4f3f83de393279ec3cf1e77124c2024f398c961bc279bc5770a493cd627785d90a49269e2cb89a69e67124c2df4f318cfe1a0c37284029e5f0c5c6694f2d98fa234a795c71510b13ca626f85389e4f0aa4153894696ab15fc5aa4e279c4e16fa792c58b1de53c4e78985b69e471c5c33e4f218d063c7e4ce87069e3b13f415487be9e370a9c78cc65b0f7d3c5e01d84469e2b061c0524f13830e16fa788c1fd0d513c3e0ad809501993c360ad85289e171c7c4044f09881a1122783c1c1056d3c1638f868299db0a341b18cec930b1c544c24e6d852639b2781c3e908953c064fb8009001a002c496417387fe329209cc173011e04e277fc63f0d6619a212ec25d042d3bf600589229df7002c49a4ef9916222f419d4ef7834a08cc10b4ef5915621ec0854ef387fe1482778c1c116bd3bbe1fc85209ddb02dc15c4eeb89ea160c7454ee99b8a3b9e5c4886c9dcb18fc6a04ee395061d1453f4ee18166043a76fc80510061cd45b34edd8dba310a76dc6430c8220e276cc1b504553b5e2cb8eba9dab137c5834ed395a20e245514ed191da343a767c86f1216199a766c5831cbd3b2e15382a912653b2607785818b0210942aa4ec783f610b47554ec580fa0204109425984b2098c1064ec38a0e18f41f086829d830fb43354ebf8afe396a75ec951142d3aee37287e09d73160c4b24eb793121c7c4c84eb59472160c7324eb38b2e396a758c4df0a753abe14683631d5b02dc15a4eab801a002401b4ea98c9a1c8c3414ea78076112a752c64b0daa19fa6e5c1cd0cd5372640288011b9216ea6c9c5d9100a200412784ef1b16372c6c9871f0e6601740ae81670b7e14a4751c4c11b1d364e2ec88051002093c2778d8b1b96364c0b3805d172e16fc04a8e269b27093c27785d91b161494294858b0942101402e83cf1b253a863238b509d3f1d4c3504e9d8e3e2cca73ec28d1cf9140e15b87b10a0619a274dcc0b13653a665f582b69d2f1b5c6524e95958a1b5c5634e939432275442d4e91839a354a747c6d315b1354e48688a50cd2354c15b4e8d89da15dc745c0ef0aa53a2627488fc9d0f07b40f48b509d0b13343ce4e838aee1482740c6810cfa09340ee4e7f81de0bca73ec3611cf707241594e778e3e39dc6e188009cf313ac274813516a139de39a864d1006092c12086830e061c1c1fc84c3197939d61f081bf194939ce41f88749ce3004c0d68bac9cdf105c3494e6d872a0b62735c4c7085d39a632586d70d41399e325867c9ccb1f941948a389cc720f444e82169cc3163c72fc3290fc9397609b8b5e9cb71b7c3f04a1394260034004800b120d396645c82d69caf0a3447e4e5586521f8a729c7f30fea2c52257c4af169d23765cb83df0942127c400446d88da20f446e4e519ca20c7c18a8a509ca3295c18c8a7293670d744d94e4f8fe61fc45564e4d85260b5a10dc21b0e09392e30c861b0019392625d84c508cd391e71883d90aa9316e1148c5a9c8b2acc56483890675390e06f853e9c833904529832314693906187830d146138fe0c3814c9c7b1b245364e3b84e209d40de4e3983f21aa271bcdf90e0138d603b84c10e1226941154e338fde2aca718c039006a155207dc18b01f538be26284369c5b1fb45864e2b80ea131407a85549c530e341ca8a8c9c4f061c0a54e0d9c1a2cb2712cb2114da2cac551863f0fa233f2711c02500460b32710c65b1c3f0a843df4e1d8fde1fac55d4e1b89e219643df4e19831603da70bc3fb08c138561f884609c27062c07e4e118caa1a82367c6c50d9e2c72020c0850081383e7078a53060e28c2707c31d060a28d2706c70d1631382e0018005055d382654b89cb14dd376652080df1529373e00981bb08fe1c226cfc6590cb600526bcc52702d214825b6c2a309e61efa4e1c3210bae270a4f5c0f105e5) (ReplayFast.packedGroup 6 0x25e41b587e11fe63fb400a4ff38dc23fbc4c44fed800a000c00382e1127a3fae418897882ef0b840bb8fed12c905de3c4817712fd1e263de85871b5d05de1448983053a25c406f87d3172a0a7c4ba878912f20e2416c88b711a222c45f688b9000e0014001892305c224f43f784df0ac21edc29e840d1fd61f840bb89890dca1b5c4be83bd125105de2b08007000a000c0bb863f125e1b7c4c64feb800e0014001892312e22e544c187bb0fbe16444be83bd131a24c435086a50ed207fa3c4c003000a001c170893d053e25d43f7829d12e22e544c182890fc61f94355855b0b0e16444bf897d09be3fcc472888f02ee262436b86e11252248c00a803b03de3f2c3c4821082ef137c35587d312c2256c0038005002e000c1f68feb131a1b6c49180150e1a3e84320864302ee19ac0e5850b1a3202cc05585cb16bd3fce14e897101be1f4c14f897505122d6c63e82d91a3e0e1c1ca85f1103626820bbc4df01be1f4c4b0895b002e242c4898b5b18fa2fec16c82611a3e371c2858177015620e27f5c7d30c7e105c7eec8811b1723446e34b9585c2014c02882fb172a25b414f8fea972b0bec7f98bb312c90b864c182890f7a001c002800305c2362c400880512fe0d6c7fc87e50b2a1644495897d172a251414e892d1fba3fce18b89689fbb3ef41f68eb6972b1f942ad880506b60a243de8007000a000c16987d301be25e41838b9512da0a7c4ba8fdd071226847f082d90bea1fcc2f888b1120e22f42dd812f1bad2e561698979060e0d6c3de8d8b12fe0a24003800500060ac468a82af0be22e547f989070bea26827fcc2e1100a0d6c400870b0f7a362c4bf89830512001c002800305f60af4496900312e23fe42f89001131234544b285950fc2248c35581cd12ba0acc4c688a91cb62dfc4be83ed1b95345626f8561016a345468f4ff985c220147fc9003857a014c02882a507013fe617d80050006001c1708805057a24b4144835b0f7a362c800898912462004385895d131a0abc19689791fe616544d08ee9978635be415801485c3260c00380050006170c2f185d312fe241c26f900905f640044c48ff9125e16443f08e5b0d561b9c494801512461f3c31f8d6f05c20f9c20c900d0ac22594194832b12e225e449681ef050207345ce868c85c3001400182e10ac22594194832b12f20abc7f9882b134135be0138021000e1884717846085c318fc3e784df000e001400182e11ade0a94194897512561fd48014d6f8c7e1f3c144897103de35bc4d087f11dd135be4b882fb0512206c7f983871c163f84195896485c31f3c17d828912c2256c00b85f30bea268440d8ff3070e0b844ba89710fea3f146b74ff98bc625fc4c18003000e00142e98907201240044c482fb09be170c144855d07da141c4728b5b18fa401c3f085950c3e24ac7fc85f51342206c1c382e112e2402e3e98b7c9ff3001c00280031ff2347c3e5894513420b8440d50079306178c4bf855d0006402480089890b86008c01087df201617c4311900712ca0ca47098126a01740243ef86ab0b86260c2f1897f0006001c00285d3120e40044c4900b131a2f0c00a89311afa26844158978a01b141c4758b7f0cca2fd438581cd10060af44b6500b89be15741f6850711ca2eec3e7863f082e256434485f50e86205c4d050018f764002804c9830bc625fc0018007000a174c48385c30f76015401287e50b2a164430f892b12fa40247ffcfff131140263f2855b0fc60a24003800500060fb480385f513423fcc4ba8fdd12f20a74496831306ba3ef2803c4df07da141c47588d7184e2dfc4728c7d0d56001c002800312b2347c4c689450db60a744918015125a00ec7538317039a372c3c382129ff3156c00380050006347c66d8539128a26342068ff8a00b0734491500389be0a240038005000623f444088f317f6347c6718945053a25b2800c00700aa00947ffc65f1d6e3cc27fec71f1e613fee1f681cd17e93fe63dd82e30fbe1a927fbc6df085d3fd63aa89909fe7206c40b8277074a01e43b589909fe31a3406e8e869fdf001c00280030db61b9c49489231dca25f27f6c05300a20a7c1958feb8706276a7f4c3ef07ce2d7a7f3c4c10b7d3f9600380050006382c15e8bb31fba24aa7f1c7bd0aea36ba7eec97512e20a24003800500061f942ad897907120c1c7ee85f11fc2181c4a94fe192c6001c00280030fa6037c16c88b711a2347c75884e3129a364c4834fdd92e225e4183897507121f941448fdd102d3f7e64189909fbb15ec2c38591130625fc4be84df0fa6037c16c88b711a2371c20b898d1fb71d944c84fd98342189c7ebc17f1035336e3e78cda9e9715c47a54fd58e461c8402e4fd381920b2a7e8c05900ae1cfa7e7c7cf0a7a34a434643bd83de037c3e784170d7e00ec6e388f711f6309c43e88b9042204341de82dc9f9b1b9c2344fcb882e159401d8dc71e5a11227e4c37d06fe01725dcc80310020df41bf8bb89913200c400867f02d632221dcc8e511de2d6c43e82d9077204227e1c37906f63f0a7e3c2d91f8b22e43db4fc39b86017425088009f83364c2ec880510020de41bd84a100b93d0e26f85611e853efe0cf863a9f7b137c2b080b511da142a7ddc4d908cd3ee61e684369f6f136431d4fb592321a2a7d9c56119c52dce5b988b09f630d4c12083589f5f)))) (q (q (ReplayFast.packedGroup 6 0x161c7a75021904224d280fc2271321407645c82da915f22bc68f4d8b9b1622da808c4e12021406e5ad82daa03332944c650178c7a1efa80ac4171b8d404e306881aa02302d47cd4fed800e001400184e109be3fb25c6c7d103de2e340bb82fb05fe388c4b6430f971639320bbc007000a000c0bb8935061e00544198946a01f001c00280030b86174c48384e10a114036244848b1a313f7e3de8fdea00b001c00280030c7e24c43b2898c9fdf0d141154fed92a618444834fdf8afa154a75cc2270e050c3e75c89a112f2001c002800302ee24d4417830f0f1624f2705c82f127924961c982d6867f20a44d0430f92f20c3c0038005000605dc49a805300a220bc49e880305c20af419f8380861f001c002800302ee24d418789a11fbe00140038003124a253401380230f7a178c294430f861e0b847f78e0b004e008c3de8003000e0014492894d0a5236bc3b0861f102d3f9626c8468924b001c0028003061e24b44bc8fe506b60dac492893c9fcb001c002800302ee24d4187892d12f20c547f289a105c23fb44b28ff92006382e03c8db3074e382a801c60b17213fe60118021033a06240924ff58c1a01e27f6c0050006001c49682891fda205c5c8876300f23fbe1d283a91c153fb60038005000617c4303860b0c1a260c03c8d15074e25127f5cbf9102d3f960038005000605dc7f1c82912690c3e1878eb913413f7e410893c9d73001c002800302ee381e49a882912f10c3e18789db8c0e3f7a187cfdf1306276c14e89710046008400185f11c260c3c4b281290c4e04925fcc7630ec201e2187c007000a000c0bb89350f8e0a243de80270046037c18782d9116e23447038f7909c6253448385cf0a51276e14e8971053e25d41c3839513420b867fa881882ef05dc170896d053e0a744ba897113b62fe41c383951342206440d87630ec2186c03c4bf993b62fe4170896d053a25c414f897502ee3f8c4bf8007000a000c3f187e51b5a1aac37086db0ab6160c4be8923131224a4495830b1d71276e00380050006251c170896d053a2fe44ed829f00a2014c1c18fe51342001c00280031add2fe60bb857b17f13dd63508f5f8d4a1d7c0ff4eb980760fb4715c63f03de1f4472688b1116a243461388d717121994108844b0d161c2c6b0c27b099a35825fcc7e10d560b844b6829d12e20a7c4ba89790712001c002800312460cac49582bd05f605dc7f1897f05121ef471580151d7226345ed86df131225f42b5803b07da20c449e88050b86174c48384e1201a141c3d288e511d62d6c46b82d917f2111a75cc2e112da25e400380050006248c14087e10d560a744b8829f12ea0e24195892b05f605dc14481ef0fa20b5c45a8c271712084401d892f0dca262431f8dc51fd61a2a715c2e112da0a740bb87bd000e36b436d8e2a85c305dc1708bce88831c6449842e18006001400382e1127a05dc7f187bb00aa00942208ffe9a9f0fb45db82b70f623d7a3c4c007000a000c36d89291a9e248a220c1771fc625fc0018005000e0b8449e828912f21e2422089951fe60d6c492c8030f171c644c8478982ee0bec1898eb90fc911063bf89790f1225f40bb8fe312fe0fb432f86ab0006001400382e1127a0a2449186ed039a0a047ba8913122a24345fd8897115a249410982b306b6201440185c30e16174c48384e10a0e11043c5882b1fd71d0c6d289a09eeb0fb415887bb00a60144003800500aa000c6e5870b126220044018381068a1c0c38387670ba611fa3c4c6ab0006001400382e1127a05dc144857f0dca1b7c37387e51312248c494801505f607343c4891517561c2c401835b20060acc4b888a903de25e46138d91850208323c4c2fb02ee3f8c4bf8289112e22b415b80b512ca0ca44bc8971050207bc10642e18512001c002800305c21e246c8892f0dca1b7c3738989124624a400a870d1eea25726c8c007000a000c6c88f7586d6251a6c8c1771fc625fc7ba898907da1e2417086ab0512001c00280031fde00543868923039a36446e54f7585c2001c00280030dc23fac00a4e2b9c56154c2a88cc300ea10c2715c7bd000e000c71586090862330c2aa47898f12319a5cac82300291e262bd817685c32f3c0bbc289000e00140018983172a1e244bf84df02ee24b47f6892b0ac202d417089891ff226547ba87e10b2225f41f6850b11de22b480282b69eeb02d4003800500061b6c373892912fa248c0e69009056d0b860028003000e05dc496878912fe3fb449580b513061584170893d09be2e5414487bb004e009434086e50dae25f449489230076105c8048f2f06ca2424152897101be371c7ba810aa013105c01d86ab016a158426f88a9114622ac46b8c7d17f621ec2248cdb0a12328c803c4cd0be2170c0c88636a00316443f04ff99ff2000c002800705c224f43868177125a1e244bf8fed125602d45ca82890fc2248c2c881cd0d8a25f415b83ed11522dfc6e54ff98006001400382e1127a1c340bb892d0f1225fc7f6892b016a260c2b08b9505123fe41b28909054a25c406f9001131a1b7c491897d039a00ec77acef5056d40064c18003000e0014170893d02ee24b41b28909054a25c43e9870d172a25844ad839b12d13fe6003800500063ef41f6892f0dbe248c4ae89289fdb0014001800702ee24b43c4897f172a0b8449e82890b2a) (q (ReplayFast.packedGroup 6 0x254c2be8971051625e417e817700a2008c0108127187e155c0ce814d065e0ecc414882b133226543f08ff306b60d741a98908865f01544d08003000e00144bc820912ca00644a9857d1fc601dc4d08007000a000c1978d6e8773089c384432f9b5a2f0c218420b84ee0eca02ac20912ca000c00380050032254c2be80231e9a25c41458607102e206c429827700aa24d4105832f022a03b48078638865f15f44b180230042049c2ab819d174d082e10489650006001c00289791ff22fe40e0c83300290156003800500aa000c01284ab12450066104896512e20a2c003800500aa000c01283b90032248c0e089a1065e214c1058817095712ac31e900513123ff4498420b92e20a2c10489650032001c001852d0b2a07044d0832f0fc20ee44bf897905fa05dc01380230042180470984ff024e082c3df86230c5238bc820880108c23fcc33686ec90a725e44b8817700a2001c0028003070e0e2440d88191212182c306860119e91e2e0bb8051000e0014001860b0c1a180471f8079120e1fd44988909044e0e8c1ac44ab8b2a1f843558055102e206c3a18277171a26345e1876f1cb601e426d8391833a18e2197c007000a000c49e897906d6006410489650b2a0ee44bf897105160bf4418899504ab3fcc3f041c1800e001400189790382209449e41c192f225c41c98007000a000c00c852d12460ee44bf84df0fa60a2c17e8055004a070448384ff0fe2082c49481ef05ae22c447e863d0c7e3ffa105c177000e00140018b711261070600c897912e20e4c0038005000608244b2859512461f4c14582fd03820b5c0f78ee9131907062e98801208222c445282b3039a3ada00cc3b912fe25c43e9820912ca0a2c4bc82fd000e001400189350abe1e2c2c9897d1c0e268465387dd127224dc4a188a516b6082c5c081c500320e3c12a832f01722214443885703810cbe003800500060f1c419835d132a0c6c48441c58fa60a2c17e839101c60b6200cc97912e20bf414583b912fe1f4c0038005000624d42af820912ca1e2c2c98ca70fba24e44528b81126e31f449f88d712fa137c158896112b6008c01081c510aa2d3c20985390a7a12ac06b80e1088611241f483e300320cbc092862d10a640fc159485392c2256c00b81c983923bc20e2c97912e20bf414583b912fe1f4c0038005000624d42af820912ca1e2c2c98ca70fba24e44528b81126e31f449f88d712fa137c4b0895b002e0704429885700ca104c29c853d0956038422183e907c6217441c8367038a0aca5c0c3691d5907062af87dd12722fb44b08007000a005c00181c106b60dac1b3893d10760fa45c08d18994f25f401380250d561b1c35d8ca6891710bc207c60b102d07062af87dd127224fc45288d7056a0acc057896112b6005c20788390382071400c8dae881f258400b83e3081e34642218447091640c400c4e07800e00140018e069c1717ec20985389b5f20ec8068f028f170ac410489650a5a0cbc3c543b9841225940038005000614042c4902b127a3e242e789070fda138c6d78f890b8625e41b589710fa60a2c17e8027000e001400180250f7220bc4cc83b90566248c0e689890d021b84457c83100291e2e0118021000604a409683bb82fa03f21dcc027000e001400180251146229c437894f0ffa20c438589950d062f0c19fc9890c7e24a2104c007000a000c1dc89350412170c158897900a601440038005000620cc414882f132a268449e878b07020c6e8018db300f20e948094209800e001400183b9126a25c43e3828b12f20bf419f897f016a15b4457890709c20c6c28488e511de2d6c45682b5056e0eec16b820912d122be0018005000e25e44b882fd05160ee449a833f12fe20bc49e82b100a601442e9882913421804466835b070223b44a984f518420d0c2dd433f800e001400183b9126a25e419f8907205e382a19fc97912e20cfc1c989a10006001c002838912120e1c1dc893501fe0ac481e859b000605dc028860b0c1a38fc03c901f06b10cfe4b88007000a000c1dc89350f8e0a2c4bc82fd067e41144d090430c0e260c2b380df09c622ba822c007000a000c1dc8e06867f001c0028003077224d44bc85f1067e410e003800500060ee449a80ff056225e481ece0b0a02014c02885e31e9e201440b83811fb2206c31b83a3074a403e25e807899eb38fc03c827106b10ee64b8828b12f20bf40038005000640f44c187d301be411481180b50ac20ee468a88ed056a33d42f885c3115624bc43d859120850ee681e8983208a408c2b080b512e2037c3e9828b12f20bf482083b9201d33d626f8561016a33d2822c971207a260c06f87d3051625e417e8007000a000c49e836b2076156c2c3859112fe25f405a84df19eb3ef415a88a3115631f443d8cf491db02d42b088ed19c5410e08481910c6941060038005000640fe1ad836b100a24f2403c6e7100d35de2b58d76a07b15ec81dc0ff056240e619687e4999b073466682b6a06f1b9c5ca4fb583de3ed281ac6e70fd1353e0e686cb1a9d40ce0ff86a8a063072441d5019804e009435586bd2031201e013802109b215e4234478b8f16201a817c02700461764816c4ef0a513f9601380210d563f94654502b8006001c002894d0b123d3a814c57509da36ba813c63f1a5d40961f68fbca047001c0028003129a) (ReplayFast.packedGroup 6 0x143600380050006005441589a10c0e308440b88570ed625c21b4c55b000e00140018ee9127a0da44cc902913061f844bc8565106224bc373899486d3000c00280071dd225d200bc025131225844ad8017122624545fd88ad056e0aec74b87b505220a3c1b490410b863fa42864ee98ab6178c7c44eb78eca2062758c18301ed3ab63c7863697ef1b2c1f68bf71a9d009e36f8027004210942bf84649d2f0d9c0e782ba9cf710c42ac4e5981ba17dc7584e3f8d66105c1f68f16867f01440138021000e118421b8e2f00ea0cfa711c4d91f9932a601d8ca886df0d74146895c81630dbc05882ba8957080413a84aa99f7138c67d4d4f839a353c3d98bb69c270f94320866892e325c400c4cfb8bea14ea654c411088d01e600c83a9074e01e46d78ca78ed6205a5fcc4df0a792e364168014932316dc2648700863703bc2be8c3e804b001c0028003004a24d418d8975927a20bc4a34971874e0ea403c40258636009242bc01900a2205c40d82770eee0ea425e833f834218e2012c007000a000c0128015127a20c44a3402590ae00640138007000a000c0128dab12f21ca449e882513420cfc1d383a91b5e3faa4b6c2730401215e01380251d2d1e2e00c81770046009419382cc867f00640bb80051032206c5fc87630316080417c431b99f62642029c64d1e0900666548995067e25c4003800500060c6c49a87c700a6156c42b801912da25e44178829127a26845c689750526384c4b285932056248c65387dd127224dc3c58b5b1e7e24a2709c31b02ee008c012801912da0b3407f83309c0f34d429e44a98952133a654c007000a000c18d8935131b20cc4bc47878f0e112a245c3e316bd11061f68cdf0f62142a18dc33f000e00140018053131a25e40038005000600644b6817700460094166892306360054140832b12560b3c1ad80530ab6215c4b8896112b6005c3e980df08820b6445a88b71166309c43d88d111960f1c0c98831127a164481183771fc225f465484df00763e446e38211021612c40f381eb01562d42220c979000e0014001801912da0c6c00a8971052624245c6883112790c6e0038003000a00644b6817700460094166832b1256014c167855b10ae25e44b8848b13420e4c703893d06ee25d4149831b13063f842fa89070ba611044004e07904a25e2245c00700060014029848b131b15ec4a9448b800e000c002848b125200644b6817700460094166832b1256248c029855b10ae25e44b885870b2225fc4be84df0779122e0038003000a00644b6817700460094166832b1256248c02987df0ab6215c4b88027194a1d6c4c4831b13061f4c06f898d0b0e16444bf897d19520fb467a82dd03ca122c3534cf5807622c445a88b717da235c43d88d11a323a9c08690071d6133960c88ce4931b0e1c60e431b8af6014e02989710006001c00287d312a61f444c687cd1342181c6be899080a700644b6897912e2001c002800300a60a4c4848b8d127a20c44128995063626825c6c17700460094429c377059d014e029833f92e225e41c988531341014e00c896d12f225c40bb805300a2008c003800500060094167833f1332248c67a893d070620c4412899513422f0c42a8fe51b6624a44c4863f171a1d0c40b8daf8c163fd267ac01912da05dc011802510ae0b3c1bb800700060014166833f13320cac495897912e2408c67a8015105626846d788170be2181c4c185611fc136be42b833f133225e400380050006005441589a10fc21aac00c896d02ee008c01282cd12460a04195892b12e236bc4be803b1c0e26245ed892903de0b5c61c82109c0f197c7ed86ec9b5f1d0c3f086ab000e00140018f5b1cb626244949005171933f62e986010c6a206c0bf81a099eb0cfc4cc9023003225b40bb8023004a215c167837712ea001c0018005059a0cac495892312e22f0c42a8fe5125226240f7863f05ae2e3445888b70e86234467a89a10fe624c447e871909c220042e9890699eb304c40b89830be23fb44b4c5611a3d0cfe42b8979000e00140018829105e20cc4d0893d132a3d3c4a18cf50fba0cfc4b44cf590ae25e40018005000e20bc49e8f4f1066265441489a112e224e449b8b5b05ae1e2c49481ef12d1258e21885568f1714040bb800700062ffc30386011fda1e2c27f901711f9250e0038005000615b42af896512a60cbc443c6071fd5215e00c896d02ee0bec71148558dc21f8219fc6c92032262212ac4e10b8e1422104c3671cf501561138358803308244b28971051625e417e8007000a000c00c89530afa015449e836b105e20c44cc8995205209544bf432f8afa008c010819d01da049a02ac0551342000c00380050032254c19785fd120e1fc41048965205613844bc897107261f342be828b05fa20a44158999132a2f0c19f892312521edc0f78e58865f25e44b8805513420e4c3e6820912ca000c00380050032254c2be828b05fa0cbc06b82d9116a2e2442a8551081a215c4948fe302ee001c00280030fc21efc49186ab0c7a33f242bc177105226643f086950f7d21564b8828b00aa26843e6897905fa0e4c19780d705b222c410489650006001c002801912a615f426e84f5120e1fc419f88fc895709b4381433f800e00140018829105626644ca87e117861b8419f432f80aa268410489652056000c00380050032))) (q (ReplayFast.packedGroup 6 0x10ec7408d37199e2e4a15ec2c3057a1a045d683d10f7d27de3d2880d1416137c4f7855b0cbe0fb431f8a1f1436348475b876514461b0c4fb890b122634b463e8bfb0a72347c285840d13f6029c1b4804b053a07ec4dd49f7887601a4033866b037e27cc6e589f71a460c9c14e8e9717721efa6a1cfe9145e287c38c8d429fd70c5c7de4d2d89be242c4898c7d17f6347c2858d2d13f53fa66ba88009fcf0b3404989889fcb0f642184fe382920d5a08fc11f01a93f86034806700d6171c3008a129b030f4c2044d5f829216fa2d0c3d308090b863e882e088770c8450f864d142e1684515843b144e040c40087191446194c50d86ad0dea1c2c31e8d5f102e17c46a5c55b0b0e16444288a0b140e1f3c26f84171a95357e51181030116021c51787450b0e15ec2c885950c6e282c5078a0713de17c426f8e6e9a970fb429c86651a7724344794d0f87a6250a482c75b1a9523c62bd8320887710ec5178827144616845158d751a76200221dc8f10b4210ec51545a19b02212c2d08cf690a3283c303885091f323f44588b7c8b43286c6af8a2f0f761ee4045808700d2019c03581030642143431b85870af616442ca855b142617c45058a0f140e27bc3f685c709c6336c4ac88f3142e2fb447c864f0ca21b846718d0f0b4224143f189f7014e04bc19380fb01493c1e1478f069fb703242924fd588ce3ee423445378fa61ed429b4f3b969a3cea4b6c2f512da0bca7e4c011019d3f0e11487069e830b3416481671e813f0614f82c91f230dcc1ba805c9e83093c02e453f85560ab44a244e5977631f47a085390a7e1d3c3d884e509ce3fc27a0cbbb18fa3d027c6c32b007d39be2b28e6e9edb13b47b64f898ca21a0a7b6c5750a413d66251816b00b93d3e78285e9132a25f479fc37910053c16402880106f625f2781c95b06fe2012487c90f114e3bc67d486689dd313642c286309a131c4c6844edf93f6002c004800d12893b1e7558acf10522cfa755c821105e2b426ddcacf157236ec5504e9786fe0b3414e8e9712b6019c0348a2f1a463ada74bc2a305420df41bb86531d2e1d943b48a2f126608ac65d84730e0d3a5e15182a10ca61c0438189d708e6201c0348cba888315a42204e7789de3f9c6634e47813e386271bc9ef00160034004892a9c630a2c3e990269bf30a2c17e82d69bdb1ef417882f5031203da6e4c1670199370e6df87d305ae0b640f780df148936fe57e8aab0fa23cfa6d7c4591971012e026804b07420e0268dc3ed106d33f638487bf07b6026428985af0a8613fa66bc2cd177302644c4484d909a335a001c003177133960018fc0998b000c7e14cbb80063f22644c0031eb1316e0018f8c983f000c60f4c3b80063f52432c00310c930be0018c889807000c6174baf80063db25d2c0031b912dae0018ede96cf000c7634b6580063aaa5b1c0031ced2d760018c5a80df000c0374b57800638da4e1c003138501b6001806c806b000c01a4071800601c201bc003006d276e0018e308073000c01c49d78006275a4d0c0031c8d26660018dc28e73000c39c49958006300a4c6c0031bf126260018dbe9307000c662497f800632ea4bec003187525e60018b6692eb000c5d2497180062eba4b2c00316d50176001805c92c3000c5b1495b80062d5a3ffc00316c9143604580871a350e6e0b5815f06a90b8617f839a83871ffc2c2850d100a000c3de850d110e0b844a18529120a059c0e14943894210123ffc003110e24140e187bd0a1a14940b3880485c30b84443450d8006221c48287ff0bda1432443c5e31001215e249847e900f09047f7478b82ba052a3c4c23f0455197647e89390fb9143643289308963057c0a643698ca61aa219fc003120a2d5c1bf87271bd90cbe0ef82ce85c31c7c49841c396ae24c20bbc3ef07ce2d72028c1a10c6d009e29e84b10a7500960f682590d15005e29d8ce50211001e0e581c316bd00160018037006a0a24145828d128a34cc4844003800a000c00380171342009449a8829128d009600380050006251c00b89a1004e20ac4ca80238dce400200bc017004e0cbc4cc80198b22396a00bc0230032009c00b852d004a05dc0288007000a000c1978999204616442808e5f19fa0cfc27f84d10f7e25c432e881910361db46d740278046009c4bc82e120462662013c02712f90b864c682e11329009e00380050006009c49a832f931a26544bc82e190522684801897105c1009e00c802712ca01e62ca8e5e804f001400180070f1624b40128989002e137c01380b512460c5c5fb4023800a000c003893d12f220944d08831132a24c43aa80791031008605a8bf6802f001c002800312a6001400180070032008400a898d133215ec60b892d205225fc013802513121f9476687e105f624ac3558979124602d428681cd002e396c6a7897c8043001c0018005128e001c0028003004224f441289db1341008600c80251312001c0028003004224ac4ed89a1105226642bd88072046305c4be87e50fc224b41f682fb016a1e2449181cd002d008600c80230042001c002800301de15f41978129065224d441488871341009e00380050006009c4b28369126a25e44178833105224f44ca89a1128640aa1b4c02712ca156c72f8018804f156c0038005000603fc1b4897f0ac215ac2b68953125e26640138807128e) (q (ReplayFast.packedGroup 6 0x24b27dcc1831f7140be0b081a0a0571b64351502982860d5a813c3a9074e3c02811c89910b1407e30286091e01323664687dca033062405250178e1613343cc485190a200fe025803ea023136c318500f904a2a22806c79b200f08f41434bef80762fba802c82315053ffe2bd85509ffb1db45404ff987da157426f863f19b61fe44794ff587da15743e584df0c7e105c35887f911e6246466d880f0d111fe64868bed0cca1fe42834ff387da105c3588c709fe3137c2ae8cd09fdf29c41498a6e9fdb12542404d0185fa34027f4caaf039a2952704ce0914a53f8617e831114a53f2e0c483aa9f872ad43868aae9f73026c0a54fa58096206c74988169f3b1ac43568ade9f37012c0048c5a9f2b07345f148e78c7e239a7c9c16707093de61ac81b504013d1e1d38f469e9b18646534f478eda206276cc2770eed005e14584df01be02d42b08301201622c445b8bed10f6234428485c3002d2dce5b9900a9d7b30944d94eb18096002c006800912793a5e232846709321022749c189174d3a1e3b58afe9cb32bec5608b0114ba0dac386831112b9390e13a8b649c7f03cc2a94b6580962d92170c70d05c10ef62b283bc9b0f138471f4067860e019a68ac28b1a29353e1808d8693d70aa44f547758096056c02e47738ee601dc3ba401d8d96353a003c01d000d05de00e8176877b0c141de4e3f851a3e6a71cc02f1d0d019e3e580669c6b0a348084d158602345203dc3d300f5373e3dd8dce9c17262c74949258f9a24926c3c7d31b0d0dbe188836e9baf1f2c7054db98ac23962104c31104111b163628f469aeb132471a4d718fa6390a4d0c7b913412616359898499f71f2c67d4d5b8f8a3de26a6c6571c71352e3f98dd69a93196c7e143698eca0da26a1c5711e9934ee1528fa49a6f09b476c4103897e040a687c6731a1d201e0dd88068f1306bc3c44d2d81363e52690c6531f2534364188ac699fb012c0058009001a24a267bc8311635338e025800b001200344a34c97992e3372670c09b1d6133760258009001a002c4eb4c41809631025b2c00b16c931de43e88ee934f0ca44d34c29801e07644c44be786d62f8e17e8d5a97730aac3df4b8380760c741094b7d835a1a92517c3db08fd28ae15283a105e1289e14e80ef064a0bd2511c00f0199287e01d8c2919d5286e14e89891fce003c4b64a17816a0c0415a4a0f872637e2505c1b703fd14de29b8d1e940f40744904a0385fe07346e58beb1b1127ee0d781de8b1b163429249f784521c0a4f9c4f517cd27be00780d2939f0e2468649a3864e1f8a4afc28b05b52546295852509e21012482c2db1872083a478c01101992236446803c90a33f347dc8466909b18fc345484b83c606f2423c29d1f3919ee27a8cac8b9706b40ef43218e222162081c3d50861022e27c87be81131c64400408786d60a2c15a408589c617d466d407b87f2273a034c77b0e05012e0348a0b009628ac190858719ed01ae2e583e90a0d01a603483210b2a289c025884680d3012c5158cf70642021426f89ef0ac2012c515808b0112021c034806b0206164431b8a070be219ec5178823144601ec3d0879f0e16353450d877d19b61c5c4798a17121a18fc3588cdc906f21f4085467b8be2137c2b08fe10cf620dc4fd8d1f11e623dc5f68b890a0e0fb450b884d14362414425484d882e213435586e1144627cc0f78fcb0f061a3a426c7e305f627cc1de8a02906f137c2b08a031062288c4828a1b12b2336c50b88f30dc22fb43f18ce317c519ee04580890f9e286c501883114461d6c6a445998dae1f8a03dc6ab010a1f2c4f78561134601ec4af85910dc21b6c5038a1713e6286c71f850d882e13944694463876606d41ac443b89f61efa176c4fd17050b9e36882bd80760c7463b4085941e02144788a26810b012c5158851104228ba033c39316f9013e23e85b6809b08ac384404b9a8635d4402885100ce01a40358d750a1a284c271808b010e18dc0278a270642021415e804b14060c7c4f9404b942e21343e285f10ab61f7449b8b5b18fa14e42068a1f087601a40268eb70eca0da40f2846300960e840fd82e705da3b640ef8cfd0599118e1c3806900ce01ac4fd8d2305ae0a2c78042bd92a23fa2042cfe91d7a013c5138a1b1ae22144033806900d635d42868a1309c6022c04386370be20c842ad80850b1216144f78a0719c2336c67f8bd2810b286c31f885100ce01a40358d750a1a284c271804f144e3fa4385808b010e18dc2f883210ab6282c0428593140e336c69d8cde810b286c31f804f144e197c6b8885100ce01a40358d750a1a284c27187c50116021c31b86071fd21c2c2f883210ab602144f7859919c22f4c49c8937121a31f4332853907c2287c2068d210dd6118a027cfe90e16022c0438d750c6e17c4190855b0af6161c2c88595140e27bc6a1850d100a27dc0278a1b12a2285c3588d4a809f0d6c503843b120a288c33d804f142e1b5c15e87e2809f24145118a0b141e137c385843b00d2019c026804f0cbe0fb4361873b0cca3adc4898d2d1a462fec14e850b0f7e029c66789ba8cf7282c50784df140e1c2c034806700d63c0405a867b142e0fb436188368cf7282c035806900ce3c04507843b0dae1f8c17d867b0d022eb41f083d11b723ef233dc6d70cf62ee24fbca07141e1c2c4fb8ebc9773) (ReplayFast.packedGroup 6 0x13e44178b29102e12f48689095132a18dc40290d982c6068286bc607174e205a494cd2b0ab213e449450d5801a00240058952a1a741fc66e86950f7215627cbc125053a1f0c3e282f91f2e308457e50c3905e2ca262dc1fd16ce1562092c12501e2181c8618c5b102d434681786390c6e15c40b480ce98b71d8c3b08c5a8953111c254844aa1871f0c8618b250f86433e4198ac6a187049407890c12186431c354842d0a9e3e6c1d3881ca19b01742008520a18f195c32a8034a187430409280f105de07f462d8619103942364c480cf1be7015c0ef412581761f1407b809f0f862bf414e8124864b12e4217412596e22bfa05dc29d064a430c05d8125211a03ac86090c718b637cc03881fb0cae1aa42628816a197162482f8524a19307641664df3a11a03ac05d829d064a430c09290c718b6430432a84290d520bbc6f950c783fa0e9c17850c18ede1dc47cd508d8f8a430c0928325053a0bd40fe80bb03f600dc17983a9188210a46958655218242346ba8afea18b20cc580508da18643140924e4b83b63d043414d2b9c9613dc2ac4125a1860c9414e87c30f8a2bf473f80ef074e0ea467e87c30f8a2bf430c857d024a155a073c57d1d1502ee8618325053a1f0c3e280e705ea0bcc1d48c4101762bf427c86190ab20496263881681770c9414e80e705ea0bcc86183a918820e9c05d800f21821dbc69587b9137642340208129024a189c40b4d2b864a0a7407382f505e60ea4620876f0176003c052881707521854695814f00ae05740ef82d0a18b0a7419282f505e60ea46228c40a1874304192829d0f861f043e28b07165639fc51380ef03fa07ec861803709f202ec05281850761430e3e087c316561f1458380ef0856430a860c325053a1f0c3e087c521822c1c5958e7f144e03bc0fe81fb073e2d9c8628933218713dc86150c5944e0c9414e8e7f073e07f45b380ef09f2430e2be8554a1830c9414e83a114560bcc73f80eb15fa3e5e0fe8f9716c904c63018130a17f36cc40c87611f3542f66d08f6d02ce128402e50bb8b7616dc0a1847500b942e61bc87bd1006090c25880a306ad34de3dc8709134a34da85bc4fb09fa24a285acc8718f2165c37650b3865200fa858c5750b49218e1bc8862a15f178c40250ad8f861f1c54c472f93061cbc85450ab8b1630da854c8031002429e2f58cbaa14b090411750a3842a1c0a850c80510021cbe3978cbaa13f26cc31f8c249cd71a8c73586a4a12f13b484b909d960a20bc560509b807e1182112c2250015425e2769097158220cc58090998e32221a84bc4ed15fd42563de81d506fa0b3a849c6a90d461b6421750918ee22062847c1fb0de1423636c8c96a1172024844c37b06f20172843c80510020dec60f4f978c163e5a842c5f51cdd420e182829503ce2492840c21d06a1163605e858c9eb33d6453086bd162d3d6635786c914c5012e0258f589f1b012c7c64f4180963d027e0c04b1f813c0e0258f029e9f012c7a74f0580963c12001c04b000533960258ce4998b012c6624cbb809632ea644c04b1911316e0258c5a983f012c60f4c3b809630ea432c04b10c930be0258c2e9807012c6014baf80962eba5d2c04b17492dae0258b6a9b27012c6c94b6780962d9a5b1c04b16c52d760258b5c96af012c5ab400b8096002a004c04b00110036025800c9c97012c72549998096266239cc04b0e7132fe0258cbe932b012c4ca498d809626326c6c04b1b19260e025898292ff012c4bf497d809625f24bcc04b12f107d602581f492eb012c4ba4971809625c25d3c04b174d0176025805c92c3012c4b0495b8096256a3ffc04b0ffd12c61ab8351030a12c283fc04b16ca0024006800b00721a9a83ec04b0bb6175c02e507b89da15dc29350798192058c0b28fd30f7a14926b6c5631ad900f63e187c7007941de0258cbb100641d612682ce9df7012c0068efa9b3b012c30a86171b3941ce40c8e4305f141c63dc84a1094614a2837cb3907262b2a07dc54f01f541b63e88bbb16b640fc3d982daa0d718d431c849b09b541a63038c21102e09dc1d58fcb02fe155c2288638a0cf012c3038c21102e0e945d385510aae13e407a4f9180963e42832c24f049a0b4277ec04b12b61c0a749c04b001a3bf2624c04b05ea1a9474986a293e7130c27a85c113e616dc259c15f1f710ede416882f15950dc611c855309da13e40674239812603d20bac393159d05566248efe804b0bfc0f787d10d6618fc0e68669121624545dd8b5b112e22b4426868d05ae0b6c012820d05660adc259817504720edc0aa806506e1418e3dd86a51c22418613a81fe980b15ec602505f809617842f2805ca0bb0aa40078bc7064e024c4dd505b8bae16fa82cd057167e1fb458a50578fd61fc45895055966e1fac59c433f80960024006833e84571c1c38082710455414e025800b00120034484504d8096411c826837d1329414638087050cb6413e137822aa09b012c82385e910c9412e55a87f5161d412602585dd0bbe32ec432504780963c0c4005045959220a459750439d8e2cea820caa510522ada6edc04b0e52376c6174ef380960ffc779867d0d0235e4251824d00b940fe0f786bf0d193c563dd87b903163c52430c4bf07aa11fa098c04b08ea01742ea813d0b7502b641d8839015a04c4430503d81e20be2818c2ad0556))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5407f87c50f822c1c1f987c3165600f434f81fb0f7a022c19982f487e71f043e18b2b0f8a2c1c01e869f03f61ee4079854d21cd04962168cbf073a0e7c86941239892321201ec7c1007a437205dc63b0c0a136a01ecec70f82048c57b803d014e1f6c3ec808b15121f0c59587c5160e1ea43d380bb0b8605a428480d301aa23bc0088ec9115a0adc0df81251642073453641258c961b545d640bb8f82048c57b803d014e1f6c3ec87d701162a243e18b2b0f8a2c1c3d487a714da02ec405835b02ce0ad406980d5115222ac0078ec916fe2fec572801d0a162c841f0864b0daa3a02091c03d014e1f6c3eb808b0f822a243e28b070f521e945688ec710662ce42b885e31e9e148455d83e106ba0ad44548b7f0212202c38587290cca2c82084cd8d100102ee3d487a50e161ca46668b208123136c31d403d8f8229b43ed87d90fae022c3e08a890f862cac3e28b070176035c07780f301e2431c527803f007a07940fe81fb16ca2d9c49981091642048c57b80b5024a0242129c82d167104963d383e107e6142c57288ef007620da048c7c113d228b40458a890f862cac4cf8e8107be1b6423b8ae5162a02446568aba82470fe42b8852682131e940e68109121a19a41f083df08f22cca084c8791122083c106803b15ca048c57b80b502120f1456841239a2e15cc25d8e14807b1f043e28b07017603bc52780f10f862cac86380f301ae1f6c3ec87d713d2022c544899f0f4e048c59c90df0d521a8c76e840d085a10ac2a386d515ca3e6c4998b210076094c0d181cd00422bdc09280a90a36224446a820f088e00f41f28cf28a371ea43d28d52824b1ea477a41238f8202fe4198ad0812302d43ed87d90f521e9c01d810b10f22fb445285090a1633b473e8f070b8a0f8c42c8835026e024205dc08b0f821f0c59587c5160e1f5405d87bb05520a9c765842b0ab2155409286a9190a0bdc1998123017d049615390a881771f043e18b2b0f8a2c1c04587d50176049419982f503fa07ec6448c1b12650c6e24a8482824b1f043e18b2b0f8a2c1c7648041017f2b447638833167215f42a98555024e1814304842b033e18a4499897d1902002c62482690f3902ee3e087c316561f14583800f014a02ec76480410afa0c6c2a98555024e061c86b819f03fa053c1ce903c8177003c3e087c316561f14583808b0faa0ccc17982f5030a07f46448c5a81171f0c3e087c5053a02ec0928a4f160e2cac045851b0d3e3b8421685450a9e10ac21289db15ca29b42b786d321b6063462090d715a20bd41ce85fd10663b1c59c80bf014a350c0a78af702be057466f880b0e522c8205fc7c10f862cac3e28b07084a2b94369856f01860b1c05f8af712fa337c7528b20a1b7153c86d4ee18f8204943e28b070a36022c3e18b2b053a3b848718933215240f2871c1250f821f0c59587c5160e022c32a90e3031643943028f9aa1cb2cac0fe90e6a1c71f043e1812516561f14583851b1dc2022c86dc29d05f242a60fe8c889f5f11ac2cf4ee1824a022c0c68ee118821f043e28605160d3b863e081250116146c64287c316561f1458386a90f72195449980f10aaa2b444198b391d8e187c8504c85831a132413b86f380120034499451b8f821f0c0928b2b0cae07ec04587c5160e02ec527829d0faa29b428d8c8515ca15bc01d86f3081a10b42a2854f0a920be417a818d001609bc0de81bf03b20b1c5908ee11226236422383e107da3eba770c7a50cd22edc1f08fae8de7195c0fd829d186a1aa42648c491902062c7cd90df1c7607643794c858f8204943e28b070f862cac32b81fb011610943548c491902062c8714c498992063413b800a8a371aac3698c35084a2b920cac1951dc1022e3e0812514da1f0409287c5160e1f0c595808b1d8e1f6c3ec87d70176293c14e851b0c963124206842b084a2b9401d8ad110662ce436a87290cfa19fc1f081bf03b2076c2238933132a236c078880b112e0b0c642820e9893192c6248559195a062417786a904ee0ec2624c4f909ee24cc61a86d521b9146e3e081250f8a2c1c3e18b2b01163b1c05d829d0faa42a462487b909f213dc49981fb186a1aa428d880115a21e3486d451b8faa0a745838ec7189213e427b89330a3617a44ca80cf212931262ac8551031203c417482ef21ca431c62485790de5146e14e90970b4a26642ac851b06fa0ba416550a9824a1f045908ec70fb21f5c05d8a4f19be2bdc2f187c5024a1f0405d8a4f0fae1f6458387c316563b1c5908cdf15ee425c212842b21d6250c85450eb8ae2148266fc7c10f862cac3e28b07084a2b9401d840d0f4e1e941f6844711aa24345f68cdf0a0e1c2c874c5c31001439607882ef21be431c354408b8f821f0c0928b2b0f8a2c1c14e808b21ca03c486387bf01e2431c07984f7126607ec873d0e30d51439664085590d3f13e427b893281170a7421590e505f2320434f808b1265439614e80f10a9a431c3df50e3966643863b487671f35437e3ae875f1f35437656890db90662ce2809c79f0f3209241434f9791122172092c1251a570ea480941258f861f147cb83a7024a2bf486a89298ede103a092cf97074e049405d86071252434486b8d2b0ab21ee427c89d70eca24c286bc42b085a002401c50d183f6195c005876f1bfd24a630387c3158e33f486b85591252) (q (ReplayFast.packedGroup 6 0x9bc13b84ef2256194433c87032266363c3e385b7172605744048587001609bc32882770e0609a430086250f3a2cbc89e82539042094a89ecb3f2277209c59b45458a8a10ba89cc18d030a331a89bc281158944d617487e4a26713bc00785250b721f1a898c26904ee1e72897c03d0f9a2a7a895d12b225b196c88f512b80e6212c2778013001e1f1c0a585b900b2389e86b840490970ed40098e271096194433c90ed2252002c0a3818d0b7a363c23a822908061c0c36c86e30ef544a615582732247088c0de50ed87460e94005484b9c4e0aac1da801308123324203805b1a9243b40c6800b1882088c1d191230dce212c87a5127904643f2892ce0d1661448e0c6800b0746088c62082ab2086212e62f884b223b1ee440483430b7d446662f9042a1db352487685bd028e002c1d19043222f1b9c87acb331662437e4118b2ca15b43d486f4e278026003c85687b90cde102466480591c4e16da856c3b5222e115c22c91190cf244746c7911f215a002a890ce1d0fe62ae288fc27704de1c0a88ecb93223a06340058c4104de06f43de85bf02b218ea88ec5bd027a002c620826f037a1ef42db5119876a445c22b844f08b2004c2048cc921ce01645c9805b001609dc88c8d4d223a078c60b83aca23b09a413b879d0dd5437e86f8b3ea2371f243e68a989d933b2457b5119801e052c30085bca22f004c20384030ca219e402c849317272e4c873c18d030a16f25c9c00f001631040a5826f0b7e1ef40de446f87520e9c00543b5972611bc1da845900ea13bc0078e770a4a16e60ad814a876b2e4c873846f076a16e2117c057045d0ed6277807500ee0ed488ac651054e1efa2dcc075172611bc2778013001e101402c8493029616e2873c46f09de185487350d788b21492635c28d18d5434635481b70f7d11be00990d108de12dc26090d70805444e2af8afea22304a4095816101a542a601e90a91605443e57884df1601443627a8550a217137c57f50d1972617fc86851099556137c55450d180ea004c00790d10b7943ce22c844f0aa143460a5805902b2100c22c84570c6542a601e87cf164d422e30a85bc8b7317fc2dc4b938556422c2778b93211642a400990d10dce101424990f2a1f7365487bc6691502438e0e68a649ba343ec6e88b06a1bf1fac59850d1a152422c73b834321a22024821cd2b20854346009861521a211bc87b508ba152004c84586e70dc2101a845c5ff2152437c87180130dc6100c2498d49211643e66958b30a1c71b8c30a876121f2438a868c6150ec24342883c2870f39441658f89e514522ca45358aa1150e00961458024a207195c3df5101882e2b7287fcb25082e2b7a6e8c7c91ba136566ca8b18a1fb2ce44128acaa1eb1fac59950a9855643d432890eb0bfe43d486d90a8a1f71f3c6e850a9a1f219e432890a90556004c20190e3092635242de8773069a1a640de50f98ca20aac6ef50f58026437c73b90f508de16cc87bc4b721ae101287ad0df21e713bc878c5ff0b6d437e2ff8013080e102422c84990c6142a6155807700260e8430a90df2152194437286790dae1efc10284ef037a100c1a684930b7942a630a90a909de439e87385b6a153004c30a84091992101c24c90d108b242a2877d0ef0fa61f4457e50ef95261f3c54c508ba1da11bc84550ed8b7a0d0c40450eb89de1efa86fd0df0cf2194430a83a1055601dc6228205037a0d342de90e78986205a872cb31076e2cba871c6790ca20aac0098403092612642de84cb069a10cc34d81bca1bf185462286e921b7115c86bc4590c61434e01e8a9f0fa62c0a868c5b709de10242038499089e132a856c60302fe18ca854cc490c61115622a8499080540a65a982d6a00f0a7c381871b131a3c1e7c890289deb2ca42e38b0a9de7105c26f844311b22202770c04102593b760e68311041d3b2e15683589d93157c2fe8b06809f13ec0274ec78f72192c755c5550aa613147f24e7d8c121814379c00b0de5397624c849f0c75214e14f88528a6f23cc45885368f8f13bc73b8d8f0b7d1f062ec84ef16d6200438f8c1f02ba059c73b85bf1b1e14a201ec03d0f8e1f026e9c79d04ca401a695ceab159a209459e4cf39a32141c2708af89933136464c4ced8b0a2d9a66fc765103d33363df82a1054600e23e0c7c10f8b1f1454e4cbf905a2a82642c6071039306e3e1833a906f032483d47c590662a323e1c1331cb91f063e087c7007a2a8c8568dd30d3f181c5ff403d8f8a00f434f87c3106d2d9e32586d91de520de41b876f0ee234ac86a48379032205c1d383a90c1643523e1c69f007a181c3e147d9806e0be23e1cc471036205c31483a707521d6c868800903811a7e34f87c30f8a2bf401e8c21074e2b1c3ec883316491f6e077857d0aae308440b83a9174d1f6640d8b91075233f23ebc76310311a7e3e1803d0f8a181c57e4629874e0ea400645738a4e35e406645478742206a0e0c1c119c5146e05a8aa51b0e2b3a1f9c42b007104960068930811715b42b48a3a807b1f04536808b0f822a243e28b070f862cac01e869f03f61ef41f982f90a362b442a4812515760d742128ae505ea0bec2768af70f721ea43d28d41164220cc7638b390e521b546178dc11005146e3e087c316561f14583803d0d3e07ec3de83f305f21ee435481230aae146c2be8a4e8a37) (ReplayFast.packedGroup 6 0xd941af8a729e67029403643b58142173c1da4f0b801a002c8a64e038c7a1aa46ca4d9d854e0aa40384d4780ea06146c785c09a4f09dc40b43b58142174c1da4b759976349a1dac0a1093e102c658912919920ed45ba818d22a6445c7134b758142277e6648cb109f60044091c1230b81246e0bf8638876b004409184fb0c021702091c15f030a052a050c3b50142277c091866f223e351c48d83f909de44e45ba8d9d232201c481086e10dae1dec701870296eb13bc6ce881516ea1c0a6cec4ef198e0d2c66c4d479e160de41bd834100ba124c383491b8142048c337911f076a246c6ce818d1a8e1b948104d479b3a06344ef80a1024619bc88f891b076a44ec86b84c91a8e40826cec91b0142048c337867913be013c6ce847522763cc48c5491b824619bc4ef80a11236205486b87030b5e380e1a48cd89237277c1d280a1024619bc88f8679076a013c1768d9d00e224f423a913b1e621b8c1db8efa8b1b3e44167412393be4474277812310120de41bd83431e660172091ce03223a44e44ef91590b1a464405083b50d56048c1f88933127a40dc8104123a27246442f884ef070e3cf486b85bf0e861324091834d001a3ac43f58707125e408431e865319fa1f244098957123621ac8b790d49c0718048ac458da23a13bc4ef80a1076a09dc70190d70b1a3cf28acd11d09de16dc86d8f3ca23b277c05083b51992439c6af8d9d1c06435c40a84c9001a456488e8707068220228acc40700e2408437386df0ef5435e38087050f720d342df4e0384ee2d340374d9d8b6e16f43dc834d0e0d277e4ef8d9d22720284337911f0762367489c80a113be19bc1da83f907fe100430084ef223e331c2db8e03029611ec02b815d02b2413c4048703127a435c4998821126a351e3708d46a1af16dc23d875509b618da6cec0a113be19bc88f83b521ae06346ba800d0012367437286e3002a45644008eb0a2b30634004882d1df5435e05089df0cde447c1da804f1b3a1b943718f3b1c0620045c64e0389fa380c0044f3b830a01b427e85ba971b24f45c689349b3b44ec6ce840293bf3cec1da80a113be44e41d883b50142277c89c860120a313bc2db85bb1e7a16e486b4f3b876a02844ef84ef04ee0fdc5a68f3b00de163622c84570b1a14940608fa69c4f09a413b879d04a5277e66490e707ee277c8ab85b71aea13246c0805b20a1277e66489df001a16fc20487b91b3b016c11543f784ee086c82840a1876a389c0508d9d10120d0c1bc837b0f8e01741fe83f722b136761da8e27014236741fc87c7029224c26cec3b51c4e19e4050917f22ea3674372913b1abe24c427d800d0bfe464a6cec3b51c4e19e4050917f22ea36748108b4785da2d1c8c9c2ed22da16da8bfc07704de09a48a08d8f1abe16fc037834302860fdc8bf5191801213046af5159a27624c46afc4fd1abd36768ba83a322b218546ce918f99c620bc7585159874645d4176916d22b146365918745165935561518d549e2f2b745328b2315fe3c5c52350dfa1be2cca897c03d225e2cf28c5c6e304a540862ff86f3001a00248108eb0a3131de466e51878ac6157c5695185a3022bda89dc493079e100a129c253167e44ec59d4dbf952636fc52e40a1900202828bfc25100b902860508e2722fe460e370913fa27e3eb687e91271f594606572855d160d45fe05090429e2f105c78b50eb853a3f9c17a40a19c4e19bc1da90eb09de180405050eb8c0243aa8bed109154a2aac5458aa7156229548bdc3bd146d45e627d917789fa24c28bac0751b1e439a8b9c28d06ba0cea8b8cb3f0f922ca2875c3b521d645c427d84fd228201b41d551718b7616dc0c28d8f225b01dc1d550eb9c4e19e433783b5075202843de84fb09fa00dc019803522da0bd42de85b9029601640ae815908063cc41678459024e0cca050c7bf0b7616dc050916c9c4f44b42778e27076a1f1c0a4916d0b6e0d2c89c917122e60ecc03783d321d545ce1d19159a2b204928b8c39d0bfe04928b7c57513b545b66c783cf00e1389e4008e26a2d70fcc2aa5169853a0b327f4cfe914e131c620b8c709c4f389c8b3cb3122cb2ccc8b1c825159145861e6842e9c4f1804713515f950620c45394e27a25a1f1c0c285b909de16dc24983cf1c4d457626f8692a2b7002400a5155806a25b28a8c93d172a24ca896c3b522aa44b466490e722a20bb42db8b4789f624c2181c303153e0bf4566430386062d1a8aac3b5225a332487383b1199245644ef9154a2b318542db915789f613f40385155a116453a4efc00d0012277c20451538bfe00328a8c5ff229f00348a6c009126144b6400912ca2972ccc3f98ab2a29300f459387c9167944b666483b5228216dc896860121e916e604a85b8a28f23043db514590622afa8a1c831158138ce7198b30a28313ec27e806ea2672c8457b8ae516563fe4583425384a62cf44118b34a25b09dc13491290f3944ae56e856915dd44a622b849908152e4e02c805b0705212e22783cd080d0ed61da884b2272002c5c99129225a44aa894c6510cf244a2895cb93076a212c89c800b07461f1c1a1880904d209dc009912b226643d289fcb3f166e20ac567513d958a0dac53e511ba2362a8c3e88b2aa2671b9c3ce8499080944ae5c9884b0f8e0d0c40483b52272002c1d1904297270ed442591390016))) (q (ReplayFast.packedGroup 6 0x3da204c40923da161c7b191831aea13bc8f586e723e33cf48d051ef8b4e25b28f6c4092306101c37391eaa307460c3e0918308121b9465c8800a3d746cc89f4d69a36226446b45183881246cc8c1510ba2162bba8f4cb1714c62b1c4d98a7ea3cf0a7419391690f7e06cc4dd51e5958e0e2454c51e395360e2456451e194b62afc53b870d06dd477e16782c90656033a6bfc7bd0b7e3c4c6bf4409a3ba174c20451bb97da3462204d1dd081246cc12985cf0dc632e26dec1ef1b7945fe81091bb14e10ede1db917ea3bb20048e551db89ea17f42db51d985e2044c17c519da33a3e0c2b38ad4a3af16247ed51d5898a10c28e9c4fd235d474604d80349da73b4c55d51cd831647328e7c393154947360c185bc9dab3b5457b51cba366410a8e4cdd30e05471e30185bd02f618da8e2c0c72195264623d8990a38708940de51c195120c5456851bf82ba35fa878c47b21e146f657e8d1f148946be3de82f916ca46bc01b456d95be292454e90ff1b8d0cf619e8b0315e61584525433d8ada2b9c2b38a3c84bb0cf412e833a9847180461151bb86d62a928dcc755103946de5558a9315820e246df51b5951e336c54c51b3814237d28d7c7bd03ee0be27cbc7bd1c7645020e8cf9703a144de56583891539447689b8a609c4f0a4c54f49d799ba35344eb45a7812600d2204d19f0b4e389c3dc84ef09fa32c420484072252332402c805b08b21c04383822b235e180c88e51af8296089426485bc9c4f389c8d78252a3631c041388706a35f35d4300919b0b6e16ec22c8457199218cc0bd9050972b0024758800b172a1bca8d6c76d043530b65828af5150e30b452651a580e61dea2d3ce270b4e13bc6588409080e44a4664805908b213f488e860104a544762de814b02f618ca611c81f235a16da2d3ce270142094c6ba911d0b4e469422c8c2321221ba28d6c4c31b1d46962d387c70a4a185c2dc511d9962332430085b69c4f44748d28e27011146ae5528393151546a62aa809313b5469e32d821f0e0d46968d29042a34316dc8d085bea34b44743aa80a110313fbe6d18feea3470e5454851a1830e16e288ed11d233f389c400511da23a43e28ceca3f0ac628ea4dfcab9072a2a821ddc12d137e0eec094519b9e7a101424f85b6a333352c559519795720e34567511d8142206c3eb8c229e6707345434e278bb232c2611c6150c2e3c2a4efc0090295169e2db905100ea363a1dac38915890286050849f076a169c61184fb079e0f4c4ef8d471c4e19e4370911d2322465c00685ff1e65465e8ca8379227d389e05085cf076a308c4ef84fb1a8e0f4c1e785a70142127c20586e7223a464479f913e899717fc2654c238142127c2d38e270cde19e46114e27814235d624f85cf0811078614f81e08f271b8437384048b4f0ed40508e271aea169c1da84fb13be351c1e983cf0f264474129519584de09a4128511d89f6447479947939c4e19e41da85a709f6277c6a383cd079e028424f85d500ba465427d85c1069a0d0c12887970f25277e1e983cf09f61c1c88f8b4d069a17040c689de9c4f02841da910d1c4e435a8bfcb37227320cc567511d874618540064e278142173c713511784421c1a713ce27076a0284886cf3f12f1389e1da85a7079e0f4c27d8e271e673ccc2e0479384a244c43c984cb00193cce1a587be9c4f0ed42d383cf079a44a4799818d0bfe389c0064f3387460e9400686150ec2132a2d3c0a10b9e169a6a3c18d1a8d3c9e3df82ad0556276a0f0c2ab03c138063dd865b1e6536be5828a871542353c526458d853e16322d3c0a1196232e437185a72271367610e8930991b1c0c383847b0ef52e360c48f9a8b4f02846588cb90dc61b6422b8679171a0ed435585a7093e170c1f086010ba60e848778d9d222e2bd45828b3b0abe2d0c6464d9d87420a7c7c88fc1059e0cc408e86389aeb25e41bc8b6a8b4f184488643b58142127c1da866f0cf2447488f8d751846169a6bac013024635d40c6800c8b4f02842e780a10b4e0ed465c86e322712e3628c8dae8b4f44741da866f0cf2028424f85a702462e34611c5cf1e61169e2d388150e012e3688e83b50cde028424f85c307c21aac8bf81230baa173c2e9805d197236bc22b86d90dc6308c27e85a90e0e087c5c64c23a152017488f91971b3a246c88f8e0118461efa6ced11f07523c9c70087bf1b3a0aa486a894d0abe24d28cbcd7b12360eaa611c2af1afe308c004412389f6048a793c3a90f7e367415382a91e4e43547498efb129a0c7c646518b8f7e3884151806ca2ff44741da866f223e028427a87bf0246443428c907d0aa6062404e8e010069048e008847d0245443665c8daf089e443288ec3b50142462c88e86e10ba643d288ed18b223a45fc05085d304a606348cac5ff0c4244c400651939052209c56551918baa01728c5c60122ff028488e801109f60f3c091517580f2286a8b7c55d1a3145660b4816b059d447605085cf2239454e55580df146d44761da86790cde028465c86e3223944e62e982528adb15b42af8a3ea23b174c88e4c8d991a346288ec49f1e62439286bd0d7222f0edc59a88311599435e5678b3b10662cda81bcaf506be2afa4efc4c900190ed61da80a113be169c1fb818d0b9e127c6588d81002635d400649df8142173c4ef4e01843e002c32d8e00a043) (q (ReplayFast.packedGroup 6 0x213292ac22100b9129638d84750ba21292929c031005e1a32450c4ef0b0a22824fdc6ab07c23514034423f847e27ea928c5d3214148f60bd8e4b82b20682045c08b147a15bc5694cc980b6392a05fd04319922cf405f919f167148de061902c9993410c8cf8b45199147be03a86031b2d467e394923c991b193423e919f009e17040af8c3a970f0a7434182cd0c9e19448f74b498cee1c847a044ab89de2d220fbc4ab24a207dc64644538ab2114c2a948e38e162e1a422c4ef019648da244c84511c61222928c1b50955493e1b2828d0671493607f80e48913111c2248489099d492e33a8068a4930c5c0855247a17616f43de86fb06ad49161ef806ea48718545c8524189be0ef291fcae3082e2c1291ec5d3100148ee1cf839d00153f8e1568fe2a47313ec8cfc47d07be1c04263919ea46f41f4294523589f616ec2db814308e20172919c14905da3ec48c85231a322117631b845d0c693bee0048efaa45f002c006800921aa158c497522d8f7a0d6229fc2a50a7d3ae63ac8eb8a32317448c8522b8206156273dc00d1f3639ea914c47b0eae1c02450c5cf0a41065e03288a1032d489e23b800ca44b359c1ab826f0459109e27a85c10292087410c8039084e02828e5c64f0ca200d2050c4fb001a051c2e0406980d2174c0508df52395482e0be906aa39701a424f920b2396483489f51cb80d2174c8e552239c523b4a910c7bd0b563ec290fc06f0eed487601e8b270fa22a7a87aced521e9486e7c8829f23bd486652d81ef15214406880868e8997134c26552178b1a0a7c11f8792a42b18fc4355213807200d42ab52118dae1b7c205520f8ba644fa906c6e10dce102a905c5cf00d148261208706a40f2e2c6de5205954e296456d8a8f1b7a2af28f9c27104da1aa2286c50d15fd01a603484fb079e47cc2db52038b0e18d2900c0cf137547fe2ff8603001947f614f87bea3f30bec128cb1915ba299457f8a8115de291c26f91b3004107861a381e104a147ce4008069079e0f4c30185ff001a46c40508df522cd47768b18b30a26747748998b3ea3bb2cc48ebc825158a2afc5608ac71ff22af28dcd1b315aa15ac51f51b38aba158451d519395b22bac2b58a42a3130a2c4ae5183904a2b1455f8ac1158e45767fa8abc99e32a446788a3c876b0ed455750f9968a437659e8cc9966a20ac5664b45a32643724c8c4170aba45724a3ca77039a296a499c36b1a811e4e7c883508cf320bc56445b389be336a204cb4507fb0c241868a5685c313ec789899123620032034c0a105c219e440080690b6e206c2498793227d01a60508df5100244fc20482e10cf20ff440080691d46357c49882ab0b7e050c78980a10f26016c2d9838506a116ce11185ff001501a60508df50142102487c8679126601a42d98cc892671b843738f3d1abe24f44998825128d45b68b68a80a2f32a04577916d95362bfc68a8a4680d3028420490f900d233266af915080d33324050840921f219e417084c11b063cf436f80690f7d3326050840921f219e4170866f0dae26440348cd898470d3c38345b38b660d4c15691508cf3308c8b686791992435a8b6cc23014245b466491b9208545b6400916ca1f335242d9851e9b071eec2d98d829bc30aac6f04069855a0d1403780688a3f0aac28f4c23900243e417080a1184545de0a38358a16f0ab43df4cc985c2102485d837910112e561559102925b131426486a88ee708740de46798c02200412942e188120cd41fe80a107c21ee43de84ef09fa47748bc8679080e332437387731a9246c44968037006a249c01488ff00e201b485b801512460be476f82e100491dce4008772909728b44f48b2114da2a240128aa28ee746cc27e867909de47748bc84070dce45443b9884b199244a43de8409014247dc2658b9504460d642d890da8cf313bc8ee917909fa1ee420480a10dc21b9489d86791bea47ca33cc8010cf143d65958a6d15ca2c1c5518ad1077a293a33cd1dd09de45e437080a122ee43d437086790f7a1ee440d88190c2a38ec3bb51798dae1b7c2034f339e6629aa88cc28b15354206037807100da462278bd06f1539379656383931531317e8da8a928a3f08a41ac43fd8812028414f83fd18be127c28f907d1f2237942c6450d943a276456e8b23131e291c532850d1e2d317e1fe91190b0e3d8c06180cb014237d427791d7081245e462f9081080a12647d35081853e0fec3738f9100ba42048a85179853e19bc3df516d8c02410a22cca9b07262b221fec4090142116424f8cb119723e446b3814907f911668bc8459080e19e420480a122da357c14f91190fbe16544c45119814210246fa9118a2f310240509179080e47e43739182a3f7002c0fb9122a3f3102462f91792252367482151f7828e180c2de5179881202848bc86e1230547d63e78b22a307317c6fa913ea2f319e420480a118be460c752829f0cde45e41295123a246002a8bcc7bf1d6e206440d909122f21dbc30b800aa307102462f91f520861b8c8c151f5881202848b68d5f07fa1bc28f9cd4900e2467e38091b10ef5460e20184991b3b180431843fd8cf20a7c1fe8f910b1a0d446b38775044236728b6c29f092633247c8867906a2359c2c681490eea088410e916c8813460c8cf8408a3db26e44fe8aaf14aa2ac40128a8aa3d70a4c54d51cda39a) (ReplayFast.packedGroup 6 0x38ae1fe86e10dce378c4128ac5157e45745604cf19c5618fc3e484171fea296c5489219147a0a4c81f830b171633c2804d0091e5d49ae6e380df061649ac47d52e794ba2b0453c8311051a350296bc825157d3f761498fdca57f23444405291982e0c9c943859509fa13ec9488a1a9c5729745738a93147e0fb42b58e2aa57b0a340e692b990de242c5db52b78aba159451e52a987da38aa62bc3ed05960b2405381bf18ad4a466f6928d835a00da7b5cf6b14b94a1e1938e21053a479c3df896d0cb2169a8d1cad125762a8a715c03b072a0c2c715441b8836459a8bdc28d229b0d746a0404997da012468c50fb87da43ea895c01101e9439627785cf1802161c90192b70a4940b68d18aa8809301242854de38af612ce27a8c3f0aa2040c25949f395722b8c5358acf257e2a824e9c8b925ad106e40b878d00d2274c1fe88170ec6490c946881b08361ba61d4846f0c52453220dc6e10f221d8c3a18d951c661b9c35583ab02fe18e42ca8aff1646106c3da91eb14aa2a9c545917b1549106e87786e909be106c88446e990da1edc5c488b910d6481220dcabf15a62a4495f8a5a87fb02fc1fe841b1906174c95c86e90d171c7c400441b93e6435a056c2930c7e137c43687b71f422e241f783e70d121a2c6f1841b03e62e3c0568b4e93e70ff464180be8a4713bc2ec8ba487fb0ff405f852325a51bbe40b89f31035177639985dd1001148e05f929107fb0ff429183fd017e4394377924b13a7055c3c8902c87fb02fc59790e5250e4a3401e8e330d5644ac3718d9507fa2ac45318aed15fa2a6418684df0abe0a4c32e43fd966220bc7198d9515662bfc54d89d307fa2afc2af8bd293a70a4c01e893913a63dac47e512b96622cbc4178ac7165e02fc8729287251a00f43558aff22562a6c532830d03de205c5e98743127e2e248805287a50e20bc95e4157a5522072024c15700914af695e881b24860ea467152e5965a20b459852e385fe2a124f9c9f31db112ce2db84b30b814b8606f830b05b54b7e55f8a7319d628e2896d12d15654b762618480a5b72c9496ccacb153a36f453352d796462b2454d8dbd14c94b5657f900b148d4b4e2e9881725864b5427e88cd10361e2c9698ed8a5ab174c5d252d3898616f290fc4fd09f6455c90f512d87122a6a23bc0752259052e03a801108ee052c2e052d182ba0172674cf0119c633a482952b98ba6117440b876b0eda4ae42de92cf8dee2002966c38920154b2e31f8ac6a59329f431f8a7ea58f2b2c1ae8a82a58b131c26183df00e14b0e03a80730eed4aa62e792a8a58330ec37b85d5027a16f24f9c4c713e54a9632692a4a50b076403645238b9e300486d845d02f6148a941c81b04ee4a12095c17f031204aa828d10f253a2a722dcd0512505148e27785cf180216142dc85229a2701642518d12a5432c9c90e92a0a57f105c95d52bd874e206a95dcdbd171640fa95cc17b02b2277a816c5cf180240b431b92b782f616e295ac17f07554abe1d483a7255d4ace24a85c0a5632aa490c8e4d15214abe9218f0aa55b3c041b29052a5571d5438b92a6a49f1fbc92752a9998e40b40c285b8a54f193488f92a58e061e2434152a399062cba950cdbd153d4a7e1d483a724863bea94ec29311f942fe15290be93a724dc5ad893f171224e401e830d03de0a4c4e952619432498450250bf874242fc839529b80160034493528d8c224a6c9465299a5322b62948c5d325214a6e27a927f08a6490c40d876317194a6658b8aeb0b662bea94bcab115562a9c8848cdaa52b2bb4573921515a54a4e03a80770ec20eac40e5291902e4a3e3c68800a51b13d4308927f2486206c3b1922b1cf54a1e9219286a5170a4c19d5289874e2062943c81710361d8c942c3a91d6148ae3088189030a1704229922aa50713bc2dd85b90a510b8632c847d05c136163dc81491b0a3f8a940c7030f760d62422c057108949fe3088816935713ec4d5527d874a43b4006800912993b26074803482e305c405c40bf9d9202fc37552778bb213bc402880106ee32ec2508497234240b20bbc63f02ed177e4ad85df0ffe20120bbcbb502ee19925d1c215174549d63da8cea9cc708847f14e578fe6395a12dc25b1cc5412623e806e9207031c7b145cda092411a024c04912061732822c22903793b268229149017e2cf493a904314da2c84355925115120c6476487dd127249dc5684ec98ba6156c7648f3524f704244c15277a4a22a2445289b324ee2aea914c71b245149d68219275119a410a3b9c2ab0ee549e61558356a4ef174c78252758ba62004919c795246625f2939c66917d62f8a938c26f06a549be146886e9f7305747dc526d851a23b2689c5b71a2616f2935c8b905b93ee67dc85589b1b17644c18089100225f46c6815d0f8e40b2822d0452085499e26f8a90a08b499c04490448a072434452850311f949a600780cea4cf174c82152659a6242da931c4ef0a414986041807d141a105c224525789ae495a92fc3ed157d49760a19191248e48ce0b18636a45311d46a45019855a48cc80c80089d73196423e92291d720282783c29f1e0e01722d4c7b90b52445a252c4d709492d7632d82ab16b9496e1569232a4ab0a7c7c892549d27002474952599976202292ac35306a2050c92a52578e3601a425249ab8cb226aa3a8c1ed0ea2)))) (q (q (ReplayFast.packedGroup 6 0x2c9458d8a8315963a6c96c441b849a200a00bc0170836174c46685dd10021c7c60f8d0d82ba058c6cb85bd096e18da22ecb6b0bba32ea20dc0170836174c46688012466093c6e083810e7605740b185bd0c6e11ec22e84da937f165c72f499d9ee2141a495c28d1501114e5448ae514da3b547fd441b802e0ff62e988cd100232ec24b849d238e344a01ac24d20ca00d41644017802e2ca420d830f9a1a2c9201ac097019d005e1fe84532496333420d83fd08a61b9495e892b249600d43558df5070e205c3a18d5521de005c55c8ae314d62c145438aa1082e0bfc0f7830f0d1d005e20d83fd08a61b9495e892b006a492c6aa866d07fa1b9449590ef1bea205c13b874324961aac3b589bf002e2a9c8298d2902fe165483540179bea205c3b5915f0c9a3fbc13b83870dca0eac960817f0d0641ac4ce85950e0e11d426d91451af629745298017146135ee1b28831157a2b048048a389aab01e46aa8ab915ea2b8c5358b05150e25b4567828d06ba35ea6aacd5515022acc5778a6506ca0a3457f8add1af740245234d55902e37d41d48ba704ee1dac45089ab21aa409c23792ad001238dc146894d125e4024491496d902e1dac94148a19036205c7a383a925711bbe7cd8009222116e6773886a88a7114c37785cf1142115c31b8c0102f616e2377c45307fa13bc2e78ccd0b723cf4789445388360ff495e86ef09ea114c495c4f524551bbe01a86ef1fde106c877892b15722c7c5358aa1150e0bfc0f78acf1d3636ea4a2cd1122851bbe95e803508361bbc40b892b15722c7c5358a87159e4a0c1b7876b224924ae975892b12da3ed4422c70d0c7e1fbc4a287cf09be20c48af8a57051a21124b6c63f156a2c048878a6715062b2c3f787cf051a3af2056c743015a0ea41d3896d16321dac314846f191b0024493496d8e86254c646896c99931f3c7f94c8d8e86450c3e78b879d0e43524b6c63f156a2c048878adf15061fbc3e79215051a3b9a4a9d14515e11bbe1fe84f508a613d4377881b1e8e3d341d48e7a928b29e41468e5892572bc48f08aa8908b3d5c5d5467196022bc458d8ff115bd116e03a91a4815b266c5148b37163e2bd45718049160900d601a80ad249633341fe41f78ca2387a01ac035015a0ff420d86ed03ee4bbc877845b1af519b6646881a88b713bc3558e21199a0f8403483fb07e2116c3858741049e09341dd8d5512a6249c491892b1212251431f86650616037c14981ef2036242a0fbc0ad07fa106c6bd841b0dda13bc0fb806907f60fc43a0824f049a3554710915083ef106c1fe86ed0b1613bc29380c31c42454470d82c10fc900d605684ef07fa0c9c14e81f7249621143368cc920fa01747b692370a42163c1c182c903b225b401a8471239919b6338866d170d07de1fe80ad083607dc6bdc73700d2333627785cf0967161c29041f789de4a1a056c1f7083612cc0568df5191b205c23b8ed8815b12cc0fb83fd015a1b94925864d1bc637d440b876d0ed610d44d583ab2582462c34184fd250930a620b84df17e307bc93549bfa1de1aac55a8b0114ce43fc54e81ef0d1e481c565477b8016456a259c1f707fa02b420d8327053a12cc5d98817143630a490f8bf089670a74925864d169235ec5c384fd09f607648aa41f783ee2cc486f81f787fa02b4372924b083607dc88d84b322821dec57a8b0515c629ac59f8aa11876137c20b81ef137e49ac7708a4c8967193427a84b3191a462c3df8583199a330c2ac514187fa106c05681f70dca492c3bd8c3b1dc243d41fe86e524961dec61d8ee103ee446c41191409a532aac8848a55151628dc20b81ef1b8e34a43475239854230a28a0cab51602443c5338adf21fe2a7452481ef072a49aa770c32b0b2a03140cf8ee08ef71934341923903b60764115847b0ef6450448b806e8ef71dec95241f78c9a492c193829d1af62d2427e84fb0d0607dc0ec8035178d02b605692ef257948ae40d86ef102e48ac7a682771cf54bbe27a83fd08361bb4229c57f08a64bb67d28550a1370fb45724c71848a091c16740ad88360ff4355859b015a2ae44cd8a29166e2c7c57a8b050c7e1f3c95e88170e860124571859114d6305c5678aa1240e322a024c4df0f9e0fb42ae921518e22464388870f009102b620d80ad0e6e01a484d92eca16b164460b509b87fa37d440b92c31db22e9c25e86ed216a164484d52ed815a437e20d90de815b106c05692eb963620c45625143a28620c455e51438e1a0fb46389142a46343bc55a8b01221e2b7c87f8a49153a1fbc6e3905111e505be1d48e431f362f1a056c41b07fa1aac3768591257a37d460b881721de1d0c3b683ab02de05fc9188231015a4ba655a8fb590622a92056c63f0fde3ed43869145106225dc50089bd158202b454652bd883644fa715ce2b15753ed65338a9d20a23ed294dc00925354ae63b59052a34706fc05391689c57208c55a441b9c562ca420d8c83165643964128ac69c570ff487283fd0dc2106c6418e2b164218fc59f8e1d15761b9c5728a6d0d562bdc6f18dd11daa468c95e8a88a3472c1c20b8dd1164218fc5369291234538ae1fe90e507fa1b847158b1f0c7e1b9c5718ab90836320c89087c90d562bd46f18b0509be4ae494889f2a5732a1c799828d257138ae1fe90e51c550eee064832b0b1e0eea8aecd531231) (q (ReplayFast.packedGroup 6 0x15ac64e48958ad22252435c7cf10d540ae3e8903ea04f004c831433f80160cfa6b6c03d1ad934061458d009207162448145b38aba16ca091c123009d36f63e88dbc98d71fbc6355025849e42f2681c6571a054086325902a97a71abc5e947db8c0e1f6a80dc4ef20b539b63e68e6c8fbb00f43ee5017866a488a4a2c5fd12893fee30088169fbb1764931430385620c0a7cbc7b91f2d3f363ea919c9e5f20348934545898a151273ec6071cf93c7e15090c89dcf0d1c8df4e47901a44826cbc29f2061152e2a58e4690af0f3c42b404b849e012a4bcc7f325462cf2056c017015a25e46cb85d307fa23344008dc112b605740b187e10b7a18dc2c8847b09b53b863dc84fb175939668de8a989c972b9c55f8a3d1af62a42714c4970e75365e0568d0d8ba60ff44668801049e3704686838092f302b44bc85d3011125e605692510ba623344008dc112fa058c0ae863709a6365a22acb6b0e5238a4400864f12f2092c1238dab08aa1e82719c5970fc138a62ee8729185d379e58c8add1a822992682cde715cd02b600b8bcf015930a63e882d896e72dcc35f86b714cd2dce56f86b914b125b624b867c89cf139c68246e9893e19f2117c0b506022dca056c017045e2bd458284df015a2b3c5828b292002268c643866d95c62a8452683bd14d502b611786e9015a44fc4b68b30815b02b4336913e8dd308bc0568017200238ac598422f815a1ba411780172002268c643917d1143268c87a8dd11c5222845c3cac7157e2b045468a39157a30a452b48a19346209487a422f802e37d440b89a304ee19b411783aa8dd31ba489f86e9015a37d440b82770cda0ea44508ce30ed62b22450c0ad002e1f8c374866d0fc237d440b82770752165417d88a11c662e1a450c8a1156538ce1d488171c6619343b58f1d0c5211bc4574e33a0423b6425e84c315de291c3c485c324da2a023c4c6371c9616f2336c0170fc216446fa881704ee19b41d5864d258219f433f913b0f111ba605680170dd240048b38e2b8c9a1c5c711c67d0cfe44ec78f4d8b8fc216541964d75904a2a8a374c0171bea320c40b87e10fc6490c3b185950dd20cb26a3c3e31c71326632687170cfa19fc89d81db03b208aa4a9c1d9175921468d887898f121c1a187c477103d08be40d80170fc6205c3b087631906081418787b90f7a13f427d806d03b225c411781bc861f06146a385bb0b821254240864f0f7e0afc34040ad861e02b457a8b051572005c4a98b3f224244fc5828b1f165221445718bf105260a3455089a3150d2fc62ae84df0f9e18fc77348518b221fa464c885092a702b459487cf163e2bd4514899b1572005c2cd88170fc61d0c3f0855b0b2216545718a4d0d62012459b8c83248638cc9418e58928b13d4499c57b108b154c7d28ffe815b02b4187c57b1f8d02b649992eb12a624cc00b80ad15623f0c7158aab102e1d0c6648bf0815b24cc1878d75126621147ce8933227e005c4d1859b1bea02b440b4845a1de35d44a98933002e25142ca8844928b43bc31f87ef2462208c35689451fb921163f4832b108a344a6bdc293060e4b326bac5911f8d33c64188a4892a724cc4a949c795fa46cc57e8a7f14c629146788ada9267005c5e78d7b1ff6005c49983270652271c5578aab221229c452a8a370ac232745f8d001154d271e6bd893321660ca41938ffb2042271c58b8afd14fe298c52284df0ac20a3464e8feb15b60f842c88e22938f35ec499832720421fbc1698ffb17e22b144e38afb14fa29843e784df051a3cbc4518fcd10dd2fc600b87e10c7e35ec499832720423fec5f892e719692fc66bd89330b220c9c1948ffb05f61f3c5f88ee1201e29ca5f8cdf519064aba499cd7b1ff60bec00b8bf115622abc8848aa5151618fc6ba8595065632645388fef14aa24cc5534d75954a2aac5588017146e35d4553859110a135d61de8a5497e32fc48728b2b19062c8a5f8d0ef1af63fec17d801717e22b1454b8afb07120a4c26f8d751b1632645308ad9082e4aec7e6c8251b2a320c5904d8b85f62bec26f8d751486158406f900b116e234429e841710a22b626bac5910b2a2b6452184171b16402a5f8cbf11f8d326626c8c990c6204847e68467079a35d27e3c0170fc1214626c86390c6205940d0807510a13d5e3d0879f0e3a1df25f8c63f0fde43bc6bd8ffb002e16442ca8bf115823d5c4128fdc9eaf320c57f4bf18ab616443f785951eae2fc472cc2fb1bea320c1c391eb09be18fc47e88b11232402c72c8a8e99e3137c64ec31700412fc65f887ef0c7e32747ee8cf115a632d451d8a8f14b2137c149839501be0c2c7e34bf195d632dc54b8a4315b22c8453084df072a105c5f84f57946a0a4c7ab4fdd9daa2b945838a4f1546105c7ee4ffb957e209457b8c8315dd3fce4128b2a9f6b2b147b8c82516413d5e31f8a3b147e137c773cee71cb13b8614690211dc22b0451c902515793b8631f828d0fde3b8405a82b5114621bc4128ed49dc320945274e8785fa0c0451c4e7b85263f146de4067852623f445880669bdb092c02e4989853a13f427d8ded251a262272cc4df0c7e21b45bf83ed0d62485477986650e86405a70fc09502b6033a6f1cabd147202d46bb4dbb8c7e0fb44ce4d7b802e1f8a6aac6bf14c134a646b844a8ce319c45924bbd977a2f8a689ca67156a) (ReplayFast.packedGroup 6 0x1e2c4aa8afe8f17174c4028cbb172e411c0568603064e01e44c4878a92ab137c80b881312aa414480b881312ae21c4149882b151927ce05686011d0a02b43008fb713e618fc7da4f719ee22c7a7dbc7ef0fe62cfa4f9c0ad0c0244fc4bc80ad0c0237442f889f313461aac3739291226527ce26f8fb713e62b3c550829311fa22c46de8a6a93e7137c4128ac5151a3fe455e86e7190e28e42b089f29f6f2b44551829311fa22c46de8a6c92f302b43008abf15ee25e4928912092f302b430089789dc702b43008a8914f23b8c7db85b315013ede5398825150d3b8e53980ad0c022a2453b8a7f14fa454454385d3100223343858dc1049e01740b18ee3199229d47db915590562a0a771ca89150202247715151904a29ca791c64d1e453ed67da8b1ea28b290c54b8e9d9a3e34d46bd49f385264afc68f4593874e1f5a119c9f31609005e00b82330b25302e55c868b9576209455245b38ba61a2a119c6010b66174c400823318162c94595882b158d302e31f8c0b228a18fc74e4233846602246ca51458e3e450e596912790562b2274ecac510562c6a605ce9d164116ce30085b316562b1c4128b288b671804158863f0b6644fc60591270dc238ac8ee4c0b96422ccc3708e2a8b6718042ff8603227e18fc31e82b10b66450c605871723b9302e37384d918161e8433f800b048a07728a1c63f224f2c7c854c825158916ce3798b2116661c5c6054593802e18046e8859315da2bf45588b2b09be0a343f9886f11460ac4563882b104a2c94594823323d1164e00b86010be2164c5558abb15520ac455290650ba62004402824f0702058c8938aa70b6623dc5c49143156a1d1485451438e322aca893cabb1f6e448e4158ab4a0cb2a945bdc8251571164e00b86010bfe17c45bd85d310022014127835b051a37441588dc10702058c8329123224e136c31d855b0b2a45148a187f315ca164c6a85145960e2b044158b00a2870a346e884df1a5e105c87f8abd10562b92893d1230e16450c8938ed509be443c4158ac0a2871c2c3f9914b15a21c7c590914186de29b2893c59122460a3443787b711fa242c45188b912aa45048a18079202e449c96c5143851a1f843728bf11756115452b5141851a2b446a88a6d00f236f455151278e8a204a891cabf15ee44864158af0a1531adc43550658ba620141588801049e0e040b1828d1ba21c648a58aef1f6e2bfc26f888111a216cc56e4fb78b223eda5bdc0170c0217fc30185f112f22dec742cb071b532b044128b0496f7374426f913f1b522dec5678b3f163e1fcc1c68e5711e625542d9881315c61d0c59884d920c92dee26f828d06ca1fbc440886f0f6e234445188b90b663a142ca90a9104a2b1455e86e1134e1fa452b901716f62a32854cae51dae2c82742cbf11aa21b844129001157936a689f84df051a36a47428acf167e1fcc43788a3136629aa742c59509be0a341b287ef1ff2324c43788a31d0a209455e86e718161fa43858a5705f62572742cad11c6726cc5364da9a27e137c1468da9159e2cfc526835d0fe630947b74da989be0a341b287ef1ff221bc4518d51104a2af451c8591016a0ad417d90349aa32b447b78a4e99271bcc4128ce298171b9c26c8c9297e32b147b78a4292f32afc57b882515e91e2e2df8d510f15222e004800d111524be4d98c0b1b792306004800d001624ba445c00b129922263268717223d21fe56a835d25cd164e4518c7d0b6511561ae828d1ede26cc518430384f63a12119c6e108aa1f8209cc6e71c65005e0568b270272174c00b863f163a1a2c59740178272174c0568acd21522c0c579801704662c748cf8801166a1c7c41592d3167908ce2e987f7156e0d741468b27144a265c2cd8233166a20ac5978b3d1ff61d0c3b6876b00923bec57082b914963dbc4518b5b1af636a454f42b98b26067431a42338ba60d7414684df12f22fc44378ae1114613647b786310b26292a09cc0ad164e005c09c863d0c7e2c7459790430466435a0e9c85910ba20d444480af056a0ae418881d284671c5c3aa881d0f321c0495384d9227504e60568ab7160642a4579828d16761fbc26f87b7118222e443788a3159a0d74593859b2086435c8909123153e0c0c950838917c634046fc81f1249e31ac11981d311163abc43f8138a2474a7c40d5121936629a286fc0b70a112ed638881cf17693bce3e78ef280cf1fcc03350658e2e437a7fcc6b11ff108be145822e931313d44c44ddb8dc6376a81ec6b120c91d463e487509c0319647004895807a2252812c04b20492d8e154903c8f831f045b148618eca49fc3298eb7188e205c30d886098db31b44ca90a0a2131d9440b86010ca6182c40c818d10c331043548cdd04de1c2488f849710c140a63e782d901c603848144cf58ac233d2024c6c3009113963e784e49de715747794b75a1122dd2834c57920d1019e3e980668b731f3c2dc49f38f9e27ca80cc149203144063e9926aa1cb015c92e50df8c9a472250fc317143d05563598154975f161c5d750d18fa24aea0cbc081032d43263e79100a17b0a7c91250b38cae434283bc05b20ed41b60f7906c99531afc6544fab853e3eaa0b7c27702dd41963e7921499171f4464547518d661d42831c05b242d3cee0c68f3a9c031ee4700505b89f6474a81fc2a723f540c61559122993b))) (q (ReplayFast.packedGroup 6 0x23044458cfd1dbe3c0431f83ed1bfb0a2c7794c53866a47ec252925b1ba21e74385862f15ba2bbc7e8919f16f60d441aa82890556314c1c2c3850b2a18c2629cd950fd616b409284cb081a2c6487d83ed12163e845dd8f6b2452137c8158afc96f737dc4ba8013001610cc265462fa1ca263222cc05105e63d3c25287d924b6101c6e8814716f62ccc56e8aef08b20cb407c818f0fca18bc31691c70f3a125c8f744599e9e2dec0a386ab0b2a067431a818f2322035c7d887e505120bec22c811f05b22c64458890d21f51f667a7925b054a01e40758e2b241e03dc26982f9070a1e74100804b1bd112962ff860318a5101e02882f31e9e1f644d18dfd076601d40a3900d0efa27cc80384071e7601b425291911f22398a806c29f2026135c7c88357201a090c8c892470e7d37f617987d9190e268c14f80511e9e496c71592351bde36ac2698dfd0eae0e147e89191019e418a91ac29f18d21e6c7c892550e7e3f4412691de8fb317743ec82f31e9e01442ee917901d6483c26990130eae460c5995179960a2bd458f8ae3150e29ac8bc8a4ca4672afc5638ac1157a3324562522d960a2bd45948b1f19922b8a907ce371d264a6c86a88c111163c048bcc4df193938ae143823d048e0d426f7c07516f61df26b5c79f192318943f04c5399c63ac441286f292db464491a472da0b648b42dd461389ae18ac8f7411f95422094546405185e61b8408f80510bfe180c3098dab12da3244105826904de314c3cd872d1e0d32466b581431c3e1ce4831805d09ae32446294d6b853e359c1ac8f9104ca314a3c5c2690f3d184e3c582f2848b004c7404051823e0bcc370824500a201dc26983b324b61e2c1c285d10baa464491287d8870b18dc91e81a10b76058c6f7405185e609141c2811f0f1635ac6d580510ba217548c8884f2449014617680510c2607640ed8e2aa0b70bb411182191c5748d403740519f220dd426b80509b57338c86a88c1111633f476f8e3724823a4a6b5c78b12db1b843ecc32d0fc51e2e37085dd8b2a1f821c2d0510e2e44ec75c8cb90806135c31885950f110916370807500e61f84122896d0efa175431587390f31091682889f316f644ec65c90e6823f0bcc3708f4f00f2268c3f087e31c5609142ff86030c3e3c2c1ce83d30fb20e146b5811e87a7152c82d4385854a32b43ec864f02920e146af424585e601e43708f4f01d6177403b84d32026130c3c485d10baa464439c87a1048a36ac4b883d3080517761798f4f01d61b844d18e2b00f217741ce923b229d177692d87d901ee416a179c7d505e6005e00b878a85e7483c89f92230be248cc17985dd100a0d6c1bb9179246f1654915c6ed0fc10bce89f923324461774402880100f2422424b82f2938f271c58b42f39abe38641bb82a50c0617fc91585bf068647e417952338bbe44fa2eec5dd227d48c64518be2a45713ec27e854b20b648ec498438589023ec41c245dd8bba2012914d2671525285e1458a16a203105c0f79100a44b076c90d51cba32242ea3eccbb9054a32b432791cb0fb1488e742913ea43f1a04126867c8cdb2c143368b2896f727cc0a3925b0a3e01b24f9c07300ea2dea4b6c14723ee16ec8f7913b0f7225b2075c14700e60a941cf89f306b23ec492d835301d6464491a91cd00da25540da91ef108e0e1602c83849d0b174c4668e8506f6422424e8b970c6e18c48fb8595034134c64dd87bf1a624232802ca89200a2a1a90bc05900ae1d0208fc2ad02920024052921502ce047a42dc98f13b2287442d4a15930e274450a885aa317128c39e4e7f81de0ca48c58e7ea3d72ae45678a6b1b7a2a826c2cb29163e18fc8f54613853e477c0a1921481f713d414f87bf1e3200e40a48d850c2603ec00480a5058a48525dcc651177148569388356a40f1e843cc826b050d47ee57a8b1f15c60fb488251eb8d622eda78cc2ab1e3146ce27a85510aa6040c8d951e1a5b62ad28eecac5152e36f453051cf85b239b48e751d3978e310461551c996e62c9453186d115b53fb62e08fed0b7546fe23283d31d2d46f617e830514a133be17e8ceea36734b42e051b18496078a8d2c4f50aa2040c2db519f849e0e128cec4a10815177e2ef8e84a317310417a4eeb8b0613d477580ef0cf6183c7f28554a2fb08fc1a84c578c7e1ac462b5123852e20f2803c29f0cb608a48ad90070eae002c0a3835724523e426c2c1490f72361489185c098ff137c63f515b8eb2089c803512388ea3e42890c05900ae1cf2822c64d053e07648224fc1882e40aa062c32b053e3e447e082cb03b6031402e4d338d0601a433f453f96ca00347cd8edf0a7e34ca116cfb10459443659890518dc23c8a7fcc6171fe70e9440d4fb594b60c445489219051624927bccb6b0bbb17748444ee3806200b40178fce9d0b44344004c8d874643b41d2800d191932661d183a519c52dee23e80a096a30e8c93e49f3854a3de417c443b8cb210ea4aac47d045201b2450c0e301c22d423c5c78b14e22a94056860115762284928912291432dec55d478b9dc61e2c22e80ad0c0244fc05686010bfe1b8464389551932228459849558b2213643f48f8d1fa91e2e77180ad0c021e2c5638b2b12aa2ca4928897990562c924aac0ad0c023fca3c5cee3015a18046e885f112f227cc92885d3208e36548a58b33231a) (q (ReplayFast.packedGroup 6 0x14343dc915703ae1dca286c4c3177217040a482792589132e1d283a321da32640068009115e3ac2252c4b90c71109e20b8e30840315745fa41e196722b444188b3e80a3005c2fe80ad1d0a44fc2fe84f50af6154c7ff8dad0fc21f948d281030dc246442e0842700a246cc08a863909a61e543cb8fe503c21efa028c5fd09ea3ffc6d681030b8215ec33d8eeb1fca48f42698638802f1f5400b80510b2230dc10043d384161e2c1d94201840244fc2e98377100908be1b5822e840344fc1e982010ba6201440085df06b61c2c8a18b2b15a22c845518a8914da46f48c4445990562cb2219ca8d10562a721e9c05100f244fc2c885d3100a0dec84484d51f4d0e165608a8d14720bce26f896884f3193c3288070847b44848cf4203855a3172100cf79227d01463ea8051002d075611f83568373327c13c8ad883672bec56c8b17152e3f0453040eb8bfe180c907405185e63d3c02880eb00e606e414f81b304021d64138827706a23e441ba84d70ba20e142f881d50d5644ca0eacdd1190e075487a420185e601440dc81b3053e03ac7a7820304d209bc10086ab047a0f4c26b87951f223c1c8ca81bf166211646ca8b1915ba2bbc5db890b1776475c412880f158e21ac56043d385e63d3c07581b900a206cc101826f04d2080411e86ab22623f4459883d30be210ca22ccb2b15ee3b548c08ae5164243d41958c5687a709bc14f83d31fc648548ef824d232218c431b84078b2a48f21e9cf910686012c24b85bc847b456c80392570cb23e447f1806e840331a43cd8f911e0e3f8c02b8200840701dc21a83d31f22135c10185f1047a1aac20391328867475c599423d87a63e4426b8c8704790f4e14f8d6706a2050c0a4823f23bd08f687a8077086a374411e879f0f3217c4132828508b23f448c881d59f4e156c56e8aef03aa327c13ccd55162d075658c83ed0a1906e607582f31e9e014419a81b90eb209c413b8275086609e20dcc0eb05e63d3c028833503aa17c40dc839d04d247ec77983d30d56475a1e9c3351e9e47ec2f8879f104a475c5638cb314ad06e60ea85f101d601dc21a82f31e9e014419a81b90c4a1f84355840707a6014403c91f90fc906e60ea85f101d601dc21a82f31e9e014419a84a50d56101c0dc83d3a3f6475c77941b980e601dc7a782a500f20f4c9328e1905f209b4133835106b206e43ce4407844e495c22c920d2502052420344a58f3e1e64132828508b23f4439f919f092e12841a88fe30f761ef4155924488b31c6c4c6840b02863b2c2034433854a01e417c821999c20d620eac0eb05e63d3c028833503aa1aac10c839d04de47ec77984330f2a047c8b184cd0e0618f496b87eb08b242a41f68825158e2b046fe8a7288670e7477991310c5e458a10cc1d501d601dc21a82f31e9e014419a925b040644a4203821904f345948fd421985e63d3c028807922ca45e2101c073070a464410c82850f3a09e40258de906a20a9410141d581d601dc21a82f31e9e014419a81d523f63bcc11e84d7081610cc13482730f36458c4c6871d094a175427e90ba894b01cc03b89ab0e3a01bc0f1865b206110ce11e84d703aa3d3c21984538c561f82219d05b0e5a050c02e82850f3609e48cf8de90405101e5ae89ab00dd08f6039879f04d20a148c8838483ab01cc7a782a500f20e7492d80f705f209b4133835106b21e6c0dcc143233d03ae02882f31e9e129420380eb053e06cc0dc879103aa0ecc92d83850ba217547c8917d243507563c680690f2201d46f784350efa05fc8039257135618dc7c8806d1cc646420dcc2f300a203ac0d98f4f094a101c0dc84d709a61e540ea83b3001200340059255126107567c8829f028e10cc1ab85d5232208fc110884f23bd06e614f81b903aa0ecc92d8e2b070a1e742e885d523220806126921a83ab0a7c03a820102fe18dc31c85d10baa46442ca87df109e486c0ea92008403051c14f8e2b1ace3ec41ac879d06ea46444ba91f68373401c92b862f1f2249543ce8eb907660a1c731806c83670a7c03c9291064e262450d8cad036634c2075c2f31e9e129420381b904021e443c680eb076601d40bf877d0c6e18e44f985d52322165406a85a91e32406403640eb85e63d3c02884a5080e08043c886ab00f203ac8bc920f09861d5c3c48d950b8617540d086390ab6460c57b8453164108060dc838705e63d3c02884a5066a08048fd83b302fe08f419a805105e63d3c2528407040247ec77981b9076606240a384d70f2a10cc8c8862b22ce0cd48fd82210e0638043f280a705f64b5c22c90a9104a2b0452b8a7309be15745fb4459904a2af2219c14705da47dc8f785bb12aa1ee4381423d9de6374431c8595104a2e1a100cf4f054a01e4075920f09a610cc3ce8287048e015c11e82008867134c7a780eb00f20a943178fd116f6467c100c1a106ae18dc2d685ab099632b41ec843283730bcc7a78051094a101c355833524b611643c88def070a170c8c89221037247ec649875715ba2bbc58c83ed21f6244c5fd916f15fd06e61528079195a03dc17c81b9040111661798f4f00a2129420386ab066a1f648fd8ef308b2314c1438249048e08f412b916488b3051c22c8287048e08f41aa4ef396562bdc5728ad116422a8c5448a6d06d646f41458ee498a70cd48fd87eb18a61334269929b21aa) (ReplayFast.packedGroup 6 0x2dc43b286530c2a185c4e185ab19ba14a48d08097209101a60a5894509de2474034864b0dae1efc2a282af07f2175c18791610f2e1a940398a0a8baf185430b8796855f13bc90f868120fa0afc0d88529012e0aba2a2c4ef128a192c3df86d7172a47f4156803707f23a02034c14b128a1cdc62e8ccd0296251427780690a8a2dec8cd8655204e1efa2a2cccd00d21cdc79e814b128a185430b91610a1a175c2d087c7131201644ef87710a891cde4a28c99178633340348c990fc101a60348ce50e6d175e2eb85d90b421cdc034850c993325146668f3d123a1f7c28c880f1ff2357c8b08d210a19317636d875b0fc2151640788171032185c1d582730a8a1c6a62bc3d51c212e1e21786a0861f1dbc18748af8ee2205a314c6550f7d151635386550a89052e2778945186e247419483270296192c36b8f1d115e00da0a5c94509de333479e8c570296185430b91610c52016480d8c5313bd18a620285a1170e1dc4788414b9e7a466c0a586291035315e79e84ef128a30dc1698cad0caa16848cd85d70c2a185c6af806f0a7d314e1d39090986f0a9c8814bd7862228c25c3c6150c2e00325bdc3cd23352d4631f828b205607348ae498989de2622503c0bd0a4d26268d085248a6f253c4a588f50a6e35c24a2c945140e177e2ef89891bea3fec3b584ca940f161c3008fc693e7163c19649ab9e7a25d43824989928a180464149759e7a343c3844945928a185427788170986173c2db496d8f3e1ed41de4969958e28e45608abd14ae1e7c546423384662ca24aad1e91561251627785cf199a18046c785b6926333947ee48af87f23a043ef8572909f13bc2ec9277100a33946e48528901f185462247e78dca2f5a3ecc79f082e1ec46e3479f882e1f3c0f7830b01be281c81546138db6184a3cbc42f0a191e2e5d68e8103ba016c201477d9af6293239fc27907aa1432238c05108e201a2338d08d13750e161c28abe8b831da4384414b8b8216dc0af814a840703ac7fc82028c271d6c83f45ab8026002c21787711a990f4e5b2803906d224c211ec3a32121080e0758051221218046fa8c45074608f2075c0510142088c32a86570ca603ac0a3818d0b5503ae10180510c261b6c111864b0caa02842fe85ff1caa268c80080eb085e1d7c0fe86a6822f192c3dc84250afe46fc2aa87e7022e00fa101c0510142184c36d8c910bfe0f4c338800904060994657467180a23484111462f876608b2309c0a10bfe014411187bb1a4205240049215227e174c84485b1972e357a2d5c07300da0ab41164463893e102a141ced50b59088e050805104461b6c12484630506180c00545a9959e0e4c550446380a2028411186030db6092438d8463006e0024203820288c71b6c124800d0ebe09ac6b54249898a1324350422381420144124862f08c6004c15591031bbe16c41118073031a147c3bc85ab1fee16a2231c051227e18bc338913f0142180c23145dd9602443c29c44638bbe014431787bf08c64202238c4a12421118e2e988cd21123b9c23885be8447002c11183590e3609dc36f842f1a9908b6116835884d709ac13386a2880f09b413886a2849302840288077125a09243df8cad1415092603b80750f7a455c2d881fb08c5028602880a12446194c3dc82490db601dc3ae84d32025092639f8d208143014405092230db61d7426982790f3e1e6412491910c6e18c420385bc8ba32bec54b8d4f14850a1658d8a4914ce327456f40a180a2488c36d877d0142004c15582830016051c7f684f50fc61f842c885950c2610bc3528c35036a0d5c1ac817f065a18dc2e88f908143014491186db0efa1cb439f803712da177414280a107aa1e2a142c6db050a114c657478b8f2e014491186db0d421434352875f028e1e2c1528a0a8f171e2c1a9479780a2488c36d872d0efa1cfc2ee803712da091c02584530f411e2e1cf81fe8efb1b6c3a98e9f0f12472c4b684f50ef91e26110871d0e051df63f08591085d113622686328e7f052439f82ec8ee70164702421d843a0d5a39fd2b3109d1cb627d84fd006d1c6e2868c41174e1a8a33dc2770ef119c627d85df210118be27e90b6806f00dc01c86a48bbb16dc2dd81470a1a0f5401c45d594fa0a2c54b45ad95ee2b945448a6d149e327459045ab8d4607e40da917720fd16a635489d7036a45da286c6a51c861a82056c64b085e02b45d64279898612fc350422f8d46131c35240ada51a1a92028c0510c0202b46fa83a5102e2e9c742822f0b221f843f286e50dce132c268876b0c6218e439b85d500d206840908460845f014430080ad1bea0e941d1822f2486320c11ed0ed229d08be0288601015a3a1411788170e8637d41d28945246e08f41d283a3118243b45a8800d2536002467e8eb121aa00543868cc8847b1dac26184bd224a1e24919922d0b8620c4338422f80a218040568e851bea251413c823d24861b842ee822e84f3014430080ad1bea0e941d083a3102e251463d8dab098612f43c482790ba217548c884fd244908f60288601015a3a146fa83a5102e25142868595045e1dac26184bd0f12464413c87bd09f6455c2d58cb903ae08747c4823d06ad09e62e08149069609e43df422f874a0e8c1c38f0116a2326429f8eb121aa08bc71b450d8c023a146fa83a10746205c3f0924b040a132c25e86312322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc1338caf19223fb43becddd1d0a2b9a316c75d0ebe2bbc26f8e8521aa180c7f64223a296375456482930f6e22e41118da882eb2a6c7698dd5200e0794352863d1666452c6ea8175116236a48328e4b1a960a4c26f9146844720943be4175917a4662050c6db1d3e1f8c17d87e10b0e268c5e78c87001e0a8432b80f90d421a943ad875d1c8607940ba82231fa2180c05083ad1fee0b3c1ad8b93090218b40978ffb1da73b4c80b91aaa00f42b47fc88b1117a4a2c5594ffb9baa2ccc54d8ff9116222f46a590648c5b180c2de862d031d3fe6726915305b93fde70f80cf02c2063a7e8c6db0fc2161c00782a1179e13fc8814dd9902617d46d44d0f9bb22be22c6c2550a1614de57183ed163d0e0e167858d06e60e0a111c223059e0df465d838389ae481a111c2c5019e05a440541758eb61b6c3f182fb0fc2161c2c8855b13462f3c6438bad18da1c2c6ea86570542003c8568fd123be0d6c127838304462ccc6d4853715c629345358aa115ea05d46874537904a28e45468ac3157e171c2fa85370ff9343e58f86cb01be0fb467a82dc975b1b6c3258d0f002607643f085910b0e2eb27afc75d202537767428ddc9a1f192c7af86db1346343c1eb87e3079a329415f87be9fc720945614fc7959e171c55f4fc1a02e39327afc64b0db62f144d187e11a1e1644192842f04d607fc117426b84d632ba687c64b1ebe343a62ecd0f0eba31727d2c6090af6154a7cac6070c613e4e7898c6300ea08e23a3c1ef082a1d1c3474f899f623e4c1a945458bc615127c3c18b0aa13c1e78382389ef3062c11c4c658aea281c6328f129ed73c5c5658a8319de2a727b4c7f116190876155821c9e2715d42768f87176131962ba84ed18ca3c1e03a818b18c642c2632c23901ea149400885eb0809281e27685270ae6024c0088bb123aa1552474c58f09e6281a424cb2115ee23a44248b3c86431c3c190484990923192474caf7164210e41a188a715a23c1c47480791e262a8a7a8c07915462b44789cf9514d93c1e1ad836b06ba2cfc55d8b331dd6354640287271329319615886c70ad247043ee48e9914e23a45278d51016a15ac6324ef381de444215dc8a706262bdc05a82bb0b2229b40e68ebb16413bae401880106f22652773d1a30a15120613c84809d971eec3de83de9d73181c2a844b7a2520f7c24884b7090502fe03480be9d0b138426f8af89cc7004407e4e418c961b6433e4e319002127431d4e2b897a132431c412d81960cac2c7907902592e7618281ef173a322a70cc4e11629384640188011c0f179c65d4dcf8c961b5c1178c988aef15dc5a541bb83761eec6e78703092e1c22499c7bd0c0e24ca702c31306d6171c47641b7836e1ef43dd822f0d461da437b8f13001537f63b58765086137d63268c3b0d06076c0ec822b092a01726c7d0af1002059c60f46019582157c55f434395ee426c590406980d218041a1805117fe44245968069068601448848d8f1bdf20c45644de9a5d22ae26d5d1091565363e1a1860100d2014410191091a1a2cc21a1c6010686329c6c786010686205c40d876d0eaa3bec6d590d69b1f0d0c3008ca7068618046c78c8321ad278e38e89e30f35363e3008c831b1e206c6f48dab8ba63fec96790e68ef700343bd434386862cba6ceca37142e29c21a1cac9105e0d0a6b8ce4117a5203e8898aee86872cc46ce8d710c02203c6d585d31ff60d0c7828776901f3674300880f17fe37a6004800d001607026d5d2d320063c2a1a1c6011036174c7fd84c321160d0c4664d9d8c02206c2e9818521ce2e5c8f74d719ae22cba6c7c6011ff609dc40d4d718cf218044578d711b1e36743b18ffa9b3b18049698b369b1f35c430088af0efe4b4c9724d718c020e8c40d4d279a4e30826b5d15923bd357e1ea842e9aab2b9c5548a911a0a392c3e98e069a9b234429e4d31917a45ca687c64b0daa1a8219bc28d06ba0cda66ec74919b906d60da81fe99cb07bc108485d8c7a23f2130c67d243e462a013c85d10b220f401380e104c1338632b89ba99bf0764396488b95e2206c5c883a9111533760f9884c97f300c40168bf91391009e032883501c2009a659c3b5152d326e1b48b2e9933192c8494c5d8dae192c2864c0196ca0da478543d38012002c1e94bb98bbe2b6c5bdc6c7162d21fe43f8a788e6f28c474e8a528b5720142d588008d9b1cdc56d86cd1649282e15a8a5093bf27d47a889f093874774557498994d61c3453349758a4629f24a2c04b20e9185e36c864b243d174649c87dc8a472a5c1da85d082af195432b806e80d318040ab8c830c02148c03490d68c2b2a9c557903d1555055e27786010b9e16dc600852300d2435c30a861709ae134c2408d8f02ae1d8c913818510351f1e8618ac68e6f1ad435d8ade8c2f30040a384ef0b9e16dc30a84d709a6120491383a31935185660085cf1b3a18dc2c4923c8c232b1c53f91731561177e35786bb15b1175e60f805d1012092c33f45ab9b9a3da22a2ccc510090c3e6208368855f195432b806c806f192c1fc8bb90f7e0ab401b414b8d8e1b2452c406980d2162c72d894480d301a4308812397623e948584069928a13bc0a580690ca61d942ef81230c2a185c1578cdd22c247cc73489750e05048e3b2865319be0c3c091842f06d242cc1399032855f01a42ef894509de) (q (ReplayFast.packedGroup 6 0x10fe2ba8c908383002c0068009129a3e6c5b28bc71e0201e471b80b519c60c4c0e090d5087e01446d6800b001a00244a68a1309c23a4c7cd8b65178e3c0409288c117ee36d494d443f8016003400480391f362d9436d857b13410706005800d0012253421f80791c6e3e6c5b28bc71e0200e4019852d03823174232920e83831bcc005800d0012253467e8051142617d40e087cb016a0494005800d001200e40198c7f082e141623288c083830144509800b001a00244a685c30b8e070449e44658b22372221fcf9b16ca2f1c7808ce300f238dc1898125001a002c0048069217e001450989091c6a0d7449e8c1321aa23b42e181c181123c2a092c1c10a0a2e7471b8e61173a38dc4ed877b0012002c006855b0382141464890d508ca3b7c3e98ce3024a1bcc30990ab0fc231e467e88c10dc23a4c78081ef082e249c62681cd0c7e2464490890d112e19a421f8edc824b338c004800b001a14144ed877b024a209484c893c973b276c3bd8009001600342ad81c10a0a324486a8039006615946e488c093b7276c46085050ab60034005800900663e6c64890d50aca38dc2338b9d127a178c400895b1e15276e4ed8eb1173b20c467149db8efe0704282855b00160034004803900663e6c36090af16d22ebc8448cbb08ce0e02377c1cd173914160e0855b001600340048033129a276c86a85611c6e141463d86ee8a0b002c004800d006600e42ad81c1129a276c86a855d1182372400a85611c6e119417d83290656338c76f8f011d260a2c1408ddd0dca1b7c4938cfd039a07bc31f820d1122243445285049bbb0704005800d001225344ed90d5006600e42ad855d11823d6c74b4dc98dce3eea4edc1c1001a156c004800b0fc2484c73e89db11821b9c6aec015181b20ac67149db8012002c2ad800d2426181c73e81c113b61f943f08c0d0f7a15ac71b8e7f0656338c6498edf1e023a4c415893d05161dec7a78bc30dc2242467e892719870d747724c0d8ab6319c0e04467818e067c09341c19df6002c004800d08ce07025b4d0af0bc6093c40046c189aa385a28bc5e30a49119e77d855b001600340048467129a157c5b444679df6156c005800d001200e47cd8517181a119a28bc6c11df602fc28b4c9189da276a28bc55b0016003400480390066145c64884d908c1145e2ad800b001a002428b8e370ace2da65b490d48a2f33f42ad800d001600240198f9b1aba330c28b8127033e338c417893d12fa20026aec5e3231d33a64178ce299870f842ad800d001600247ed8f01198648bc37189271d260c640e68eff122a22b486d861d000a338c67482b306d63c1449e4cc38ab6002c006800916d11b0677d855b0016003400486c1192348bc5b4d21317a239f249ac6231ab91b062ad800b001a002401c80331f7511962ad800b001a002401c80330d56119467e8b691df61aec35a8c9088cb1aac2ad800b001a002423287e1126911960048b6500163e6c00680390ab61aac4d090d5006648bc233855f08ca00544a686c107fe4a6a4d0c9a10d4932463bd8fbb1181119e005800d001200e4019922f09b21b742334c71905e24f4634c72910012f464148ce297273d3c4844b8f904a3ac25c3c527093e368249dc57912751d260708b8f0d1e1a343a48ea090d317844344b7d8a9e062c2864793853a0a8466183f31f0d1d7e3258e690ebb418435246a7807e11a2338caa3160e2bdc5278ad1157618be2b08e9c8c5b3f5403a8e490b9718c431c838382ca0682192c5e31a86372440542bf809605ac32c82be858f012c0b586590d060afe24f83cf24120172157c4f107f214a4025868284f3492c666426b8b0e3d8a133cc57045a09e45c3422d8cae0abc0ab807120fd075636d89a2812726ec0498670825f0a7c7828377100625f48ac815f03a9028663686db1346028400986551eea0f5409787530d4607fc2038708825f1b6c4d180a100261954116812f166508b636d875b0d4607fc139826b19222072111ced500d21df2097c6db0fc2161c5e7910b0db61f842c389a30142004c32a8f75081a321c2ad8bcf175a16448b1812e82eb171c586412f95c629345358aa115ea2c1458f85370076371c3658f2d088d028636d87e10b222f3c11180a1025e195c5be412f8db62eb44d18bcf0fc2164411180a1045a1d6c3a187e3058e0afc161823f037e3a7c2c3855b190e077c7ba805b18e2093431e87b925ba1e846368c910c5642b42db877d04ce0c940978b9302ea2abc5538a5515721b2c1f68bf50b8e2ab2192c35706a206141054267870e0d44769422d8d421a9c32b81ff0b96099c126879a844710bc19280771ebd028636d87e10b0e16442ad89a3179e321c5d68e9f01423dd43dc87bb18da088c101877d0c5a375485687930e861d743af8383045a18bc1c3818900da02940538b93161a16344728be91bb22cca5c9cdd515222b9c57b8d0515d233ec5e88dd88707387c91e82cf0706012c75681870c391e4e35381ff04ce09cc1368c690f2518b636d875b1b6607fc35342238db6268c63682230eb6205c40c86a70c1a09cc1d542238db6268c0508f750c7a3a7c3f08587179e321c0978ab3206e05d6564835f15422cfc58284df044504be36d8e9f15661b6c5e787e10b0e3a7c4d18a9b1666321c3f182fb02ea04bc7ba87b90c7a088c31686a703fe) (ReplayFast.packedGroup 6 0x25483b424380ae05a419741af86ee200c40284a3025e0a7c2588243133201746b58169035e0cba115c29f029a48541d98d6682bf01c4037806d005104be14f8377100620145ec8c1f0e6a057c8ac81d9217900e655e8a39157e15ac52b803b064e2a3417d8385158223cc47b88fb01be243461388d710fa042c053803906ee0a7c42981bf04562b2c628812e84572af43688213041e07940f78ac704562b141f687871d8108ae36b864b0f7e39ac1eb86a480730e1447d88b914722a3456080df0fa62afc26f8aa5052639b480582db0ce20e1c0f78819158e1d945644033954e2b5451d8ad30c5e2a3a006c6071a4d002601986f3001600340048039024a300467e419380761222092c0291df6338c00288290de5001674980291df61af409281930fba001449c41939d2600a477d831f19c500160028eb1005233a477d4005914a2434006800b00120e2c49380291df63a4c0c98f01063200140e6822a87a71c7c3268f2087173a4c0148efb0d7a338c0348a131d2600a477d803d024a00340058009063e20bc419893d0ef631c43948f4f0326170c4ca85e310062424780894d04961fd400287dd09c224e412ccbed1d8623f20c9cce300523bec006800b001220bc419893d18da1dea062c95b101100ce0148bd11df500a6006800b001200cc00a8029181a1bca014c0c5001600240068033002a01a4014825919c620c449e87e10b22161c2ca8cbd09fe064a19fc33f1dd508ae5d58d59056500a6006800b001201a40d38033002a338c418893d197a00a4169853f07163c2c376871f0c9a1f044008851045632e4754438b80d2284c0068009001600a4169853f12121fd467182591e02031486a84e3034e33f43e78f5b1d2607044934029801600340048033002a338c418893d04b23c040148eeb1e160cfe3ff8d508053338c76f82fd001600340048033002a069c06290d500d2284c2718cfd0f9e049448483ab103617c474982811b7a22dc01482f991a214ea12cc069034e002c004800d006600547cd82b123a6338c418893d1c220cfc6fb877710320eac6918d97096220120d3c259034e1bca12cc00b001a00240198d5c832703149078f0b0c9a2f6438f87bf100e1c1a0bcc7f5026a064c1c585f701ba34c40bc40a9851a138c09b80d901523e3c42f88aa83830a3484f4029818a435407181ef001600240068033002a1ae43e780691426049447f88c7005222d445b8c27171223441068bcb039a4a6c7ad88c1082e40ac3228748834f00341e940c58af6002c006800900723e6c2ab860719c60034004800b0de635bc019c00b001a002401c80330a0a003400580091246069c2368e370b1e0024005800d087e435401c84652536317467e84170dc2070476f8ce305f21bcc1c987cd024a07bc12c90d12056242448f892111a222e40428df9120e3c042558401018909660f786bf060a105c3e68125001a002c00488ff118e00a431e87b10f66191c32289251e1622d445b8717184e2e24468867f0d1e14f46eb81bf04b22282236c00b001a00240d3843f08da43523ecc96d0f620ef2232c009001600340d3843f21aa119471b846d85f21bcc0d38ce303823b7c092800d00160024236893d1b1a284c27185f51d3a2e4a236c2f9192511960d3858f178633f431f8009001600340d3858f192243545e18cfd082e070476f8ce305f21bcc1c987cd18f23a4c78081ef20562e2c6fc42f9834e338c0e08edf001a002c0048613087e33f486a841705f224f44c1872f06b63c0420a89270c7e3a4c81581cd17790be60d382f9253610563708bde85f301a450987ed0c2633f4004800b001a197c31f89230c2633f4004800b001a069c21f90d5082e01a450984e3038243bc6718edf006625b48158e3712320eec47e80051e01069e0e08edf024a00340058009118e00a44a682f9124e0fb423286ab0db633f40288e930fa218fc50984e10fb221343f685c719a22fd42838dbb0e26069c47282971e162eec4678c83205617c420a841108da167a426c7d9001a002c00482f9124e119436d8cfd0c7e3a4c4a683ed19c6070476f88ff005224f460990d5082e43444848025025e3c023ecc00b001a00244a684650db6014450984e105f2249c67e863f03823b7c3e88e9319c61bcc3f88c93127a1f642e18f051cf624223ecc7f109c21f44092800d001600246dd829317251196006800b00120be4493894d19c6070476f80391d260c14232890700d2014407580a11eea24247808fef0c7a4532232c00b001a00244a684e11d26119449e8f4f12121f646368f008fb3070476f829319c60c14006800b00120be4493894d193a0d7471b8ee50b2a2f0c67e446580160034004894d09c20be44938e930d96338c0e08edf060a0fb409285c70a0e23ac4778b7f115a119478081cd06d63bc2232c8eb11ae23945dd800d0016002417c89271d261b2c4a683ed03823b7c09280a1190e33f471b87d103de21347538743099a404a17cc43905f2414478542f9801a1b8420184990942016c90341c383de0bfc14580df0fb234d44af41c19f362d945e38f01001600340048ce3038210fc86a85870fc22f0c74986e119fa249c3e7863f08ca1bcc0e18f4f171d070e3798ce3001a002c0048f9b16ca0ec417c81c3171d1196006800b001201a485f80051426242427187f51d79))) (q (ReplayFast.packedGroup 6 0x387c11585fd176108fe14f846505920b2c11f835106ae06141b8800888cb0a7c193860f047e08a41678cdd0f7e196403685a7012a0d4c6498009031a11940384c9380ea3d341d9460f86a20d5c64981851e9a00221b8c09502b6387c0a684ed0aea183c943837099bb13e427b806c99af3e441628525093e149a02ac39d00a932ee063816b0a4932e684485eb1e0932d62c7832b019204a2658c07500ee0ec20b7cd690926175c79e40359c22165440b881b02de1dac25e8dcd1fb218dc0258034994f28ec0d78aa70fea0a4c47e88b11af62af201ac5e70069326e3e88cdc81cb39cc0724c9386ae0d440c283b29923333c8814c899b9a200a63fcc4718ba31c61d283a300113176623881b212230be30d80089803176c02847938b0e1e4c2928eef0183030403642ed809e0bb40364bd1a06a44fa245cb2b15a22a8c5368dbd15750956270856b04aa141c03580b30156122a5bec22924f12d9e3228e88968b195c0fc8e3b0d45195632a842b0aa21814198c55516fa15420b9cfcd1606292c2b28ae081eb024c07a8a4b066213cc27884ed00da3e0c0ec8ae10db205ca198c0f51496024c2ad8b6715c20cc47c140f58126156c07a86d91f9a13b41984793a0be433234cc3df0aa2130424140f58126156c07a8b6706623f32286c0cb067b179429243318c9634945b6879281eb13cc27884ed00da3f340ec817281270cf45e8808b012613dc27c806d0662156c19e8bd10116024c28684f718021b745a2808b0ab62f4419e80930f7213dc27c806d1802181c49d80f50d5243040c48c208a1b13e427b806d0a1a24ec61783311802326c07ac1fb0d3203d40c4881e985f13e427b806d185e0cc636c9239186a0cc2617c4f718021b7486e4769932a18c48238801093a1cea286c4f909ee1ee430286090012275c3b48b2e8127022c19e8bd10ab615542a8818b0c0a181c0498009218e03d42868f110dba1da45a28b2e981b32c43108460980300fc74b4093867a156c5e88555011615440c580930c961b642864093867a156c5e880930aa92e4e0258e311975024e07882a3001e0cc4049424d849a077a286c2490a191e4e3c98b9297e31ef466b4bd1867a1094045c08b14962bcc2b58ae0809b194c03b876700992ef63b48008973b0fcc354807118812e4e3de82a122d52e3e27e84fb00d901c60c68d9a806b373401a873a80df1eec15082a3210101b6036807100de00225bac5c719e52d9657b8a6d149e2a242d6831724e9285e05a856b039a0bfc1458ceb17d60072509c5951785276e6448558938717d458944878ca63e2a1e4c7f30fea2c1c0348af8846b1fb445f8901129e0cec19c859f0ffa06ac1e48487046a1f0a4d0c63f148e4424522496d8962290c2b08afa929b2ac45638a991af6291249eca3f14ba2b545738c9d15f5249e55582931525168e3e185a2924709245be4383870618c2488c0c91213162428b49078fe61fd456880691585049630d8619024923fe016802f12be26d244dc89b107204dc12e48c789c616e2460c0091143182c653485f839a178c28b8521014e0f847c04853900e30843038d2708ee213695a906a900f3bac60f85e906f620123d6ca990c7e43bc3f2815f15351e1e3688c2711ae2ddc6fd84468de7193438f88010cfa18be24f8c2e8c2b1854229835b067e368c3bd88ab17f6228c5ad88a916fe02d4158862f154e2af454786f31af632d43f0462f8a020fb46bb856b0c5e170c28586ab0d8602245e7910e8ef73dbc50b8a8c8de72d6c07f86ab0c5e2a3c6bd8cb5207118be1f68d770ad6170c28588010f62351230ac591207511561d4800888a720142f4886487b70ac41ae82b30c5e11544a3438b95863d1452f42e5984a4b7a0d9d15514e5057e04487190bce17a44ca85d31006091c12083dd0eb21d5c00481b302be114c636853f15120cfc5388a730112174c53d85e314ee1c642f385e910062654123824107ba1d4c53f87570eb2170c7ab87df0dc21b9c53e8a7505ca21fc2fa895885cb002480f8639033a48f40be80d51c020e2c48841b38ba6178c26e877d0af618247d2845302fa18e20afc7190112179c2f485d310062654123824107ba1d5c3ac87530a7e178c636833f02be3fbc1468329155228dc52a84531eae1b843738aaf193a2a9a0afc7190112179c2f485d310062654123824107ba1d5c3ac80090ea61d0c29f835b0bc6170c63682fb067e114c7ab86ab0fbe1b9c0af86e10e0e11fc008801307b62dd43df832905ca16b47d28e4f11fa1edc4378919115a23944aa8615036618be5f88aea83674a5422a8de282bf1c6404485e70bd2174c4018995048e09041ee87570ea61d6429f84531eae1b9c35580090e860d6c2f185c318da0cfc3dc865b0c9a19647f2815f014e03548d482b500f222a445188ab1da62e245ad886f17f636fc0d992050f5a4a520afc6590cb6057c78a8639033a48f40be8e0088a71e4422943dd8e0a25843ce83dd09a611fa29fc089132a1c6440182410ba61d5480184fe8a0b22cc438863f138513fe40087030e0a179c32c847e89632bec5629145155d12ae23b88190992206a236c077076511962a9857f1fc910fe1938aa2871713dc2a942438a4214942508774835f0ddc4028243035e01a41c2c5d901d5090e1bb8803100a128c097829f001e090c432805d1f56) (q (ReplayFast.packedGroup 6 0x22c4486863f03de40ac0e68edd090b10f477f4427a2362b6453a8a59157a2a3c56d8ae50516073417f81ef0726249434588b10e16229468e880280371cdc31586e70db62d54877842719723fbc00d8ad915aa2a9c56b8adb240a138c3fa863f1f89006e2138cb90c561b6c5aa801b14c22abc57d8a97158a2c5c20b90d12132365200dc427197218ac36d801b155629e45608a9314ba24bc57e401b884e32e47f7862b0db643bc39b8b55003629fc5588b0b158e25548f284e30fea0d7445188bb119e21bc19c863d1b2a085404487190e0e170c7d7401b884e32e431586db21de1cdc00d8a8d14de294c5458a9509c61fd40e0401b96aa18ac36d86e70e6e43bc28b84270b1e32e43d684170c7e3fbc28080ff2056259c4f88a5f14aa295c52884e30fea0e248de835d0a0a21bc3db88bf114622e48b98a0b0566178c099801b014e073c4398951090a210a3d6c919114a1eb4271887f94f60e2c55647ad971218fc7f785e30112362c43644279e9e1cdc3be862b0db643bc37386ab16aa3fbc21387ad10fe2aa45558aa71a6a2ac243fc77d21de37fc43f8ad71c2f1fd46614dff95d21fd44c1487f8efa1eb47f790ef1bfe18fc69a887f158137fe1f68fef14fe2c2c54c8ac714c625548f287f5237a0d744518d41140622ec31e8d950e160ce43aa90a29a6b157431f841712b234bc2e180891b151eb65758aaf15f62b6458b855d23ba34d466d44278e6e1df431586db21de1b9c5aa8e011c9e260c6618d8d0aba37fc5aa862b0db61cdc877877d1c023b4c727850512ae204c45f8d8d0dce330c4c18fef0a2e1fdc1f685950f5a1f9417d8e17084e47b270bc62b0db62d5454092c902bd109e2ae8e4f084e262c50c89d516162b1c53189550c220d744518135026e0ce46a08c7d1db6097c6eb8b4e9c032a245908abb15a229b45958e53038137fe5308aaf152e2b1494c8b171a6a36f26c6cafb155629e45608a5d03822bf2661cad914ea2a9c52c8abd03822b6a4c1caeb1552296c5768a7703822afa39bc62b0db636340284517865a1cdc3f241099306178c08485168e6f18ac37386db16aa156c2c3877d1e9e1cdc0198abc8e6f12c46fd8fef127a1cdc5198a3d146e28c451c8a451d0e330a39bcfef0962347c47988a512aa18fc3cf89690e6e29526fdca6f14a62a4451a8c9d151d37766ee8a94997332e44c14df795f612c42718b088faf1ec43eb4df589c62c326f1c1b9162a2c2456b8a5f14822ab45748a9525522c2a6eecb0915ae297c53d8a41142e2ba26a2ca7b09c229da49ec93d14f100865388aa9155e29540108aa68faf2bfc54d8ab314ca3514523462b804618aa398d0030fae164c22a462b8fc215ec3f085950fc60bec39890a10c561c645aa8bdf04a1372652a828d14a136b651c8a73193a2afa052c0a500d91f5e3eb8d9d909a206a4bfca8b1b3a2aa2398c62b0e621c645aa897e9b4720640c688169b372ac45538cd11551365e55d828d1511362e55987f5161935de70c8af69adf2bf42fa8b0a914f3dec58445059fde229c282895494173fbc4aa89af16f2282a4d7ca6f152e26bc529462b9002200c0b587e10bce0174123862b0f412d56370872916aa2004401816b048e017424d92068c5f18bc4004b558e521b843d087e10c562002198c57f0dbe10945aa84c9066135ae72e8f649ad3181c40b86970aad359e835805902ca40426a8ca671aa229b46aec82b14ad35464308a649a9b178c405475d8eba1a82696c0ff017132265138d2c86ff0dfc6444035909a00d2429cbcf0af60ba437288529a8b037c1858d1f1a6a39b21e9c3d319f9254e009865112a534c66458a8c9a5b333c0fb4d2b9d3a2c02693c2a1054601b20d4c1a90f850df6674837d06fe307c0974d2595ee1d146368af0825f26544004003825e1c7c8238bd9000605ac6fa4ce99006201439a8994909b182c674475f803230842bd8607001a31fc62382e9109910a63258e810fc60cb4759875f0f1610a48b04d2380f20c9c4d18e11216a286c33b86ec85d330842bd860707521f9440b82e9174e155a445c77f2006164c004860d111533f6326871f17b220040b5805d04960b1c79843d38e4a20045cb849f07a533a63068008855b0ab403646a59a9a220201bc0371d01091611786a51cd6458412247598f2218ec0c086308eaf1d5c3ac800899c719a45bf893f0fba01e459e446d80ea11b2649c57f19ba154a38ec2ff0d170a2c5d58c1516f1183e14f8356849b2e2c645423f8eaa1d4c38c871d0e2e1d643ab8009047e09340c2878d0df20eb41ab829f0c1e1f8c821460f9b16410a2d3c2931f8a3932126c70b0f1a0e7c126868b0c1e2cac2d38b208d170e7c34545a7873e1c2c3c6824d0c1e169c56891411511183e0bf818d0f1e1d0c38588251a563ab431c859120be15ec91945a79346410a126cb1f16522ae4567904313462a1c1b78a6a847f05fc0c6804b1d5908ae3dc821b8e06130c38341df8ece37fa07dc29f01f608fc32987bf09da33745be82291c3e0b2c193860e81f70a7c03b8227242a0d441ce82771a5a08ac16782cb08ca3c643df80fb03be093432c857500b6086c101847e88cb1ee427b84f506e31c0c384849708fd03ee03b829f1e321efc2aa81df049a196407d805b08fe086a115c29f242a089c1a8839d1a5a0e8c039809502b6) (ReplayFast.packedGroup 6 0x2d5463290ef0b2618fc7f785350e6e07bc2fc8ad715aa2a9c53a8a3b01be1fd417f8fc505b517e631586e70db62d5463285930c7e3fbc2fc8a330f3e29e22fcc62b0db61b9c5aa8c6521de164c31f8fef0a6a1cdc35581cd05fe17e45208a370d171fd40e089688bf307bc01d879f041e2aac1e488970f6d164e010862b0dce1b6c5aa8a7d14c22b6458b8aeb152e290c63287d103862bea242cb17090a2b6a103cd9515ba2a045598b1907da0a344ce40218042081c7a7859318da0f6a2c9c0210b2617e440d8b9108a917e601085931099142653f8b17158e298c558831122f50f6e60985350e6e18ac36d86ab16aa006c7f790ef0be2205c64187431b2a362c4378d8d114616e44aa43918712169a103c02118263d3c0afc62b0db61b9c56d8ad50f9e1cdc56b853516aa2a9c3fa815e804318ac37380210e6e2b5c57287f10db62b6c3e48b550a6a3d3c0afcc6d1985008663685010a6a1cdc31586e70db62d540af82071d9a16b41ed8a7d14c22b145848b172326290c18887f10f923d3c05a8021051a0e4445188ab10de2fec6ca85090b8602221edc15f040e3b3429a87370c561b6c24283db14be29ec64e8a40890b29fc5318c9d14890f6e5aa862b0dce14d4280815f040e3b342d687f107da18fc3e483db14a228c42b580b50a1623944378f4f1b910f6e5aa862b0dce14d4280815f040e3b342d687c90fe236b41ed87c90c7e1a2a1edcc9d03823d3c51b420782be140429a87370c561b9c36d86ab16aa0f6c1038a8916422b445368b2b230a16b41a181cd062218fc67143db9612297c53d8c9d00f22902103cf4f0fe218ac36d8dd102be14d439b86e70d562d546c685f500f2271c2ae850119b623cc452820714fa2abc5218ac507230a3418983da840f157466d88f71712235c479890d082e0fb431f8d35189a111c5db82071b91057e29a87370c561b6c3558b552236006c182815f1e9e380472785f51b19057e5aa862b0d561b6c39b83050036446c29a87f702be262c53f8b1713aa2a645638a631656379414583ed1e9e07343f885f923da14144aa835d117e228c939833b16b6190409b87ac82bf18ac36d911b0d562d543fb815f158a26f45008a57151a29cc1f681ef05fe12147e0802482bf2d5431586ab0db61cdc182801b0be2446c29a815f14fa17545308a9716420bfc0f78f4f0af61fc41c98505155e1f9458c88bf06ba169c1968089067218f42f482151dfa1e441c8875682bf18ac36d911b0a6a2d543fb83ed02be294c5378aa30fe23d3c0e091ec82bf18fc31586db223614d48de815f151229443f8839303de169c439415f8c5646f431f83ed0db6446c3738b550fee0a2c7a7857b23da1f941ae815f1bcd0c165848a5f152a2c2c58a8ac314f60a2c0f783048a6b1cdc31586e70db61aac5aa87b50a6a1df46098d7712ce2d446778d591c3e38642708a9503de21d463a8ac31a8a0c161828517124921d670c84e11c3e18ac37387370a6a33bc3be8c130db62d546ee8875035e15ac6f14e1f8e6e14d43be8e1f1186351270fc7370a6a1df476688750c561b9c6778b5516a2259c3da87b10d560c5c0e68e19176e2fac6754e198e6e14d43be87a70f6215ec3f2815f15dd356658584e115d933be56b84e115a52d4658484e115d5259e52f84e114b521d651e84e1148114d629a8e610c561b9c36d88750aea305c192ca071e2603c407985e31a860c948178f7e90eb14d443a89518b0e305a43ac5870f6a137439b862b0db62d543f282fb10ea138c5848a5f14f6217c58548758f6a137457d8a5d15fa217c53c45359972137439b862b0dce010436d86ab16aa21d42c7892f10960eec271801b16122b5c52f8a7b152a2c2c29a82ff16a124be2c7862b16aa31d43f2801b0be22ec42d281130a4a149c2f58f6490eb18ac37386db16aa1aac65c87371086212c3978c6490972b0457d8ad51526297457e8aab1b7a145c3978a7890871ed43d884e315ae297c5208a950f3e2c2a41fca9309c62a52308cb0709c62c52245d02d15ed109e6ca8d8b11f9006e39b862b0db62d5400d8c132236109c53e8a61152e2b145848b17164207bc3f883931bf22c6445980890e32255c401881302d61d0c4ca85e70482091c1ee442796aa18ac35586db0dce006c609842722361cdc245898b14fe27545858a99158e298c59587f1039a0e4c7a78ab112aa22a44518b7f1176384c3088135026e2d6c3d6c3930a5a420c677857b0fca20fc19688752499122e5aa862b0db61b9c00d8c13084e446c3fb8843125e122c4de8a0114ae2a340f782ff1f822a940128cb924bd122e00d8c13108624bc31f8b550c561b6c373842722361cdc7f0848b14a62a5455187f11e9e3fbc545835d038215ec6a084dd10be2a42245c62b1fc21b6c00d8c1322361b9c5aa87f70f5a29b42458dbd19720d0c42547ad85160e4c5bc87ac925f29445378a731b7a21ce7a78a70908718fc31586db0036304c88d88430d171a2c54048439162243431f8b550c561aac36d86e70036304c213911b090a210c4398a531fde073465c8bb71521121645a8b89184e22c4486863f14ae2a340f7902b039a0bfc242820e90e722c4452890d16aa18ac36d86e70036304c213911b1fc2210c52989af1ab22eaa421c63f0c561aac28b87ad94ca1a2e2bd815f0fc9145e45a8b89184e)))) (q (q (ReplayFast.packedGroup 6 0x3504388870f117e19043e18d4a8cd72f3c00d875f10a61bb2315c549051602ec2c187e505f62f3c355804109f233740d184ed09ea20ac5958af715ca267c4f48a2d0c561b5c4248343164222fc0e68f511a8222a43d5864116fe2ccc362866b067e1c447698abb22e61f0c58a462b86b60d744028abb217226522a4c01b14e629fc3af882b1511150e05d854314fe2a1c509915e8a8702ec2a18a63142635422a1c0bb008213e431585491096150c89f484b958e20c4594462b89da2f3c50986ab0dc22bb45638adb16522c5c54c836b07da07344129273165636542a6c7551b4915265658b25166e150c4128b3889f3160c27684f906523bca2a1ca130b061f843038bb31ad2311c08a906a8837121457641e383c646c420d4207949a2bd44468ae281772f3c42586050c1200242a5857b0a8613b427a84f909ee337426e83db0176006c36d86e120b216b481c91af247609dc10340bb8af6152437680bb0a99152642586050c12152c2a484f909ee33743dc89d718923204315484b8af60c0c81c454d8a8644fa181c57b0a8633741818bcf0a9a21cc91d842d1095153636d8cdd0af632042a680f31a0621d643f83839c5612f41c148738db615ec658850990fe126e0bf906a832b06542e48b6f10f10f6e1ed8a3917ae28ca1edc3db062e0c4c52b43db94e60c7452843038af613dc345855701e6126c43f801b09ba150c276857b0fca1f8427b868b0aae03cc24d887f0dc216b400482fb09ea33743de87b920b2222c02b81e31c7640fc103c46510e6365428483030f92330c1ed856b111a21d4103488d950e29ac64e8b1e87b713741ed8a369117068431a863909ae17ba43fd06b1ace068224dc57b0a86126c318863509a64364402913e90eb171c4128b14893715ec3f0854309da13d443a81a10c72134c24d86ed017617ba43ac5e902ca18e4269913e90e72afc51c8abd0ad6146a345c431097201d42e5454389ee337434585430af6181c006881710e611bc263884a90e7181c8338fcb08ee258a425d1350aad1eb631f8fa28e6f290451d8fa314851426576850915b5150e2a1881a8a372afc51c8a730a362b0a2a1c7370a8640e2232ccdd044a119239bc4f909ee206c30d86190a9646ba399c76b0eda0022345cc5d19ba311c237862b865a304205dc62b0e6a307c399801b132a20140b180bb0c6918ae3dc84ed09ee200440185e7132a092c79845358f82122e00183d2864b0a7415183f30eb90c1656887cb1581057e329826f1e22357c2e04021975e006e00d815f1186006c0af8ecd004218ac37386db064a0c1457643259e9e006c0af8ecd1826008429a87370c561b9c36d8b5506060c162ba832486072aa457b87c91bfd057e7a7801b004214d439b862b0db61aac5aa815f060a2a945578a55155a2ac45548aab0c7e39843e78a3709163fa418187311c010c0e01d8565082e25cc4dc89fd0bea39bc2728ab30e86223c469871917060c0c224448b80421cbc554430582be006c01085350e6e18ac36d86ab16aa0c145758ae915da2b9c31f87f50f9e260c03c8ae7147a222c692908515ed0c160af801b0a6a1cdc31586db16aa3984182848b1612297c5858ac314f62be4520838b0f9e159445181c118fa394c6c58cdb0bf317c4641448b803618ac36d848b0e623742245c7f502be0c1400d8e6105a614d431586db0d562d546c6848b13162c5c4ea8a63148a2b1c8f48a7f0076073418b88a9115a0d741468c270f6e02a476e8b830c863b6c13e888c8b270a34440448b96aa14d43fa83050bc6022458c8a8114ca070456443db948628c473281c114650c164a8801b8a6a1cdc31586e700821b6c5aa848b0b2632e42fc90ef0776006c56b8e17154d006e2c9862b16aa1b9c020848b0bf20eec00d8cb907b61cdc36d830514c22abc54b8ac5114e2bec59084170a7e365486843058b2618ac5aa86e70082122c2fc83bb003617c436d90ef19720f6c29a87370d56212c345903d0e86205c70085f506091a2e2c9862b16aa1b9c020848b0bf20eec65c87371232229443f85930c562d543738041091617e41dd801b0be21b6c8778cb90a6a1cdc2fa8e01102e178c947459387b6122c010862b0dce1aac5aa8aeb15a6296c5488abf0c7e164c5738c1318ea2bdc53b85171f69164e20b90d11e9e2aa21edc0210c561b6c5768cb90dce2b6c5aa848b008217e41dd859307b517e624584ed125d164e010862b0db62bb424587370dce01045aa83bb1ade006a245c48b0c561b6c2c980210e5e2bb2245c5930e5e122a1cac3950b4d122e2c981af004214d439b862b0dce2d545758ad315d2296c5488a3d1552486431f87d106161fd4149879f0b4e2b9c609848a8b27008429a87370c561b9c36d86ab16aa164c2fc8cb915a62ba452d8aed152228f453b8947243218fc3e8831700760a2c10789051122341445288fd18261fc45b245f980421cdc31586e70db62d542fc8adb15da319400d8d6f07b70f6c59545f99fde164c01085350e6e18ac37386ab0c7e17e45698ae914b62a4451e8a771552251c90c87d1062e00ec3fa8b988bf3164c31f8fef0a6a1cdc31586e70db62d5463290ef0bf2294c54a8a8b0d1629ba2fcc62b0db61b9c5aa8c6521de164c31f8fef0a6a1cdc2fc8a5f14b229745188a55082e159406f87f50d4917e631586db0dce) (q (ReplayFast.packedGroup 6 0x2e9c15382a9173902ee59c87cd153a1f2c58087c9164a033c01e8b3501d6055c05d80cd0c961b5c0d480f31f4906a638d822f04920bbc62d415796721f3454e87cb160200f44618b3481d72ce43e58b01007a2cd42bd80eb16721f3454e87cb16021f2459280cf007a2cd460b80bb019a15442aa864b0dae248a075cb390f9a2a743e48b25007a2cd4075815718c21a6c423415781d62ce40ab80cd819e2a0c0668af10f4e0a120abc7c9164a00f45ed8b3481d72ce43e58b01007a15ec59a40cd96721f3454e87cb16021f24592803d166a15d427680eb0dae055c0d48e8d21621a6c13f88470ae63d9402c849f019a149213fcb390f962c0401e8b3503521f3454e8bb10aea44d20d4cb390f922c9407581571a4200f459a87cb160213b42ba87cd153a06a4496842d0aaa0bac3f241a9967203ac0ab803d166a1f2459287cb160213b42ba87cd153a06a4116855501e600f459a8b390f962c043d487c9164a03ac36b8b1b14ce1f3454e8157035200240fe884715060734276822d0aee292418b87a50d5615d42b983e10cd2245445682b7014e0acc5658d4306d62cda116c3f30a9e32020d4cd2109da06340048277186e2e720abc03d166a1f2459286d71636299c35587cb160213b42ba87cd153a033c56f87a90f4a1e8c51089dd132603c41548bb10aaa131434d905d16c60bd45418387031a0bec19481cd1aa62b2c0048a4911220e7401d82131dba2ad413f92c7136622a445185fd16fe22ec58786691c2645cc19c83eb0351045e0c6871a81d72ce43e58b01007a303c59a40cf807a2cd40758b390f921f2c3e68b2516022a7436f8425019e2f2427680f11a4201ba075c117164a1f3c0758b00822f00f459a8591007a396c59a40eb807a2cd475f8b250fa20ba454e40cf807a2cd43e487cb0f9a2c945808a9d0dbe109408b8c3519ba01ba039ca7307262a22037c3311885019e15083248073174c00d85b100a201a407580390b2a2f6c63c85aa807301cc2d8805100721b5c325845d0fc63c7419640398b62014400c801b0b6201440348073002203ac2d5806f09fa2004402824f1c52468448b8ce123ce18f45d285f123b600e4033882b044619c2033cb39156a2c045248a9d221e019a056cdfb152d01ce2d880511a4201cc03480eb019e1b5c0568c1f1afe175c404867f0f7e337c6e040ad8b62014406786d71a4201a407580ad04923432056c5b100e6033c02881570026014436b91db003202b20abc6d71a421cb42df815d16d5033e00d85b100d203ac2d5801b019e01646e69258819f01cc2d8805100d203ac6bf80cf00da13ec31440cf8b62033c028807300d203ac6bf9103212a017432b8ddf239a1374009854302ae1aac36f8e1107fa1c2c24e85f10bfe180c7d3842f23a600244eb855b1baa3b4c3388f970e8612c40df88130fae31620abc5b100a201a40758d7f0cae377c0098801093a00641fe91c70bfe1e5a039c801003616c40288069092e01cc36b873b049e2012039c07318ae08b4240407389861de496e807302ae1cfa2d8c3851b25150e2a18069215a452c1c2c069070a080c49888050b1e42242d8884e8a87362c2a1884b0d7221cc445888da1222132445cd8b0a86212c35c85ef8bde21ce40d8c45115e214e1d28008909738b459846b99b16201c2a18b230036362c04d8a9b159206bc5408b2d163229942a6c28103de1ae417e87af0f461532335c817103217be1d1884c8a9b07345cf820d0e86223c40c8b5b070e2de21bdd08713321cd479f409b854a0e842a3881909924b0c3bb907304e234ec1ac837b013605322a1cf69166509ce00d8b2c840b09cc10244658a86068c34380bb0b0613b4232801b0a931d7c5964465834615342a180bb0b0613dc2328acb166e209459c86071766205c2a48b2c88cb1a1c27c80bb0b062f3c37087e50cd611945368a6b104a295a232c4f50d0e19ac82c87d109da13742328abf157a29cc562828b07da18fc0e6886f12163bfa232c6870cd611948078a8688cb13d4343866b20b20bec26e828b109611943ab8791033a2f32232c4dd05f61a1c33584f520b20a2c42584f70bde10c423280ed0c12155a2f7c4dd05f61a1c33584f520b20a2c42587d119ba181423685ef16ba330a425c1ef0fa21a1c6ca88fd1162249459945ef8d0e19ac27684f509ee212c2ab8431097201dc26386390c62067c2f7805b0946441a425c1ef05f61aac3e880d712be145c7b8466b89ee400c303800d0862002407685568a9b150c27c80bb0cd62a3454e8aa1104a2a8c2a68a9a89f302ec02084f88cd7006c03c8a9c8a87150c276877f03461a1c05d85830cd61d7c8938b328ebf1f841e986ec8a87068c3bf86870176160c27b87e503c6181c40d88170a923b6471584c70a8515263038f4d1bfa41ac2a1c1150aad078e3bf913e834702ec2c184ed09ea33743de87b9008213e42a1801b179e1aac3f282fb0cd6068c59c8f1714ce2c3c56f8af1164a2a743e687f10dae2c6c0f183ed0a922ad4315c33f1659152654181cd05162b2c96389b3121e228c45f8b5b06722e8c6fc41a38cd602ec00d804109f2068c2198aa28347006c0d18d5114c5068e2a4828b0cd602ec2c187e505f62f3c3558cdd034613b427a862b12ee26f45008abf157a2b0c5688e9507da0734564833f08a62a941ad8a03121e) (ReplayFast.packedGroup 6 0x50625582fb0f7e13741c3904f028619b4384876d102a050400481bf0336456431b414193ce05020a1cac7158228e452b8a8d22022af20a0ccf102822ac452a8aab154e0ef45454141a1de47241af87fd129e224c4599205236e47846bd82bd14a504f65b68e1b00d904c61938b49134503e62b28e9c81a31c7c065c717227d01be77a8aec809f3edc70e8ab880171c7c38b806904a61c8c8c88c3b0c9a002c007801109fa05042dd90f10f2617f430180510dae00643cb400b8e464644326800b00da13ec027847d23fe1e4c02886d7080e1702005c14300d230ec39080d100160a840ec8f4106560c9c1d6806f00a2032c135406f83b20a8432687bf0dae2d146ef84ef034e3b8407c806f0336063a068c7232322050c61d87210c9a1dd409e826b00a21b5c0db87bf0b6a04c43b38d37045d002e39191911876193406884ef09ea014436b81a70b7a11ec37b8267186639a40e98591035a002c652819b0899069e30185ff0b5e04c60d382250b8103463919191187616fc2dd90f102621bdc2fe800903a6014448180d104d5074e00981f91b9d034661d81610e46464487887210e2e034479285870121050e0e981430405074e034871f0e2e094a0d1c51f18922ea20a1cc3b02861c8c277907d0b7e11f40b7ccd9018b0aac156406f80121d9c64b406b8af2108200ac59500d6005403781a318f21522035c7e100d631e45418e5f05162a72035c01515e2068c56f80c5160215740378b25082e1f3c89f86ab00a22c3c59b85c705de28844ee899314ce31ec5d98a8315960bec1b58ed1016e01ac458891902de397c54e416f9596299c59281ef1bf2355c347406b86d615743e785c709c236ec5f688a511fa2d9c03582090c8e074a062d13f034631ec3038465108900560d1806f018a0054587816f24961bb20b7cacb002a2c3c0348b3902de209459b416f8b1e005458784ef03ae01a406281a300de3cd401c85d912b602f46cf816e802b005410fc58f0fc100561518b39018a01bc0d186ed0cea03141fc84010b36163c0d1801520be2cb44508857235a2134004819d20d500562c787e50b3603140d182b7023a067c292805d09e60054596821f0456215c8d342b78c6a18ec30584da8547068c037880d227e1bb4139c7c11659075e06385db0a4903160eb8b371cc2163c0d1806f04e622c445280c484e72a7459287d123c20dec91540c583ae2cdc1518a831cc22a7453382ff0516163c0628527014e0ad415b92c7039a2ad41bd8b1a818b163c0eb8b371fba0a8c5418e61153a299c17f88e9051613c41398015064a14ac05380c7056a0d6c062432589e217ac4cc8727234e087c115847e83af068c0378b2516e623a41518a831cc22a742c78adf0fee0bbc19281d7014e41ec293852b16021ee427885c3082e0054565836b0662252445187fd11c62f8a198cacb153a2c9453381ef0fa22eec5ad868f23c237e43a1838716ba2cb20ebc32511d2163c19885270a5613c400a905f03ae3aa4596433185462a0c7308a9d14ce0bfc0378b2503de068c5b9828b0fa2163c87e87e51596044c1b582b51152228c5c48b5b1bf20e1c40c87430d1e103487f8c9516010c9603781a30b1e48aa177cb370fda41540348b0e854739840d1812d81920cac2c78041025a359465a817d05de31d407e83bb054610047e98ded05990bbe65a832b0b1e35940be88e9106e03f2175c28b0c7e0bfc3598e9085d307bc17f86b31ea506a62708af083472b2c2cb8a6703522a7417481a31dae2c6c0378b250d6618fc1c383bf18f2206454187430ddd068e0d18a6700de2c940d48a9d03de2b2c0678c7b15060dac6fc88b1114a2f8c0e68ed716350ba67d681a2835306a40d183291f5a09fe51583a110362064306860b1c8508b667381bc8353299c55a81a9167208b44d38b1b03461fbc56580cf0b2e01bc5928c791cc21f6c541910f038108b6067859700de31e476b8d1283533cbc0d1cb3703462a0c2cb8c788347033c03782b1034601e459683d3067e344a0d1ce611dae0ac4067806f1a262cb4074c0e506f21ffc4cc880081cb20142f6886480df01e40748b39017601bc5808a9d159641bc0728b1b17660bec1958a6715060a2c4128b371d662b7c0208ca10b2a18ac55a87f3258e26cc0d188a30aba2fa45ad88bb15e23dac19c80d70a6214bc10a84671026055c3a1863d1dfa2cb20d1c99313ba288405d8b39153a2b2c54181cd104a2cdc58089b31152228c5bf8b5b18fa384c7b590831f820714070883d03d6219c20985fb1bae17742718931161d055e14581cd10de48c2077c28b039a3b3a075c6d71caa0392074d109165903965ed86d70c963b5c2c78c87085239c4122406f81d601bc07780e480df1b7c2c0806f01d2431a072c58318f2039463940f39a421a54074855481cb2b7c2c18bdb19422ce40668acb14ce160c4128b3701fe03945878eed022a30fa072c99313ba02ec59c8a83153a0a2c565906f17b62c6c0e68825166e14b43f8862b156a4b1c4d988a911462dfc5ad88bb1c26420c7b5833b026a04dc07240eb98e60cac07540ef90c22cb2075c6871d7e068a05dc03d166a2ce43e487cb0f9a2c945808a9d0176033619480ef019a1ef46478cdc819b0ca42c18e8b169610b4075818d019a1eec73f40eb93d608b2066c583169610b4745818d1cfe))) (q (ReplayFast.packedGroup 6 0x39d417341c38a1631dc0854107820e3d6c55281c309f60f120e1c48918f62a2c2448595154a041c55981c3156a006c37084fd1815070e0e1877f08ce37a2244c1070a6215ec42a84888a632a945458a37154e2ac455587d914a9070e0e18531078b0f1455d4531820e161c42a8ab510562a920e1c1c3020e122655985351bd1070e5458a55020e2ac437090ab0fc2303c2448aa70b1e2aac53881c3146d122608386e1156229545458c0f0fce2aac553812d146e1f6455241238c0e048a1fbc0e5214e411a083c3f70b0e15840838a8b078b145c55940b18d6618fc4868d091c2602c20bec565082e138c3e788d511e614f45e580dd091102c648688a5130a02c47c78b5e820f0b4c1fb85610fc229540348aad155e2ac408386ed078a05f455584e30a6237a21e2c7e505f631e46f48a711fde14c426e885e820f0b4c2b083f70fca0bec52a8aaf156242ac5538107025a2a945388fef08ba101c1c3818f1565041e2b083f721562ac452a87e505f62abc3598a37154e00ec55881ef05a62a943ec8aab09da181c60385512526035c2068c6320da149c4478877014e08441e2810687ef15842a783f7004637a22a7cab1155e2aa40288aad09c214c631f83311566145c2298aa515160d6c3e88a5502ae29c4703904687ef01445568aa9155e2ac455383f70a62165c55c854f146e167c2e188011566145c781861514e1167e55483ed09c23344283870b11de200c55988ad06b6145c708897e8b2f2aa42708aaf1f86171c6cd454f87ee48da298caa70aba2aac3768bce87ef2a9c5548aaf15620fdc2ad856b146e006c55c87e505f60cac1948a5514e245fc7f78ee487ef01445568aa900362ae42e3854f154e0fb42708ab119a2141c38588e5156631f44678c830eaa17c440c859f252e11ac1fb85308aef214469945618ae62aea198c54f066214be2978d8a8a9f2ae4027806913cd0cc62b08aa50ae62aec29f8517209a2ad45458a7106622adc40091090a9e179c2f18ab10e8633f45578b9f14a90cc62b98abb0a7e0cc22b9c4fb1549158655285610a2e13ec55d4561954a1c9c4ca8719156a1c944ad882b10662aec55b818f08a6153c255881502c618d431b859109b5153e03489e71572114c1ad904d14e22a943d784ff0e161c7c557851715160bf48848ab112ba295227fc45300d204bc120840f09fd15266a184531002059c4ad41cb8d861c440e58ec088a3170c823417d89da15fc5e78c050c0e3ffc87984510a4e18e40be82388a63186430d905281db1824076893a86cf1c441b381cf1f522d62297c0692295145e0cd8f471b3913f65e78aab00362ae41698069155a1f8401185870b2a2a9c5548a3709fa028452a87d9156113f65388fef1c0913ee83290411056006c55a44f383164382258c4db097218142d2449781a61efa013c7d3004d1206071874888cf006c3af409b80d2026a0cac0b303290af68e482bc83af034c0eb40d18a5a034222ec6cb0a2d113666e89da885b1f443a344298f9a473a210c7d10e39104e5e89042880f1f445bc41c38fa2070a200c6ad17690ff627b865487e7178c77443d38bc6363a1dfc6ad1935005e034801680ab0a9402a42a98b6600e2069c4f10551030e15380d280db030c036413f827e01b20a2c14500d903c6078806c817b02f40364149829201b204bc09700d9028e051806c813b02740364099813201b2154c4f300d9025604a806c81a70aa4036409f813e01b2046c08d00d9004600880d2829b00440a6400f801e053207bc00f01ed03f600780fc857b298c5228adb164a0af456343bd863a36421ddcb3714d62b3c15e8ae2876f3f1c56143ad965a0e0e4198ac886632a944198ab4864b0e0c40b42f990662bc2156c71f000a2cec38b83b68557031c2f283ff0a550a8e2fb80e31ab505660b1815916f9099e00a8a4881971df45898aa115ea36bc5268b05116e037c2b085f505f1001638f8005019508be2d48b3e80e701cc53741f99586138455f41d78f160f447404125824a3fcc0144129814e035c09441b7999e44520d3c0c70b1e049a068d0ef1cb246d429d8cdb01be28ea002c00518761c8438b818f0336034448e85e50b0e1f9c196819f056d066e7a383a911810346098818f001630ec39087170c9a12ac068819f0b2a3b5c0208d67056e181c426860d102a05a41378709024e398c23f40d1800a04c40c78387001630ec390871f0e2e1c2c81c857b03ae189c0cd88170eda0eaa002c00b0e4630ec390871f0e2e1c2c068880d000a1ef414e829f054231ec0c78933070e07e411181a703360eac3b688170be2189c75d81430cda00cc0e992b7036d07e62f28792834f12ac406822303ae1f8437284db1ace050c2f8866d0066069c95b81d390622c020d3c03303a6069c4a741d7901a088c87784ab0ab6164426d81430cda074c4a788b3106247820e9c66d13ce06dc2f886370b861ff41af8de8836f19b44188de9149234ac54e41a7828222cc47a91b719b625320a0ce0f1472295c1858a8c800b03440028131831e0e941d188c0800b034461d87210e2e0014372867716921f7c8ac82b702c605841674005a0021f8c63d81310c9a03443df800b0e4630ec390871f0e2e1c2c5e787e10956161c26d8953145e063c82781410e12170c037876d102a18dc0cd8004831f206c40c876d1099) (q (ReplayFast.packedGroup 6 0x2a4454783ed082e40f422187810cc9095647d88b911e6028c083880d0af6161c111859500d20a4c47e87f5148235ec5614219a1de412c5928a9d02ea18fc14992be814700cc09883a1047a20342bd8587044616442ca80a3123e234457f81b7164505d62b68b00814700cc1d283a30012213440b8761074204c411e85910b2a15ec56480a316022c945248adf153a1f6453340a38af604c457f8591047a15ec01983a3109a205c0988ac90b0e16544068223070e0e843a180a31646291c0db8a9b0d6e23ec183886b11721ecc96a40a38b2204c456e40338af6161c2c885950ab601a40c785a5006608f440c84bb10361d0c96185f1109a182c30f827103ba2bbc0ba829f06b20d440ae814d001e028c3df863d23922b744c88b2282eb2034111881b0be203444798bed15de05d45408b31148e421c4028f4316320d6c1f68d15151d05d6406822301a223cc5f68aef00d22a0452381751f650776152821920e506de56e8a47202a2a6a04ec5c704a900ce01985b1031e37ba019c18f166216941f4840b0b62063c406857b0b0e088c2c885950ab601a440c881b0e8617c4426860b0c3e09d4402880106b61c2c04e8aef22da0df46fb8ac9199200ca04ec8051002093c1ad8435103617c43bf881925861f3c0838543101a088c2ad8069108e16ac6e081b7090607741ed809d0fbe2a0417b828d20e6035c2a5853b0f7e217447942f78f760a2434083e1148e3ef4577409d8fc60bc417b86751d9602721f4c40b031e2c8a15eca7f051a1654522858715da28644c589d50b222b6c60f8ac707b605445318f6f1f7a02a445483e307d2309c0e482bc8b67254c3ae45b1831e2cb408385a5031e16442ca85870ab601a400d8c1d16622c8c5868add15de291c2e385b10dc21f8c17d8e351502268c5328ac90fb22a6a2d8cb19007e3fc22d2c18f1eb913e60f78390897736cc6ce440ba122367211ec873047a21320f6c77f14e21fdc8028131150104e6429881a807f19e459781ed15ba00fc52381391c190db633c8b2f1c1a07b48558adc807f03fc0f68add1c1a19e459786e7097613642c88bcf007e18b206ec4e30bee037429d42638c1238fa0f6cac903da175a100c68d04c61a220f6c1ed15fe15ec2058a9b1592080458681ed15fe150c30a8e0d14ca16cc3da84f906da458c5998125020e36f41c481331df113e62d884f9148e299401d84bb087206e42058a9b15920c1c1008b0d03da2bfc30a8d951c1a1ed427484eb0bb62ccc092810721a210342d245db9536185453281ef1592177c58c8925116a276450e8c270b6b001c10745b388162a6c30a8a6503de2b2427c8a47060e1f440f68aff0976365470685b3024a176a2d9c543020e44b42d341259b6636c409245b189f2291c532803b08162a6c56483070c2a08045868543131e177c57784e10b8e15ac0ca85b11631160e2b587d10b0626722d8c56b0fa21c541f68dbb13b2287442c85838a0e0a5414b88eb106a235c65444f983da2bfc2c184f918f22a0227cc61509762c6435881ed15fe160c2058a9b1592365427c83e107da198c5778be709da149c4548a65014e309c5df843d05d113e6564836b0c2a12ec58c86b108162a6c6ca90e324e5102e0f68aff087212ec2d98c170b6213e42058e8b1f0a2d2a205cac90b6607b457f84390b6212ec706849f081616d430385da893f016426b849f1f4d16d685883cd0d1516ce0f68f5c8b63397c60b8a8104022c340f68aff08722b2425d8a47140e0c4c57780b50ad6361c08388251666181c2a341ed83da2c34100c61b159107b60f68a9b0c2a105c3e78543159212ec6ca84e314ca40ac3ec8919148e23f414585b283db080454083270c4e185420b87cf0a5a10e456484bb1b2a177c63d8c17148e29942d881b90b0e00ec57780510efa286c58681bf032a18a42f985f70b6a07b45cd46298b8e18544ac8b188403189c30a8439097629942d881b90c5200bc0f48201148e2c6401d8ac906d6185420b84bb1b2a263c706870b039a2874058889111aa246410984491ac221aa100c52d1632398425d8439037229946ca8aef00a21df40ba82008c5312ec21c81b90562185420b87cf1b2a1a3448c890d0c52291c7308b1915de0fb487b4629897610e40dc8a650c2a105c3e78d950d1a248444b8ac900763b7458c46278aba15945778e61148d186e03485da8c331864617461589762c8a309c03d09c6158c32e45fb8d660a2c0e682b31152228c5c48b5b1916204420344bb9c1a12ec3ad91648bdb163c5e144bba2ca383433c8b2f0db601a458684bb0ac202845e785eb15de2a047f78aff020e171c1b28a1319f2291c17d88ec8bd736cc4268816897712ec8b245df8e262c622eec7cb1be112ee706870b159212ec2eb45db904a2cca2ecc679165d175e4178b2e8b7b177c5bd44bb8db6314c3ad8bff183a1e641d484bb0c25169630385a48b6b2c6438a885a840307341f6820115fd16c653285b115920c7c1888b2f0b6731ec54045b194ca291c18e8ac88b5f213440e41838b5e060c00745afa3a2060c0a645a98e9e2f922cfc82f1549165e36b8bce8ac3161c5e1454f864e0a740fd82f1178e03de0c480f68a63388403644fd8b0e13b47b6850d1f4e126624c84b0820f041c2b98dab157513ee2c788f0891306b40ee43c5863a00ec3258c270f0e) (ReplayFast.packedGroup 6 0x7c3f28545013b4224295811d1c6101260248b19020e01a45848ac50152028c45f803514fa32cc8b98137026a04cc1ae88cb003e1f9458d8a9705fa261c4e89109162e027432286471072221488e832d1a5a0f1a04eca97162e1f44562803514fa027417e8069161202a427c8a608153150c3fa81310661028e04e8a97006a1754051823d02622c5c6ca87d110e1028e459810723ba2c5c8848b18813b01a45848b5109c6048c57d404982622c6201ac035163e2b1467b801f14c2305c54b8c7b14862b145e18023162e2b643ec8afb0c0e320c58c4035803e305c63d8069004206bc5a88aeb0092308401a881a809331ec0108aeb00d22d440d7801f182e00cc13b800d102e00d62f8896c806706bc00f8c170956384400d8c7b109a205c284876900321c9c3bb401f80d220342ad857b0b0e16542c8822300660e1c0518107003e44242a1809d0092040401a80a915b232dc54b8a4314c200ec14987d301be0c2c16c80d9116e18f443d88d1021a371c68f8191081a17c43ae8c4502861f7c0a0403582f2012400f809d014200cc2c383a7064e00d2054c57b0b0e00cc1c380a3020e007c884809d00922bbc050859101522bfc0dbcca115360a4c3e980df15ba29941f6830b19ea402a0bcc01f013a028488480d082871ef469384b70c6e118c18d83de82831efc4dd8bf1013237cc7e4410185423242024c01f013a028488480a3006616442c3857b0b321b5c325837d064e16cc23b871b022e01248b0817f04c218da04ec01f00660274056c3a7075221346228008813b027400f9109101a15ec2c382230b22165405480ad04a20c2c1808a5081b31f4c47c40a9803e44242ca8a46813b007c2ca832d0b31012666084da803f028c083880d0af6161c11185910b2a156c034801f15aa2be45738a3f15fa0f2405490ef1526027453c83011c6a02d458280d9196e012430f8801055a2bfa06cc63f07da2ff42c9409d8af6007c05180a9124e43bc08383c915fa165451f858715ce01a457c859115aa00cc1c3880d04460274582801b06fa38445808cb719561c2c3d6409d952643bc08383c915fa27244c08a0d14ba00ec35f830b03de36fc2d388b1116a191c5f68c27013a083c11b8210815315ec00f851715fd007e019801f074e213406c88170e86006c1d48009094e145c2a180a3020e20342bd8587044616442ca855b00d2348c8e48aef02822b741ed81010f6619144ec8a1d131e2c345238a6515022b2401d835d02f202a47f5819511da38e424781c9143d050603485870b22028c083801f0a2e036400d8d2315de16541ed880d0af6088c5858a45158e106c53f828d06ba23b415e90e882030f6c3e7841710d616e448f8921051a0a6c6e488d911a2225c5198a8314e625ac4fa8a7b0076111c6dc8d4716ed0366019801f074e0ea4004884d0a2e2e44068cb3100df2b244188b2c803f028c0198387101a15ec2c382230b2216542ad90ef003e22c446a88f3123201bc406822301a22964518901514c5034608382930282370a037c0d10be201a45488a8f152a28d44fc896f1532105c2fb85f30a7a036452986bf0076111c1f18e391a221a3a024c0a30066161c00d88170956122c76c401f803e00cc2c3804915360014326911f151a21346418a9d1062122c550404980922c8c2c3857b21de028c0838293101a088c034804916161fd447e863d003e00cc2c88595000a447c563884d19062c9424588310cd9012600f80a3020e00cc1c3880d0af6161c11185910b2a01bc002864d0092447c55e884d19062b7c418848b15c501be14990ef036e291c47d80df11720b641858a648093105c051810705262fb400f857b21de00cc4068587044616442ca855b00d20014326911f1aaa21346188c83009205d47a4853d1b8e1adc68789ed14721fd45b38bcb0902248445c806e809300cc2bd8587101a088c0518595020e0e1c2c888fb1172012451c806f9b7a28c2024cd7b0285007e2bd80a3020e20342c382230b22165400f8ad9162e2a5c52184171b8e23ec45c8d7b1589007e2bd90ef0146041c4068587044616442ca855b00d2007c00d80490c7e01bc5f6821902022a4454a8aa107da2dd2080c55b0af6161c2ca85910146041c00f804900de18fc877880d044601a414982550202109a10ccad7151e1fd494e406f901a088c47980d10be2320c0db4049803643bc083880d044601a456d8b0b15da291454c806f0fea0fb4149899d009236544798101990617c4068401f8af643bc051810700660e1c4068587044616442ca855b00d2007c56d8aed148a2a641f680df0526012445882d90616298a024caed17da109c6798f430b8601bc8238a7e803f01a42bd85950b22161c40682230146041c10c90ef0ab63e7431f82f701a217c4080829305be243447e801f13ce1fd440b8a1115ae2ba43a1804885bf028c08380690ab615ec2c385950b22203411190ef04323e7417b8101052603442f8863f00660e1c45888d51232498425a83e912f62b4c56b8a3b0fea17dc06f8d4f11021a9416f8a7517f610646538b53015616321f4cd112079040631f8a91151e2a5451a83ed082e1fd429e83e911aa24642218447207a04043c08d1a87d30fb431f890d17da23f466a8a9b19e63fbc2288aa085ef18fc2bd90ef0b0e16442ad88f311ee243446b8b8904aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2340548105001a0022082d2c30312063a07cc01f011a2f3c054860701f21dc43b78d692416002207cc01f011a2f3c37680a98c0e1d8c3b0879100123f5c31c408d9b4a023400f8c1701f22a6c01a80f9003e023460b810d154201a454a80a9152631ec51a8105151e1594529803b107e26d44b787e10d5619ac08391090dda43bc54c88170efe18fc20b85f11a5e14e4349829b053223cc47b890d11ae34246838449107212b4091c8df099d043600f808d182e03e45498c7b146a04143358107006a006c40c8021209a0e1c0db8a9081f30414046801f0fca0bec3f08c1718f619ac01a8069021a048c8848ac9006a19ac00f808d18f6305c3f087e5020a01a417d810d0246442457f808d18f605e40d2866b020e007c60b8105006a1f843f2806905f6043409180a1028617c4884854305261aac3e980f91c2200843858aef0266268439b40f995c603e452641a580d21df40108b0509c62c4a0bcc01f0cd6023460b810518f600d43f087e500d20bec08681230142050c2f89109020e074c0bc84e310622c3a0bcc1331062099a099ce9d0aca2b72091c107052601a437690ef16162b6c57e8ac7148a138c6bd856511623a742fc8426821b041c14986ab0d0e18fc376896900360e2411989e702f20d7c4f383890fa218fc343829303de370c27c88b1116a210c48688bd184e2be456a8a0d139228fc684833b09d213ac01d81330b69041640c866b003e023460b87e10fca008c36f810d006a0bec05c81051542413454d41058cd6007c0468c170fc21f9401186df18f60434877803505f602e40838069052604145858afd129a2ca427188b1209a109a082c66b020e0a4c1c3801f182e1f843f282fb00460434034863f020a412c587826702ae2c02082c63f0cd6041c149801f182e1f8435587e500461b7c63d810d21de0bec05c8817109a09bc1028477070e17c47c68069024606940f78dc3116a22dc4598c27171223444658c4d081a41345678b05149a2c4c14083bd16ee0bcc06f84e3037e2bd429d8105078e0d6c0e284611c2a215c6938709059e196c03641c58c42115c295852105821ee40de80d2834b007c3f282fb18f601a452f8a3114ba02a40ab4123820e0a4c0348543024605e652f8a3114ba055e27180d88247041c1498dc3116e234457f8a4716620bcc0108aee821b19ac83440b980d2041c05c8387031e478a05cd0ef13ce02e452b8ac3158e2a3456081ef09c618fc2d340b9a1de279c0e98831161e2a745338b2509c618fc27c408d8172048c0468da515f9023603480b902462c2c271810115321f4c335810714fe2b1c1ae91e5006a02a450c898b13aa023400f87e50fc20434376832d14c6141400d8157117e2ca431e8d95249e320c10a85f10e0608d43ca898d0b863efa091c0350c7e023400f87e505f60404335810700d2048c53d8a6f14ea29cc05487d114a2434427c840d082e137475c8a788287207423b8508824700d4046801f0fca0bec3f08101021a02e4335810700d21bb4196801b0286048c3038465190a3014641838701ae2b241ae8179116247ac01f836f1852294a0bcc8a5084e1f444d7414380d219ac0838179003e1f9417d84dd0f4e138427181430c0e3214602855125260e1c0898c630a4e4ac44b38a91157e1174569417995ae2a5452f8ac308ba36f20a1cad5236e2b04549845d14b9048e31f86ed003608cc4f390ef0d56041c6c6887110da23f44378cc3117e2dfc6138b891162228c20b85b918de34244ef925307162f044e58e090402071c0e78a57071207148b981330f8620ec1f284af0795023600f87e10202043405c866b020e20343738123102e181c877808d0a8636542d585e3044603f64e987b6811b007c3f28101024620646d1840f00120cb405c88170c0e43bc137838705f61f84355810d0cd6041c01a8069101a114c27f835b0e16256c0258151033e059c31d845708be14ac09382231bfe035c73180fd197a0234384863d028605e45858a7f153202a4077417980d2257453d8a6f14e602a427c414394c6294452989f1135a0b6460a81768247007c3f086e70fca0bec3558101021a02e4335803500d2050c40b8607065a00540bc81a514c629ac52f8a5d131218fc4f384e3024506963358107034a07241b2883112ba2b1a0e4cb2906de2b3a0d2c18f102e2134137860721de19ac08380690e161c343818b1316522c145678aa10c7a02a427184f882f3457c5434143803e1f8437387e505f61aac05c866b020e00d46ca912514ca2a040e68667122a22b45e08b30828344946ca8a811bea033c59181238f9e21bc485866717563ccc4188a56819f2b2c53380cf03822c92086c66b1fde145c024892b020d04062078da325120022068cdad157902e605c910914c902e605c91091b4a2bfa05cd109150214b411e8107221200d403480b9003600642d585c30bc62b745778ac907da15744d98bf319e502e6884801f1786034201ac0350a2e2c62024c3a104fe151c40c8c2106521834426860b04e2077201ac049006a12ec2f58761191900d66598107006a012400d8b1f227a29f45628a9705fa17540348b090152261c4e8801f20722f0c07f8b1714c21f448ee88b11166229445e8b6711962f9c104924f22e606940998135026e20e441e8885113a02e410b827d078d028e2f190af0042) (q (ReplayFast.packedGroup 6 0x13b40088099079a3d947c980590d2a025a04cc57b181e023c2768011140e35e434a842b012f288c04b87be811f13b4008857b181e13f460b85e10dda023434a842b1a4e1efa046c4ed0af63ffc2aa8609047244ac202852680673db47c98f4a802315ec63c80150af611940088bcf0d5601d403c87e5246e0bec079808d0132028c7f78033020e007c76986ab10562b1455e8977137a295c5468abf011e0d6c05cc4531591023e1f681cd0fe6280c6a08d89121e1c443c286430c8222a445188bf184e2d6c19d8339041a10a4047825a814715ec7758385233a0cfc793842b0aa2237405140998af61f9417d807908ca007c5688b2115ca2a2453681cd15ee212445f80991d8224544568f5113660d6c55d8453119a3bac8ce8f27100a10ac251869881470f7c30284828133007c551828b145a267c4f48ad10e161c443878eeb020e3b4c1ae88011a82174c3d586430c82306c58a408d8af6350c2f1811d0c7612647b64075803e44fa01ac57b003e41642fe8034802315ec00887e080df059c1aa4035a34a173c0284033905629ca008c6d70af60104232801f0066154c2aa8ec70c0a318c2188013006a00440cf862300de1a0c4b2824b101644fa037cc1f227d004600f81270c7605a400880498bc644fa01ac4db093a016c4b240338af61f942328115006617c4835863909723ffa019c57b0fca044c08a80d700f21b5c00f8033100e44fa019c01f223615ec3f282fb020e3b4c89f8eed1a86394c2338b33231a204c4ab88b31cda10ca00fc01f006621543f087e50dca00d463d806f08ca301408a804880df01d4019803500f2007c5ed806f10aa005463d87e10dca1aac0348b0d14ca2c8c5648a810132201c0464099953607bc1458add082e2b244c78a1d13b2150c083912d06ba36f486888b1116a191432388a5117a2e241048e4506724324216889b026a3dda03acaff00df00cc01a8079003e1f843728bdb10aa04c40c780050c9a12ac88f80748093181c2a884a520d500d6019801f0fc21b945ed8855006a04c40c78517000a193423b911f109a142201ac033003e1f843728bdb10aa00d4303804900de050c961887480df181c019801f0fc21b943f28855064e0c0c1318fff10fe12e42e54049803e01248334035803e00cc5ed8b231592299457f80350a8600cc00f87e10dca1f940348b0d15ba291c3ec8a9b064e01245408107051a01ba046c831166101be00f87e10d5604043a188c6806b00cc00f87e10dca1f943d9806f011a00d456e8a6515fe2b245238b31064e01240108a81020e2bbc1ae9008811b007c0198bdb164501be00f803310aa01ba01aca9b15ba299457f8ac90fb2291a019c033011a007c01a875b0ee21dbc2058075909a0024035c075093500d6046801f0fc200d440d827700d61d843c8891b001101ae00f87e100661bb201ac01f0fc200cc046884d0ec61bb2019c08d006621343b680991502028c083801f0fca0bec3f086ab011a00cc426876d0ee236542a187630c1618340358743006a31ec60b8f8d21de02e40d28141004238441bf81a1172620144ca810d1f92251414480fc8147007c3f2808d006621341388771102a182c306806b00d2028c07c8c7b1f1a0a7c1a883591f220dd486c814d09aa18ec086c437181903e60468033109a02647fe40a3866a02640468033109a09c413a8763102a028c07c8a8303da2a1a07cc01f0fca1f8463d829f06a20dcc161837520be07147d34099803e1f9417d87e10d560234019884d0eda1dc46ca806b0e8600d403480f9039a043426e87b50efa354c48c81330092026457f413380d201ac086877d0562007c3f086ab011a00cc426876d0a861dc43b18035020e04cc090c5e30b5504360468033109a1db40358aff01f20ac400f87e505f61f84355808d006621343b687711b2a150c3b1806b006a01a40908107051a04342d585e302f201e48fa81cd056236544378983114633ac5234179851a43bc07e412181f2007c3f086ab011a00cc426876d0ee236542a1876300d600d402490ef02421c2c7759124824303bc54d40f9811a00cc426876d14c9026641f84e319162c2a019c08d103609dc1c380f900d600d400f8069101a1f843f280231cb60bec0bc80330242041c0db851708a60eac877832d06b605fc68982b90c7217a42f1845f0446049c053801113de025c04c87bf0c7a07243fa890716162a5452f854d14f507267f788fd10de22c44518a0a836f007c76c92c308ee01e419241219036023413b81790066007c3f086ab1cb6008c3f2806b006a01a4406813107420e9477580a30a863b646ca90ef065a2e9c385822309a238ac3188121132a179c23090b91b020f843df82891f4105e600f87e10d56396c01187e5103602343a1803502f20cd409883a109960e946ca84d11c56131c2e5812118f6005423083e1220a43dc48588311776295c6988ac682f3007c3f282fb0fc21aac72d8023011a206c0358743006a01a408381790a2e02e40a0cacf15422ca4535863f028105e608385431db204cc60b8476828309346de40f9811a03e4082881a82672bfc086c92b0281041613b8b8c81f3023400f807509a238ac2e581150fc901ae046801f0c0e1f9407c810500ea13440358e2b022a172a082c0f90c0e2f3c0828c93103643b42379068820b03e45e786df003e) (ReplayFast.packedGroup 6 0x34410b864b158903464128977137a034410241ed904a2b0c0f68825157e209427082091cae18f407e821789c2171c562894b06ca1fbc3fe870b114a2fb4370867d0cfe0f840df85071b12156c17d87e884131f2456341ed904a07b456342058e261c540ee88bd114a1fbc1b2828d1cae3e7c32086610f8609741b1902283db20943f7828d0f9218fc0fc88fc83d72bc47b7826683bb077451281e7940220940f041e39442208c0f0c01f145907764178a0083b700cc59e41d3801634ca0e7cb8f168e3a8c2df41c98cfa487c39e41478b9e051c3018cc6836f02f429341a18026196c0db4191a0b2080c027417d94922b2c54e8d7b160105363728bd481f72e3c3df40d5818a1efa05cc4ed19ae03ea058c3f902dd028e0bc8244812f0324051403f8ca63c9a01ac2eb123100ce53680b915ca049c59c801b167e06442b0858716561afc0588c17154604b40f78a4f007605341858c0f09da00d442a87e515a21434590863f01aa023420680970066389486882c50b862464490810701f6252c44b803f04220f0c3fe40d589ae0352058c0b915ca29b40938b390322158459586bf00362cfc5448bdf0dc22c840e681a1160e105c0588a4f00f22a8c7128ad1123222945f340b1967215845958b07082e37445ef86e1164218fc0e6801b167e1afc516899f13d200ec2b2831715a20dac0d283e1199a2c540d482b3051e02c448c817c8353105c45488a5171205f6100817c834b1afc61e8efe834329b45448127167206445ef86e11642073400d8b3f0ac22cac2c380b915ca13b43f282fb0342293c503803b07c2055477f81ef122a2a8c45689cb093e041c2d08cac834306442768127167215845958bdf0dc22c8431f8a6d039a02e457286bf0b0e006c59f807915a22a8c1b582eb24e6224448c82e9087a38920c8c127167206445e181a1151201446bb81271672006c82c8b2b032202e4536885516420d0c2d681cd0c7e3bfc48580791546446c0d241a195ee049c59c801b167e014458a85c71aee4164595819101722b945368a2d133e27a460b8aa3034231d442a8c67149e2b445908343007615ac31f8cd1032a160c3898f2a8343049c59c8191182e2bdc00d8b3f00a22c542e38d7701722b945368b2b0d7e2c1c8c2814d082e293c64386e1068634fc712419195ee049c59c801b167e02e45728a6d0ab615ec2ca8b070446293c0c88b2b00a2374435f814d162a171c0d08a8913460c9c3708a1b16420d0c0df863f17e9068659c801b167e171c20b86bf007628b44f48fb315a223945f68e05177605f43d98200832329b405c8ae50b2a293c01d857b04462c1c2ad8af7024e2ce436d80a115120a0c05a83170c961664122817907c2070c06f8aa303f60b8c0eb87be82e302f42924153995a0a9470d80d3045206dc11581a0829b2a8c5838565029a1ec40a7c7b50f3d05365838aa301be105c0f78dc71f9e23ec3d988b90299049e5998127164214d40f141278efe2ccc05c8ae514da1b44020899f13d2053c59f833f08a641340838ad106b62a2414081cd062226cc45488a3114a2dfc6138b5b1176232470982e7041a293c03c859500222a8c7698dd5160e34040f381eb078e035c0708191024e20d442081671106227c1c081710462054c10b8336829f1dfc07e40d58bc23e9a067c29f027a08a44b08b7c817302e454490010dce2ccc826913e817340043738b331eb600642c88a6d05622b4418881e1038a0cfc08380cf035202e2067c01916563d6c80086e703c22ccc5908a6d15a20cfc083836f0e1620042f48591038a0ac403c80210fca073c6e880cf0f721eec32d865901aa098c078814f014906de3818707098611fa0d4c023003e2ccc54481b703521b941ff80051ac506de00f8e5320b203a419841a9803e2c845958a6d15a22ccc0f085e301d215240838dd10c220702067c023019e221c03a41a18ee606da067c023003e44fc80082fb0dbe1b9435580230b22007c77581071ca602e44df8c4b019e04c44f48a2d16662b445368b2b15122c540d08b211aee2bdc0e78a4f08a60a04665835d057625740e688011152240438787110b8626545bf8c2704823bfc106870707ce07a423585a28263008c80086e50dbe041c00f8e53019e0bec05c89bf039204c2067cb0f16362a0c0d480ce83931f2441581f9158a295c539863f039a0a3417240b9a236344c0e781b303920d6c1ae80b8839f35dc70041c9836620ac2198ac514ae2b1c31f85fa838b24c402841b786a20e7c1ce8008834b0a2c43741a1820e0a4c21f8d96831f3ca48dd88f282f31a040d68e80829b2c1c5518dd525c102762c387e50bc61514857809d0041050e4868bed1dce19a20a0c66f0a4d04ce152843b09de32b478d82ed029201542df8e7700123cec6c1413192f22b1a08ec57b09ee3ffc2aa86092255045636b8e6680cf194c6ef8d2700ce11f421584711d95043636983230fb9028e05181db1806149c16583f91a4d028e16680a305a103f63fb807481f31f5444390d681a30ac440683050f9a2a3452b80cd0f4e1b6c75f8c0f01a103ce32782ae81471eec1578d268133213409c408f90662a0a024c4ed011e3ffc304801f009200442bd8f6d1e9640bc31d8e5d0961023e2bd8c0f09da004400f8097011e098c81780491ad63db204bc4ed0af63d9a047cc0f011e))) (q (ReplayFast.packedGroup 6 0xb4271854102bf17d40f640f9806200bc35587cf024e2744626891f11a203e44d8800313c200b400f89e910462794826803902bd049e00189e10dca270437089dd0d561f3c017802d0062007c09387450d1e247c4688141138a09e40af40f98d561f3c017803113a23134490889701f1057e4e684e30bea15020a0c52d0aba2fe207cc9d10d5600bc01580bf935a3b744de40038d561f3c343802f005a00c43ea80bf139a138c0a085630abe27044e2800313a2313448f88d10a8217c40e987d50d0e1baa001c1410abe27142b189c1000626c437180f902bd050600189b10d0e1f5405f89cd09c61aac3e781b1063226b2001c0030d0e1f5405f89cd09c61aac3e7802f005a00c42b1855f138227140a089d1189a247c46885410be21bac0e9c3f3037505062af89c50ace26a42b189c10ab61b8c1ff80f90281000e34387d5017e273427186ab005e00b40188fcf0c7e27644e88003037708c44f2415f8d0e1f5405f89cd09c61aac3e789ad0de20c641ff81b10ab6159c4d482ab02be1a0c3dc86510c9e06da0d8c7dd19fe3d220a0c0c90a4e050429587bd0d06251482f40f98cee03e20afcc3b13b1043e14a912281db1b7465782691839026665883b104ee057a03ec33113ce1fd45894063a30e2b542b48ae680c319346ed405f961e006c588404d93862c12023c62f1c8101162f58db30ec20262021c9f10362289402188291401010e0d88a25021e27d45008a2d01da28840ee8a2900be018402280630086011c0268e0b0d7a1cc47a789f913fa01f461c8dbc821f06c4512810f140106c600f8a2d03ce28a400d8a2110562802040c0b50ad6328a03ec05f00c201140318043008e0134705808100fa0bfc672404d80c6018402f804700860114026885a827b0fc4290410f905e28a44198c6d1441013602681dd145103d63a98702809b013451080ed940220cc41581e11449013602680bd8ca61d4c38c87030f36278c1328286809b013405e80ed144a413450083db00f23f844fa40ed8362013205eca29009a02f436d81e2809b013451286db14422804049c01f105600ca041c241132901fe2c38526809b0134355808100fa024c49f8c2711ae277c108807f03ca27e40ef86dd010628142b1856f141a289c4f640938d561f740e98a210dba28142b18569141a28244309099027901fe02686ab010201f44ef821103ca01fc04987dd127e235c0ef80838d56194c03e80830ea61b743548f091409024e0498b71046e07da049c55b0f7a349c0498a0d0ac6157c5028a0907e2149a049c65301d901fe040807d0d5608440f28ec5009a277c022804700be01840318043142a194c04987bd1a4e01fc2ad80f5141a03b621586a90aa213cc2aa407f814e1aac03e807f0fba24e44a0890d17da21ec08789ed019228240dd870b0cc6143c28585c309c20b845084093814e1aac76281bf010201f410881e5009a277c1698045008e017c030806300862854329807f01260b1407687dd127225044868bed10f6043c4f680c9141206ec331850b09ba1efa0fbca050dba077e51081d390662802076c65301ea28340ef8b7119ba08dc84b8bf1037a28140768224827b28b44108a2881271aac76281bf010201f410881e5009a277c022804700be01840318043142a194c164813d03a603d450681df012603244f6856f140a2f747bc8d16812703d450687d50ca628240498569022628142c080ed238633720e9c0a70d5601f403f87dd127225044868bed10f6043c4f680c9141206ee5008441140a1b744198a20827b029c355807d00fe1c2c331813d0fba24e449f894117da235c43d8f7d021e1b744f68a2101921c345048a291bd6143a09ec7d50ca603d450681df027a28240498569140a10940768bbd0d5104f607a8653212e1efa07ac5670abe282406489ec809b013436c8a050daa1b5c51286ab01ea27d418c81bb140a2884512855b0ac608dc50685510c0e209c51640f5809a1b5c51286d9140a1b54355813d0376156c07a85690ac608dc5048a0d019224242a88a290c0e28b44128a0083772894040807d01061f7449f8c2711ae0844762844b03ca06fc1f0836900a6094a09ec6d7017b06c4512404d8db2010450286d7144a1aac32986970d36013405e89f5081a04f40d8c31f1401013634d8697081a1b640208a050dae28943558653017a27d40d8804d081a01f40418d27053a10ac4fc8a0d061a158c11c41b1944a0a840fb40bd881a289432983190492156c2b4856f0ac608dc50489ed141a1efc21581df017a06ec0d881d2817b02f476481b70a4a24d47ef41f78d5607dc4fa8319049208dc3df424980fa020c11cc44917c21f720fbc6ab00fa020c0ec81f7046e112446b893f0fba0bec191830d1e3e2d244f689f9019234cc64442378ad2158c84b8a08809b1efc66e83d7085e12fc4d2804c827b01f40419045053e47f409e8cdd141228342af889517c2112211acb130bba2c12119c65908fa0b8488b91908463085c4f042198c7e2bea10bc82f1379081632687550e05045e124811681a303440f6c01f006505063dc814081a303f4068882503da105456241ed81a220942c388a514ae272c18b82ff1cca2a32068c0d1104a2afc02888a506ca0a3407e8cf914260bec6698a3881a320944a587ef06ca1fdc0f681f9076e2b0c55f87fd01fa) (q (ReplayFast.packedGroup 6 0x1934002815284ab007c02fc03315861f5412a805f1625095600f8fe30065094676580c4849b01dc3b88c9884930c2c203423b9e0e3c4a11cc3bb149903de15380f6846f0a7c1148496812f163c1958096846313b479b406d80da149204bc0c9012e3c7c0694219874e11520e7c6831e721a120b6c0c702d904660a481ce822704640898526842f00b490e886e84232d0c53492e3153d07de1f0910c83cf253457e41e384322bf202fc82b00bd07860af812681bf1afc06f41d187da2edc332823b03a106a64158ac481bf105c0f780df0aca0c2c6e38fcf11f61ecc80e410f94ce208c53540038006043a021c043000606a20eec0430641064e00180430325074602181d0804f000c021802683a7010c81441c58006139a0bbc043000605da0cbc003032d009602180030049070e021800309c9001e0018043000d06ee0018eda8003000c000419b800620e20c1c003008639e20afc0031069052e0018043169d0196021800300c90506021883a824f010c42c40178b9e005a092c14b1d1e298207ccd49092a0682017c02f164d03de17a80f705e103ae4148b3280c3018429040bf8eaa3d1c0cd85ae80c3127c202402f956e2b345348e7b153d00b67138ab68057060c2aa4003937a00ac0dd802b13c200bc4da8309000600f40168061116a309c00185e3135a00ac4f0802f136a0c2485780bf13723c141bb880713ba26c43678f54817f000c2f18801116222944d6802b13c220cc4ee8c6d0e5226c44d989d080c323fc4e789b113720ddc85740318b122da42f190af1222148465d8cc5070100be01789e9005602fc4f04003800627a401581c513c100be015882913c1000e01789c90006275443089d8805f271401589e101d626d4030852d0056278401e855f17f223ec45c800313aa00bc01682dd00620e1c44640eb805627844de80bf90661cc44ee40318a5a00ac4f0803d0abe2fe447d88b9005e00b416e8387103500ae01589c1000600644ea402b8056007c09389e8805700ac00189d50ac22772015c0bf139200ac01889c50aba03ac4e883ed003e27a43e5814111ee235c22386cb135903ae07c89a9017e000c07589d481f3000c4ea80f905f6166407c89d1024a26c418b89ac824b27141f680f905f602fc4e4855d09be000c4ea802b0062049207cc0f91379049667c89dd0d86111c46a88d318fa3d246e387a5028626d207cc0bf139227142ae84df0006275409289d10dae057c4d88bad13ba26b41e288f71e921f2c07c415f89be000c4ea802b005a02d408581c310f221dc1f088a518fa32947a481bf0f5233aa092c0bf139227142ae84df005600b41f681c3016a26c44d689c507da02fc4e4855d00062754017802b00621b2c22388db112e2ddc05089dc817f000c4ea802f005600c405f89d11d7e270409289a9137a26b4365831d02be27142b583ed088e236c44b8b77178a27720afc00313aa3afc05f8575178601220a6c56b016a0072092c9bd18ea26c400189d5019a26d417e828b1d7e270405f89d1005e00ac01689ad0d963d540e68891120a22943e689b3006631fc08340bf8006165c4ea400382be000c3e480f8800702fc0f180031392057c05f814d13821afc4d640bf800627240af8687005e00c405f863d0c7e27644e8800503a61a3c3a1812513d21d146da89dc824b206440b911f0c3102fe017802b24a6248444b81d313a202fc0af89b124a6074c4e88919121a248400189c90d0e26b409289b5064e305c0f08c190afe06fc4e28bb71381049600189c902be31d44d488b9112e00bc015802d061604920e9c9211172225c00189c902be1a1c017802b005a074c4d889ad03ba083c0df81e1136a049616d82dd0526041c4de8b770726277409289e883c331d41938c191435077600189c902be31d44d489ad063a26f20e9c9211172247c43d81d3138a07744da88ff05fe26b20eec15f000627240a689c1005600b476689a9135a02d42b5924883a7225c0af8003139200bc0158c0f18321b8417d89dd135a2ddc4de415f93c207144f4815f0462279429f89d882bf07744ee4061861a26b2001c061000603e600f89e880c327840af86bd1359000e0af89d90006278435a86bb0d5e27744e089d1104201844f24003806200bc07c89cd09c61f3c01685f50a8223dc5c489d90006079c348863f03a607844e841e781f227640af80030d0e1d0c3a289dd03be078e4e886b31359077e326800520a21e6426988570e01074e41289bc82bf03e44e684e300061f3c343802f005600b401881d313c2057c2a088f711ae2e24626868d0d1e274431e874313b2001433e83e1003e27a43a289dd0f32133426c84451381074e07c89cd09c6000c3e7852d03be27142af8bf91dc623cc31f8bed13b227440e981e18de627920e9c55f105a171c4ee81d31a31077e0ef89e91042209c4f289dd0bc602244ec41df81f2273427187cf0d0e00bc10b89e5110e178c0ee89dd18da1cc43948f4f011226d45a189bd137214bc6ca839083bb20cc4de41d387c23c8a07cc0f913c201a44f481c5905226f207cc0030d0e03e20d8c0510b0e0712093c82b137903e65ef805080071f3c01780310d56000c4f0812713a218fc6268919123e243446880f913ba1b9c4e08141138a06c44e689fb199906c600189e1006200bc35587cf024e2744626891f11a2) (ReplayFast.packedGroup 6 0x6c00c85910fc21b940128c7b00f200540d4801b003e00cc0d9804d0fca0bec0e68093151a2b1c0f7828b1b8a246456488a51a3a114a026c01f1aba00ca012c007003601340128b2c809b009400f9127006500962c88025216a1f9400c81b1003e00cc19f80210261009600f85910fca00cc00d832d209a450a003c007004601d200bc3ef0b8a3462003c00718f60132003c007150e013400b8b1f00823ccc0338ecd160a2b8c0278af50aba001c0268329003e009402f80170a6e2cfc2ca80550fd21b6c6c24067802e2c7c5718a6b0d960104003804d0652013c57a801f004a017c2708537167e266c59b859500ce0334582855d00aa1b143348e130396190c05b8bf706222b3a02ac4e1121601544894067809a005c00386ed1ca901360278af5003e009402f84e1002e081c571804f15ea29342b5801f004a017c2708007002e14dc58f899b064e019c0ea8b37194229ac01d804d037e2b3c11c831d032a22444868bed02863b04709850b0c860774055815e809b001c14e806714d6005c0ea8ca1003e013c571802500be2cdc1938af5149a15ac270853703222cfc685916921d63f9c053816724d207f4615850b04da0e1c47288eb081a2fa446b844d1d4e2c1402687cb0f06204a033c01f004a017c59f8ae3009e2bd4526856b1652001c00b8b1f0d620c9c29b84e10c7e050c479808511862c1202acc7d17f633ec094850a804b2cc400b8b1f15c6007c0278a6b0d9600947998203020e2a1c146805115ea14dc0c88b3f0ca62b3c8cb831106ba26cc48788a9117e2dfc19c882b1b96085459b870b01e90096027805100ce013c0288007053a00942a78b310ca603ea012c01f0082001c193829d009e014410185951662194c07d81fb05e204ac04c4007804a1654003402594d600945508017009e2bd429b8ae3163e1b2c02a8acf166201d436d848703ca005c58f81cd05fe0a2c00f8b3f124a22c445a890d184e372c598820d0e1609ec12e406780ce2cc202ac055000d00960038aa1002e013c57a8537003e064458f8b3f1652014402f84e114d6009402acc79150d00960f7863f0f9a0bfc1ca8024800f2a8400b804f15ea14dc5718b1f003e29342b58acf045e0c1c0408b2900a218fc358805f09c2015414b8a6b007607bc0aa80b3032a001c2e2850719a223ac2468d28816732a420888d3177640aa02ac017009e2bd429b8ae30ad6032c00f805100be138458f8b290d6218fc1838b3f0f9a06444cd805511fa36ec43780b3116217144858925049207c40e840cb803e2cfc3e6804f15ea02d414580548103020454380a100e902e60dd814a81032a845268ae3009e2bd400b8b1f142e29aa02ac01f009e064457a8017163e2ca4028863f00be13847b9404f809e42ac03a404f802e2b8c065804f0aea015405187e50fc22a8453580df01020a4c55c80b91661037e02a8aa101462ca40f7804f149a0c2c57180cb0476005c58f863f003e2cfc56789250bc222d40468b89081a40aa065c0551542005c58f80a3165218fc00f9171009e29345828a6b029e037a02ac017163e028c594863f003e45c403a877f009e293459f899b00aa25440118a871e662b8c64f8a6b0076032c582923f0aca06941f083e507d6333402f804d09c6070c6978e6f11a60a3c148874f0892066c09140cb80ea29ac00b8b1f0146008c56789511e662a1c2c3804f165213b450383e1093e3bfc2d08915115a26cc6568ab880ab150c7239057054a04cc0a384ef0876300483e87571e36263411081490e0a015423d80088147158403a4097838a049a01ac63f006a322a027ce61009e087c2c7801f010204b4195841281032b3c5358aa1165207bc00f8b3f0f9a005c58f8a87227e283c373845d15c5013e10f86db00e9005e02780751eb62b8c13e8b0515ea157400b864b0dae2b3c0508a13150e293404b8a6b048a05e41f08c2d11de21f41e08080812f005c2cc82fb142629340508a8715ea192c36b8acf04fa2c147ad80970406041c1ae828d1f7a0f840514097802e284c0508f5b15c609f45828af50aba007c0c8864b0dae2cfc3e5805f019609140fd81790f160f841e68c2d1cd223943a18be91bb1005e598801f002e08bc5948b3f04fa2c143e58f5b15c6013c57a819100a2157402f80970109005e00b804f882a01d200bcb31003e2cfc00b9197009e3d6c13e8b29247e2c143e58ae315ea01442ae805f046a025e47a913f12ae1b840ef87431bb1005e13e8b051eb62b8c00b81190aba159457a8a4d012e054a08cc27d003e005c59f8f5b165248fc11a88f3227e2fb403c86e1082a268c0fb8c2c802f0144666801709de0fe40999115023109f66da807484db15ac5f7850a82a7054c59841b580d2194c3b286a30d42108c20f837104da06d213cc40d189d08b639586e883c3002c2bb4037972a192c36b8036816f02bc05b81e083eb24e449b8b6716b6074a0c0c7bd0f7240f420b8743189a1c0c0f2822c824f0fac09340c98bc6059c127805d1c62127431881810942148427890d90c6206040b3805d0192046c1c086c10cd607d47174277957a20a457242758eaa2062138c7b90a4909a616d8533189903b636e875b01da404a132c327014225448ba42618c7e0bfc2fd425d8db61d4c3cd425b8066150c82c833f1c9d08ee7b6823b1b4107b641281ec82a7)))) (q (q (ReplayFast.packedGroup 6 0x183c7c88475203502662778f19000a173c2df847d0072024e2c39038800b007c00280008073034c2c78170800b00cc41280050b0e1fdc60b8a730146002a002c039000a001a042c107156d02064cc804e80f3196c4fb406d853e3362033cde10a3e061c0ae800e80ab09545888ac3106609545888ac3161e20bc4148b1300aa2c52027c0d3027a013a030c4d901d9017e28b866b0136206c3b8884c80ab14fc586405199da01441ff86170b0a417c295405187fe185c36c8ca500a2122481083af0f7a192c62a851300be015403080c723b230ec10c867a80c31b643258c5507fe185c652805109124084289805f0a2a034c5118167100a44843b2913e80bf0ffc39c878f018e1a9a02ac3d31eb61b64028851309da13c406982530db20ffc65286170912192c62a81b5049a44840e48a23198211a408d884d10d101461ff80d303b23292027c0d30a4214941fd80c100b90136069806c80772a6c01d8a52808720bc546403b80762a5c02187550c9a1c5c38188170c4a374a021c03b152e00d454f8a9d00861c7c65f4043953a00d454f8887197d00ee01a8a9f0f8a15c42c2803b0b1228d201dca8f15261dfc01a8a9f0d9201a454a855b007a043449f893711ae2e2463e80dd007617c42f98d7d153218fc20b8201032500ee034883f152600d454f803d18be14e475b80451afa10340c684ab061d00e63fb8000806b2a34000801f1ae9009674d92a0803b07cc1c782d6803715e421286dd186a0ff466e80f10aa900560f680008017007c0198f2f002a007c01981ed158e25dc00285870efe10540118ac50fca399452b8abd03720bec01d801b003a2b242c387e505f6073431f80790046105400f80330f921fac15889b70016095408380d1051a272c44889191146083c2d48751117621bc0f4818318d5007601d863f0f9225dc27684ef01a62b0412a85f5082e159402185dd0386272c56488f71216041c1148b890301006e0118abd14ae161c732803b0fca0bec20a8ac50c7e1dfc00f80330f920e1c00d84dd09da13bc0698ac104aa17d40218e6f13961d0c5648b5d020d006e00d8023157a295c2c38e6500761f9417d8415158a073431f877f003e00cc3e482b106da1c54005810701a20e5c1cc88911232084c2d481968037008c52b85870fca0bec20a8ac505622eac48a88ad1396041c0058ac8802b007c01981ed158e1f2400285870fd62a3452b80fd082a008c56281b90c7e09843fd842101de204426e803480170a9470d800b00f2161c65680610bc2179482f85a1131a08842938f0f06b20d5c1cf82470eae0f72005c5cf199a09ac277813323e1001600f803325ae000e00f8033104a2b2400d800518f600748dc8003003e00cc41280150412140400582550b8e1fdc7978abd1b522b1c82885f5082e0f840c7401d8006007c019857b10aa3cba002c003003e00cc00286e11e5d00160018015000a140400d864d1c450056280801b0006002c00f8033104a1fdc2cc8bdb05f6156c2ca857b002a146c36b864d065a09141528cd903f6075a00ac01f006602847974003802a31ec00f8033104a208c00d87f70a0206447978abd12ee2b1452b8a39009a02841f686cb0076014456381f9076e1f2431f8bf519a226743fc81bf0e26235413284a919522a3400188e0802b007c01988251046006c3fb850103220054027805103720954270801d01fe29cc55e8ac514ae2b1c7fa863f039a1f245608bb7121621bc1458eb5023d007600f8033104a29cc00f803300361fdc4118015009e1404028825509c21214412801d15b2464c5218a61016a00ec18b858d1c6a2394477810718fa21f4042810b127a32dc06b8465007215542a98fa5020618143ab83b90011007655e8a390a02014412a84e100490056541801514922b7c58d810f050a02d42b581cd062e1ed474c801c809f33e400f8033104a006c2808f2f14e62af45628a570db6121c0e686cb03ca013c1948dad14721ed450f404f94260cb2026ca390ad62af201cc7b91d55008600486050b95006e00f80231e5e00ca00ccdb31b62186409c400b80a2192c101800b03c244ec08a40018072024c000800700362a0c008d04d1659000602681070072001c00c801f0066006c008865f0552095404980bb15be09cc133831313260d74146838d0fe62bc40f5804f09c202d42b588a311563e645f488bb17f645cc19c850b026a04dc2ce81ab07c6204c0cd800104be052c3a78648802300e400f8033105600e4026810706ba0a3400380190022006c58d826715be0c4c0108af103d622a45bf814d14cd013e57881eb09c23092026c039000e007c019801b067e116201cc00700720cfc5644039800e00640838011157a28e402682a90072364c4668ac50b9a2afc1ad8a73016a0a341ed8a57056a2fac0a6404d809a4134564404d80222af45648a731472114c6e0802119fa07e455f8ac5004b327452b4011803e00cc00d859518f6004403c80150fca375417d804d004a015402f825b009e25dc5468a5714e62b0414581cd09c617d45648453067e0d6c0838ed31b12228c5f48b5b10de204c214874d0e96038c07080b880ab165463d801b0ba600e41c288cd100237044ad819f0c6a18ec2ff84da809f006c0498014809b007c00d8015006614d48934025803e006c00a81a90065006600f8033000e) (q (ReplayFast.packedGroup 6 0x4019401f808a000400f8755017e11dc01480338f8e2c9a013c6410c86009a014c0690ca635f40c6884d188209bc1b485c107aa0dc200fc0010eaa369405f90d3001201a402a8687005231c429f8015003e00be5818b1d09c618fc017401f805231c429f801f0b3e2ae200fc7550a7e369484e8755001202fc1c3853f1b4a01a402a84e300020054869801f052600cc562863f11fa22c42048035880e295a019c015061220bc58f802d8c7e13e4535402b800205cc31f802b126e35c40168b0301b2292a015c0010d0e434c5ad8c7d10de085c7fc892705260b546b68aa680531d54207401f80862a82004c64d0eaa1c5c380801f00d2374c269885704ea222400483a52555007e38b8204802b0054425806921590056000801500aa1fb482c801f16761d5489c82ee803f007c011c00121ad007e00a807d0bd6416200ac00100d2410a005c001165d001e3dc81050ab20f6434e8430800b01a402a40038c7e055a000c005020e007c00087f70006005403a8abf0ac21054011858700162b1c5628a57157a1f94539863f05f60cac19380351da60a4c2038969116a08ec5c485e1205610340464005802a2b240008003000a007c96b8032800b014400280d30a3e13bc6f0815d001e05ec0598067240500160038051000a3c64014802b02de035404a81450ca61ccc01b809d20be418c01c40379e3200ac014809500de0352015c02900a2386c32c834f006e1c1c1e7802b07363c32015c0291c360d3c32c80370e0e0f3c14f85870056149a01bc0510052386c1a780370736026201bce1b053e00a401b85290a42056c27d403787ea0fe404c80070052015c09d875701d21d02014c00700a200140278e1b053e00a437c8355049e012c3ff803707ea0fe402e874102ce1e3429289f30fc500de294852102ce13ea014c051000e013c70d8029006e01fc1fa803f00b900de0288007009e00a470d829f0057029c4788e1b0056001c3a1823300aa027400f9059000a375401980010b1e0a7c01b88a317d2376403980751786002a01bc29f000a00d401b91bd006e007c0198001053e001401a808722a100de000829f0512001401a8a73001600dc52b8ac505fe34e2014c051000e013c02c804102ce05a40b08355044e00a41f8851d00920024048875917bd012626484bd0c6501062c3833c8057001c028800509da3c640158041027e013a020c4ed0aea35e402b805907e20fe41e691c5011900ae02084ed1e32001c028802b00ba0294024804d009f031437e80d4809b00ac02e83f520be3db2024c0951c3619642398c22805701042768f190aea0144110802b0a42368403c803f8f7603141e79116805701442768575008200ac002803f1f621eec0629117057e0f542aa811d02261f9201fc05109da15d4020802b06f20dcc78c8007000a0d1c70d8cd9007e05143998038805708841a883550f76031488b8b6107aa00aa020c4ed1e3215d400380510dea1be437b9025092e03541aa8041131a30ec0268251083a0122026c3f10091010602b839b0485001e036804d018a1eec0288b5d0442034c0038701169a11cc02e80298b0e35e2003c04d018a001c1e6805116ba034c04d84b2800f01b4113804f00521bec026834f068a031414f87bb00a22d7411080051d960fc41fa805d01d2001c049851902ca40e40ff80410d52069c0c5881f00f600ca049c093033205b203dc8250169013e027806d009a0a7c0288b5d0442034c0028587219640e2027c0e900da1bec02680c5053e001403a87bb16ae05a40638161009e3b2c28e9038809f131425c80a2809b01445ae806d0442034c70d849719b201ec1a9809b0b0e0134290804f0b4202743b9409b80da088482f407b80da088482f805116ba125c70d809500df161c138406d80a22d74036806f00f3386c04a835880df01e4036805116ba034c3dd829f018a1c241e785210b1e23c4787806e80f301b4028839b00f601e404cc95b013501e65ae82570e063e4484487bb0cb202547c4406d80f201b403dc4a3092a1c12036c05100f20e6c036407980a22d7406985250a52162c05889aa80db01445ae80d300ba01b406a8efd0f1201ec03f406d80a201748318b5d000a1eec32c86530c9a218c00f803880a303a40028051069a0d2c70d806d01a6052404a813f030a028403a898d0e0a01e423f8857092a14a203cc46d0982205a036c051069a3c64277834b1c36196c0c2800501420dc400f846c80a302640558f190cb608a45be80b300a206846a48079223e08ac2488c49001205fc051405181562df43ff806d233e05643b98099016608a432d8013000a007c236847f06e2068c050823f0146116c90b805109b502ce114804b01f102ae07480ab1c360d2432c80b30e121c1c11f80748167001c05580d300da0f3c23c80b30066161c6bc852711e2209403a85ed016b002c53940b3874a0e8c01440ab81d2007c00280d301aa194c0b7806d0073001c06985870016401481c802300723d840db40a58aea2e1a036c099035e001403687b901a608dc5be8f9106ea033c62480a102fe026c07c8d490922028e2c386328137263403a406d853e386c0028f1923fa01b429880a50312026c05080a304420d0419740a38c1e1c148388f9081431ccc105409b8dfe183c7c88495092614a204cc00500d2051c1d9809904de) (ReplayFast.packedGroup 6 0x29cc72886af0c7e2f4c14689390a06073452b4035800620a455f40278e32009a00dc55f0ad22c1c00d8ae4802f13842e490de800301cc00b80350e320004013c801004e026a000cc6d005e010c00f80651e9e02140008048806b002c00bc06700e6000c00b80cf18da01bc0268027006a2b4457b8b2b15122c842708f4f157601563fa81c114d9009e63687191e9e19345ec880100aa3704013899480ef1c1c052824b058d00d6039801700de01343f88c6d00f6019c0018829157e2b145468ac714e6138431f828b11fa22c47a78ed3006901be03980cf00cb1c643a986530e060156044808308a5013604d8099013a02fa00bc07301561c6463680171e9e19345ec88011b82265404d8241004f092c10d8707058e029200bc07318da01ec0018057002e2b4457b8b21160e2aec544807f0abe1f7449c88a51c65005e03980ab18da015c7f78ed300f6019c00188290ae600b44bb8abf158a2b0403e8a8d14e6005c965804c802f01cc38c87530ca61c0c10a8055002e1f7435586c70f32136401c401789be24e449b8bed114a22f447e8b5b18fa005c757833905460d8401340579e9e01ca02ac09b0111013600188290ae62afc5628ac100fa2a34563829309be31b435788fd00f6174201dc00315dd00c60a58065028207741f788e6805b1fcc198402b813a026c04c80548007033401580e901ca370402680050bc62da41c0816702c6000c2c28635010209c4305860d0026089405287330e11000e01580e501d20334026800916d20e040b1816702a2178c400870b0a2e3fbc03d910901ba023c002835b1b821f0401882b70076015c021801f010a00dc016802907121fd4001405780de328402b8fef00f6021c3ee890d114a24dc46282b316b6079c06489750c7e20cc4738401038e2af45528ac1012e02c2026c02b213201ca015c02b009a03342f190af16d2161406e80930a560ffc2a28121070213640b1863a809b03340398f4f09b203442f1858500ee02d4118863b018e0444857897d1b4e2f2422787a0805700ac1bd80cd0156178c8578b6901ba31a46e0838102c60adc2ad8589011a013403d800b0d9a029c3ee404d815642bc015837b019a2da41c081630bc631a406e83d3100204040268094814f24dc5ad8ac910660322046c5e318d203741e98801215e102c494864b09b618dc306884d022e310433b80f3049900ae00580cd0156023c728803d000a03740468d95014e1cc47a780c51fde14bc018806f010e23f426e84e300562b02043c8b11272148c5e981e6805702ac06e80a7018a00c47a7852f156603343988fef011a3944002810900760e240438ad915b62b54271802a810f3654043861315fd029e04680ab215e0d6c06e85e310022da4066808f1ca200542d580d50e76373402f854500de12743ee8fa7127224dc01d88a518fa0a2c15a8ac9014e20cc29484dd02e9023605590af06b603742f180cd011e394420583870bde2acc2d5828d0e620314018812500de1f7449c8937114a2d6c96a808c8157033c00540958e6a266404a4051956a2c045928a9d01961fd45e58b6703a500761df8b8b0039013606980130f7a1ee46e082b70b12144402686811c76014405940958a520fe433980c30f7d01de04a85890bc60fcc26c863b033e06744be80ab1a9a01dc26480b681a3178c2c280d0818b178c93d40318bc620042c480c50061037627685710c0e030206cc7f50661035601880d30f7a16242f1880116d20014066873b0b56373424e808b0c620674305884d001e31c45d040d189b23e9c31d81631009033e0758ac8819b0fdc39783ad0015032e89b8ab4818b031429540c982fa2ad2062c3d1128503069768552817f2004402824f00aa028c5cb92d08177086461040b981ce098c86c8634816f13643ce8247050d01e60b586d51d4a08b46f6405b89b235ca023cce9025e092c02d80470c9601e420183d11b3102d62768e82813f170c283404d835a013404f40b3a14a06f2056c0ad0815027e07b809f05e9011e36c864b008d023e059802f011e29ca059c009150102562c48095021102c6483926e804f1ec401340938126221a02fc3a100bd02ae2cd861c801f166c00740a58b3611fa02ac5b700a9028e2dd8054813b17f402a409b8ba6015204cc4f500a902562778054804f1ecc0134093819242ba048c31506cd023603d89ae8117179c718401d8fa20072035c18d00d5017e7a7805e807309dc01c4087887216f203fce3d03b501f63008042804b47040ed40018002009203dc001042101e600081ce80eb00042ec4073800243e2037c00102e501b6000808a80d3000490e4067800244ba02cc0012291015e00090d280a30004847404f8002410a026c001066501260008a68808b00044cb404380022b32020c001153d00fe0008b3480730004570403780022c0a019c00115e500be0008a84805b0004525402980022c9a00fc001163900560008b4080130004004875500d2015405f8da521a614fc00a801f008a3074014802d159a2a945628a8d15820a4c31f86af09c623f445889191272102452b8bd303de09a2016c0010eaa002405f8da50a7e007c0228c1d00520054869806900aa00bc0198ab9160a2a8458f84e3061200b2019c82f005f00043aa8009017e369429f801f008a3074014801521a601a401780548053))) (q (q (ReplayFast.packedGroup 5 0xc00b855b001a00240078607184236947a680c1014233740bf808b08a6004c31a80a5132a012c8d3400f80fa0be42af90c4801b005c2ad802d0002003c01286071842369400684ab01823b641d58fcb19ba05fc2ab80130c7213642184025804e005a00cd0030001003e2ad8001000a000c7a7880f0c0e30846d2802b20ce03046388cdd097a38ac7758f95033e2654025800f0439005e01680110002394401e8005101a000c00b8009002a1f7449c893f17120cfc7f780d9005e30846d280a10e86006447e84dd09c201c4575827915d90066012863f00322c92017c0150fba24e448688c5126e31f45ad803d0446014449b8c7d127200f447e81e300322a5c58b83b5179607d200cc63f219d005e01680110002394401e80050006365401786071842369400680171fde14bc25583ab1db205fc57784e111fa24e43ee8c091771005e000802f18420e1c6d28607005a00440478e51007a0014001801918e2005425384c70fba24e449f8937121a2fb44528b8916b62314577801722322b245968a9b16322c8c04882d9077e00c406b80db0aae15f4523402f805a365400880011ca200f4406800304460eb47a78fef0a5e23f449c8f590fb900b6000840b047a11dc017855b005a181c6d2800d0d3e04141d5893b00d500b60178001005a157c8848afe805f0004884823d156600447f7840b08ee023c728802d005e181c6d2800d0d3e04141d5893b194201ac3ee857d12722294564835d0ef6291a017c001000a00b42709109047a14bc0088fef081611dc728803d075a1d6c5ff8da30be2018462081250fba24e449b88fd18fa2bfc4ff8e02805b0004884803a80574b0c5c240118022413400540218ab600040018c210fb602ec00683a900da134401040278006203a012cac510662c6a008d04d070631b4008401b8e3e20045ec816b0c9a1c0c3808241172e0172000c00300e6000400d804303b600cc0128719004e31b400f802f00ca01640148057010a00b401b802b09c200d2015c09b00ce00ac04e8099101615e40818fb9014500de636802f010a00b4014803709be00d60e08048804b002c00dc00100e6000c01e80cf0e3231b4013803516422b4457b8a89004a156c2af801b00ae2c1c5958abb00ce138402a4025819e00d40398027164201fc6368a89004a2b443ee8939114a015c7198aba806b01cc067802718da1c6401e8001000600d4026855b0ad200e402b8829158a2b1c5528a731ca201f431f86af051a295c0e6806709c202c469e40678136026404e80b9101500e603980cf017a1b7401c404d80e6033c01a802718da00f40378f4f005a20a45628ac7154a) (ReplayFast.packedGroup 4 0x40078003101e30846d284ab1db1006e008800d000233a46e0800f0ab6000c325840b008e307c02581630c6a0adc36c8116802b201c006400f801a00440008005100e33a46e080170016000400a80091592005400787310001003e000801500122a6c00a800f000200240088e51003624e43ee86bd14c9006e00a801d0036000400284e1001a31a42e18c5106b61ca401e8011011e22945f181bf100e036412c401d80223d3c7f7400f80020054004800e8037000400a80090075003e0078b22802b003c0088001011e394401e800d000a000c00d8abf158e2b2c270880719d21ad406c8aa506b61f74146893911fa2fb44528fa9159206fc00a401b802200040068005100e33a46e08833165a005e38f864d00362004097876b048201da00ac71f00a620041f0809e801f00343258ce9001e31a43948078801f000488483ac801b0004006800f0027145c005400f80020014001800d0066138400f8043008a0044047804100f60a2c007800922120cfc01f8015005201a404280d9003a18fc437887107120d7448588a3117e0ad46c48339170202bc77b817711320772007c00b001b000400880031ca2003439880ad002a004c3ee8021001d004e0008011011e003428b805f15660a340568d950a5e00f400280031b6e24e2006c001000a)) (q (ReplayFast.packedGroup 2 0x2cc4000c001000a0024005800d000200146288c6902d61ca4007855b0022000c7a789950032369c125805b00c6181c6108da5000e02a44b84005800200540098004802b00140008517000a003c0018021101d001600680110002001467480151b82005c0058015001a0044000800519d2370400b80150036) (ReplayFast.packedGroup 0 0x400280090006001c00240018002008a003c00900e90016000804e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h53 h58 h64 h84 h96 h112 h122 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z947 u84 84),(R Z3989 u96 96),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1736,(R u112 Z2411 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3462,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1181,(R Z4058 u53 53),Z1181,Z1181⟩,(R Z1901 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z529,Z3737,Z529,Z529⟩,⟨Z1378,Z4128,Z1378,Z1378⟩,Z2117,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3919,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1528 u96 96),Z2258,Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3265 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1039,Z4007,Z1039,Z1039⟩,Z1777,(R u112 Z2463 112)⟩,⟨⟨(R u65 Z411 65),Z3545,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 Z1251 121),Z4075,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1950 70),(R Z2641 u123 123)⟩,⟨⟨Z570,Z3792,Z570,Z570⟩,⟨Z1394,Z4152,Z1394,Z1394⟩,(R Z2164 u122 122),Z2785⟩,⟨⟨(R Z786 u96 96),Z3938,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1573,Z2299,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3325,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u70 Z1091 70),Z4023,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1817,(R u57 Z2496 57)⟩,⟨⟨Z454,Z3596,Z454,Z454⟩,⟨Z1298,(R Z4092 u96 96),Z1298,Z1298⟩,(R u71 Z1999 71),Z2658⟩,⟨⟨Z613,Z3863,Z613,Z613⟩,Z1456,Z2196,Z2805⟩,⟨⟨Z847,Z3955,Z847,Z847⟩,(R u64 Z1597 64),(R Z2328 u125 125),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1127 7),(R Z4041 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,Z2548⟩,⟨⟨Z490,Z3691,Z490,Z490⟩,⟨Z1349,Z4110,Z1349,Z1349⟩,(R u57 Z2070 57),Z2684⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,Z2227,Z2840⟩,⟨⟨(R Z895 u84 84),Z3973,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1693,(R u112 Z2366 112),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3209 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z955,Z3993,Z955,Z955⟩,Z1744,(R u112 Z2415 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1216,Z4062,Z1216,Z1216⟩,(R u6 Z1918 6),Z2615⟩,⟨⟨Z550,Z3774,Z550,Z550⟩,⟨Z1382,Z4133,Z1382,Z1382⟩,(R Z2140 u58 58),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3926,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1535,(R u112 Z2262 112),(R u64 Z2879 64)⟩⟩,⟨⟨⟨Z88,(R u64 Z3271 64),Z88,Z88⟩,⟨Z1048,Z4011,Z1048,Z1048⟩,Z1784,(R u112 Z2470 112)⟩,⟨⟨Z424,Z3568,Z424,Z424⟩,⟨(R u121 Z1258 121),Z4079,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1965 7),(R Z2646 u123 123)⟩,⟨⟨Z577,Z3833,Z577,Z577⟩,⟨Z1411,Z4156,Z1411,Z1411⟩,(R Z2168 u122 122),Z2790⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,Z2307,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3333,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1099 70),Z4028,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1824,(R Z2511 u53 53)⟩,⟨⟨Z463,Z3615,Z463,Z463⟩,⟨(R Z1317 u122 122),(R (R Z4097 u53 53) u96 96),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),Z2662⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,Z1465,Z2207,Z2813⟩,⟨⟨Z856,Z3959,Z856,Z856⟩,(R u1 Z1659 1),Z2336,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3386,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1144 71),(R Z4045 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1851,(R Z2565 u58 58)⟩,⟨⟨Z504,Z3710,Z504,Z504⟩,⟨Z1354,Z4114,Z1354,Z1354⟩,(R u57 Z2081 57),Z2694⟩,⟨⟨(R u70 Z677 70),(R Z3906 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1493,Z2237,Z2845⟩,⟨⟨Z902,Z3977,Z902,Z902⟩,Z1704,(R u112 Z2371 112),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3220 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z3997,Z976,Z976⟩,Z1749,Z2420⟩,⟨⟨Z391,Z3509,Z391,Z391⟩,⟨(R u57 Z1226 57),Z4066,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2620⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,⟨Z1386,Z4137,Z1386,Z1386⟩,Z2145,Z2766⟩,⟨⟨Z739,(R Z3930 u53 53),Z739,Z739⟩,Z1540,(R u112 Z2266 112),Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3279 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,(R Z4015 u84 84),Z1057,Z1057⟩,Z1795,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z433,Z3574,Z433,Z433⟩,⟨Z1269,Z4084,Z1269,Z1269⟩,(R u7 Z1976 7),Z2650⟩,⟨⟨Z586,Z3840,Z586,Z586⟩,⟨(R (R Z1426 u84 84) u96 96),(R Z4160 u53 53),(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,Z2177,Z2794⟩,⟨⟨(R u65 Z826 65),Z3947,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1584 u96 96),Z2315,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3341,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,(R Z4032 u84 84),Z1105,Z1105⟩,Z1831,(R u121 Z2523 121)⟩,⟨⟨Z471,Z3627,Z471,Z471⟩,⟨(R Z1321 u122 122),(R Z4101 u96 96),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u112 Z2042 112),Z2666⟩,⟨⟨Z633,Z3880,Z633,Z633⟩,(R Z1476 u125 125),(R Z2217 u123 123),Z2824⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,(R u65 Z1675 65),(R u112 Z2357 112),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3410,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1152 71),Z4049,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2571⟩,⟨⟨Z516,Z3716,Z516,Z516⟩,⟨(R Z1370 u123 123),Z4119,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 Z2098 121),(R Z2698 u84 84)⟩,⟨⟨(R u7 Z691 7),Z3910,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1505,(R u112 Z2250 112),Z2850⟩,⟨⟨Z913,(R Z3981 u84 84),Z913,Z913⟩,Z1721,Z2382,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,Z1760,Z2425⟩,⟨⟨(R u65 Z403 65),Z3517,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u57 Z1234 57),Z4071,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨Z563,Z3786,Z563,Z563⟩,⟨Z1390,(R Z4148 u53 53),Z1390,Z1390⟩,Z2154,Z2781⟩,⟨⟨Z766,Z3934,Z766,Z766⟩,Z1550,Z2273,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1071 6),(R Z4019 u96 96),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z443,Z3579,Z443,Z443⟩,⟨(R Z1294 u58 58),Z4088,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),Z2654⟩,⟨⟨(R Z602 u5 5),Z3859,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1450,Z4164,Z1450,Z1450⟩,Z2191,Z2801⟩,⟨⟨(R u65 Z834 65),Z3951,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1590,Z2324,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1120 7),(R Z4036 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1839,(R u121 Z2531 121)⟩,⟨⟨Z478,Z3658,Z478,Z478⟩,⟨Z1345,Z4106,Z1345,Z1345⟩,(R u112 Z2054 112),Z2676⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),(R Z2222 u123 123),Z2836⟩,⟨⟨Z880,(R Z3969 u53 53),Z880,Z880⟩,(R u65 Z1682 65),Z2361,(R u64 Z3058 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3433,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1158,Z4053,Z1158,Z1158⟩,Z1890,Z2583⟩,⟨⟨Z524,Z3722,Z524,Z524⟩,⟨(R Z1374 u123 123),Z4123,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u121 Z2106 121),Z2730⟩,⟨⟨Z709,(R Z3914 u96 96),Z709,Z709⟩,Z1516,(R u112 Z2254 112),Z2856⟩,⟨⟨Z937,Z3985,Z937,Z937⟩,Z1727,Z2398,(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z948 u84 84),(R Z3990 u96 96),(R Z948 u84 84),(R Z948 u84 84)⟩,Z1741,(R u112 Z2412 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1187,Z4059,Z1187,Z1187⟩,(R Z1902 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z532,Z3749,Z532,Z532⟩,⟨Z1379,Z4129,Z1379,Z1379⟩,Z2126,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3920,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1531 u96 96),Z2259,(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3266 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1041,Z4008,Z1041,Z1041⟩,Z1778,(R u112 Z2465 112)⟩,⟨⟨(R u65 Z412 65),Z3563,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 Z1252 121),Z4076,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),(R Z2642 u123 123)⟩,⟨⟨Z573,Z3823,Z573,Z573⟩,⟨Z1395,(R Z4153 u53 53),Z1395,Z1395⟩,Z2165,Z2786⟩,⟨⟨Z792,Z3940,Z792,Z792⟩,Z1575,Z2301,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1820,(R u57 Z2497 57)⟩,⟨⟨Z457,Z3598,Z457,Z457⟩,⟨Z1306,(R Z4093 u96 96),Z1306,Z1306⟩,(R u71 Z2000 71),Z2659⟩,⟨⟨Z616,Z3864,Z616,Z616⟩,Z1457,Z2197,Z2806⟩,⟨⟨Z849,Z3956,Z849,Z849⟩,(R u64 Z1602 64),Z2329,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1129 7),(R Z4042 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,Z2560⟩,⟨⟨Z493,Z3696,Z493,Z493⟩,⟨Z1350,Z4111,Z1350,Z1350⟩,(R u57 Z2076 57),Z2685⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2231,Z2841⟩,⟨⟨(R Z897 u84 84),Z3974,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1695,(R u112 Z2367 112),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3210 u122 122) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z963,Z3994,Z963,Z963⟩,Z1745,(R u112 Z2416 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3493,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1220 57),Z4063,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1920 6),Z2616⟩,⟨⟨Z551,Z3775,Z551,Z551⟩,⟨Z1383,Z4134,Z1383,Z1383⟩,(R Z2141 u58 58),Z2753⟩,⟨⟨(R u71 Z730 71),Z3927,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,Z2263,Z2882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3273 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1051 u69 69),Z4012,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R u112 Z2472 112)⟩,⟨⟨Z425,Z3569,Z425,Z425⟩,⟨(R u121 Z1260 121),Z4080,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨Z578,Z3835,Z578,Z578⟩,⟨Z1417,Z4157,Z1417,Z1417⟩,(R Z2169 u122 122),Z2791⟩,⟨⟨(R u1 Z811 1),Z3944,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1581 u96 96),Z2309,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3335,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1825,(R u121 Z2516 121)⟩,⟨⟨Z466,Z3616,Z466,Z466⟩,⟨(R Z1318 u122 122),(R Z4098 u96 96),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,Z2663⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1466,Z2209,Z2814⟩,⟨⟨Z858,Z3960,Z858,Z858⟩,Z1661,Z2346,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),(R Z4046 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R Z2567 u58 58)⟩,⟨⟨Z506,Z3712,Z506,Z506⟩,⟨Z1356,Z4116,Z1356,Z1356⟩,(R u57 Z2083 57),(R Z2695 u84 84)⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1494,Z2238,Z2846⟩,⟨⟨Z903,Z3978,Z903,Z903⟩,Z1705,Z2372,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3237,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z3998,Z977,Z977⟩,Z1751,Z2421⟩,⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1229 57),Z4067,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),Z2621⟩,⟨⟨Z556,Z3782,Z556,Z556⟩,⟨Z1387,Z4138,Z1387,Z1387⟩,Z2147,Z2770⟩,⟨⟨Z745,Z3931,Z745,Z745⟩,Z1541,(R u112 Z2267 112),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3282 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1063 6),Z4016,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1796,(R u112 Z2483 112)⟩,⟨⟨Z434,Z3575,Z434,Z434⟩,⟨(R Z1291 u58 58),(R Z4085 u53 53),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1977 7),Z2651⟩,⟨⟨Z590,Z3841,Z590,Z590⟩,⟨(R (R Z1427 u84 84) u96 96),(R Z4161 u53 53),(R (R Z1427 u84 84) u96 96),(R (R Z1427 u84 84) u96 96)⟩,Z2179,Z2796⟩,⟨⟨(R u65 Z828 65),Z3948,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1585 u96 96),Z2317,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3351,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1110,(R Z4033 u84 84),Z1110,Z1110⟩,Z1833,(R u121 Z2525 121)⟩,⟨⟨Z472,Z3652,Z472,Z472⟩,⟨Z1322,Z4102,Z1322,Z1322⟩,(R u112 Z2045 112),Z2667⟩,⟨⟨(R u6 Z635 6),Z3881,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1477 u125 125),(R Z2219 u123 123),Z2833⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,(R u65 Z1676 65),(R u112 Z2358 112),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1153 71),(R Z4050 u96 96),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2573⟩,⟨⟨Z519,Z3718,Z519,Z519⟩,⟨(R Z1371 u123 123),Z4120,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u121 Z2100 121),(R Z2699 u84 84)⟩,⟨⟨(R u7 Z697 7),Z3911,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,Z2251,Z2853⟩,⟨⟨Z916,(R Z3982 u84 84),Z916,Z916⟩,Z1722,Z2393,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1034,Z4004,Z1034,Z1034⟩,Z1763,Z2427⟩,⟨⟨(R u65 Z405 65),Z3519,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1235 57),(R Z4072 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),Z2630⟩,⟨⟨Z564,Z3787,Z564,Z564⟩,⟨Z1391,Z4149,Z1391,Z1391⟩,Z2156,Z2782⟩,⟨⟨(R u112 Z769 112),Z3935,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1558,Z2276,(R Z2907 u128 128)⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨(R u6 Z1076 6),Z4020,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1802,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z450,Z3589,Z450,Z450⟩,⟨(R Z1295 u58 58),Z4089,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1993 71),Z2655⟩,⟨⟨Z609,Z3860,Z609,Z609⟩,⟨Z1451,Z4165,Z1451,Z1451⟩,Z2193,Z2802⟩,⟨⟨(R u65 Z835 65),Z3952,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u64 Z1591 64),(R Z2325 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1122 7),(R Z4037 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1841,(R u121 Z2532 121)⟩,⟨⟨Z480,Z3660,Z480,Z480⟩,⟨Z1346,Z4107,Z1346,Z1346⟩,Z2060,Z2678⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2223,Z2837⟩,⟨⟨Z889,(R Z3970 u53 53),Z889,Z889⟩,(R u65 Z1684 65),Z2362,(R u64 Z3059 64)⟩⟩,⟨⟨⟨Z315,Z3437,Z315,Z315⟩,⟨Z1163,Z4054,Z1163,Z1163⟩,Z1892,Z2586⟩,⟨⟨Z525,Z3724,Z525,Z525⟩,⟨Z1375,Z4125,Z1375,Z1375⟩,(R u121 Z2107 121),Z2736⟩,⟨⟨(R u71 Z714 71),Z3915,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,(R u112 Z2255 112),Z2857⟩,⟨⟨Z939,Z3986,Z939,Z939⟩,Z1730,Z2399,(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z949 u84 84),Z3991,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1742,(R u112 Z2413 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1193,Z4060,Z1193,Z1193⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨Z545,Z3756,Z545,Z545⟩,⟨Z1380,Z4130,Z1380,Z1380⟩,Z2132,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1533 u96 96),(R u112 Z2260 112),(R u64 Z2874 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3268 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1043,Z4009,Z1043,Z1043⟩,Z1780,(R u112 Z2466 112)⟩,⟨⟨Z417,Z3564,Z417,Z417⟩,⟨(R u121 Z1255 121),(R Z4077 u96 96),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1952,(R Z2644 u123 123)⟩,⟨⟨Z574,Z3827,Z574,Z574⟩,⟨Z1404,Z4154,Z1404,Z1404⟩,(R Z2166 u122 122),Z2787⟩,⟨⟨(R u1 Z798 1),Z3941,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1576,Z2303,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),Z4026,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1822,(R u57 Z2502 57)⟩,⟨⟨Z459,Z3610,Z459,Z459⟩,⟨Z1307,(R Z4095 u96 96),Z1307,Z1307⟩,(R u71 Z2002 71),Z2660⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,Z1459,Z2201,Z2811⟩,⟨⟨Z850,Z3957,Z850,Z850⟩,(R u64 Z1607 64),Z2334,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3384,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1139 71),(R (R Z4043 u53 53) u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1849,(R Z2562 u58 58)⟩,⟨⟨Z496,Z3707,Z496,Z496⟩,⟨Z1351,Z4112,Z1351,Z1351⟩,(R u57 Z2078 57),Z2687⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2232,Z2843⟩,⟨⟨Z898,Z3975,Z898,Z898⟩,Z1696,(R u112 Z2368 112),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z3995,Z973,Z973⟩,Z1746,(R u112 Z2418 112)⟩,⟨⟨Z368,Z3500,Z368,Z368⟩,⟨(R u57 Z1223 57),(R Z4064 u96 96),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),Z2618⟩,⟨⟨Z552,Z3776,Z552,Z552⟩,⟨Z1384,(R Z4135 u53 53),Z1384,Z1384⟩,(R Z2142 u58 58),Z2764⟩,⟨⟨(R u71 Z732 71),Z3928,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2264,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3275 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1053 u69 69),Z4013,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,(R u112 Z2474 112)⟩,⟨⟨Z428,Z3570,Z428,Z428⟩,⟨(R u121 Z1261 121),Z4081,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1968 7),Z2648⟩,⟨⟨Z579,Z3837,Z579,Z579⟩,⟨(R (R Z1422 u84 84) u96 96),(R Z4158 u53 53),(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩,Z2170,Z2792⟩,⟨⟨(R u65 Z821 65),(R Z3945 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1582 u96 96),Z2311,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3337,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1102 70),Z4030,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,(R u121 Z2519 121)⟩,⟨⟨Z468,Z3619,Z468,Z468⟩,⟨(R Z1319 u122 122),(R Z4099 u96 96),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,Z2664⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2211,Z2815⟩,⟨⟨Z860,Z3961,Z860,Z860⟩,(R u65 Z1670 65),(R Z2353 u48 48),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3403,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1148 71),(R Z4047 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1875 u5 5) u53 53),Z2568⟩,⟨⟨Z507,Z3713,Z507,Z507⟩,⟨Z1359,Z4117,Z1359,Z1359⟩,(R u121 Z2093 121),(R Z2696 u84 84)⟩,⟨⟨Z682,Z3908,Z682,Z682⟩,Z1497,Z2239,Z2847⟩,⟨⟨Z905,Z3979,Z905,Z905⟩,Z1707,Z2374,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3257,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,Z4001,Z1004,Z1004⟩,Z1752,Z2422⟩,⟨⟨(R u65 Z399 65),Z3512,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1231 57),Z4068,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1940 70),Z2623⟩,⟨⟨Z559,Z3783,Z559,Z559⟩,⟨Z1388,Z4139,Z1388,Z1388⟩,Z2150,Z2771⟩,⟨⟨Z751,Z3932,Z751,Z751⟩,Z1547,(R u112 Z2268 112),Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1067 6),Z4017,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1797,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z437,Z3577,Z437,Z437⟩,⟨(R Z1292 u58 58),Z4086,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1978 7),Z2652⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,⟨Z1428,Z4162,Z1428,Z1428⟩,Z2181,Z2797⟩,⟨⟨(R u65 Z830 65),Z3949,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1586,Z2320,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3352,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1116 7),(R Z4034 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1836,(R u121 Z2528 121)⟩,⟨⟨Z473,Z3653,Z473,Z473⟩,⟨Z1336,Z4103,Z1336,Z1336⟩,(R u112 Z2048 112),Z2674⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R Z2220 u123 123),Z2834⟩,⟨⟨Z876,Z3967,Z876,Z876⟩,(R u65 Z1679 65),(R u112 Z2359 112),Z3052⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1155 71),Z4051,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2579⟩,⟨⟨Z521,Z3719,Z521,Z521⟩,⟨(R Z1372 u123 123),Z4121,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u121 Z2102 121),Z2727⟩,⟨⟨(R u7 Z703 7),Z3912,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,Z2252,Z2854⟩,⟨⟨Z924,Z3983,Z924,Z924⟩,Z1724,Z2394,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3262 u123 123) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1035,(R Z4005 u53 53),Z1035,Z1035⟩,Z1774,Z2434⟩,⟨⟨(R u65 Z408 65),Z3521,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u121 Z1246 121),Z4073,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1947 70),Z2632⟩,⟨⟨Z565,Z3789,Z565,Z565⟩,⟨Z1392,Z4150,Z1392,Z1392⟩,Z2158,Z2783⟩,⟨⟨(R u112 Z772 112),Z3936,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1571,Z2280,(R Z2909 u128 128)⟩⟩,⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1803,Z2488⟩,⟨⟨Z451,Z3591,Z451,Z451⟩,⟨Z1296,(R Z4090 u96 96),Z1296,Z1296⟩,(R u71 Z1994 71),Z2656⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,⟨Z1453,Z4166,Z1453,Z1453⟩,Z2194,Z2803⟩,⟨⟨Z840,(R Z3953 u96 96),Z840,Z840⟩,Z1595,(R Z2326 u125 125),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1124 7),(R Z4038 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1842,Z2537⟩,⟨⟨Z481,Z3665,Z481,Z481⟩,⟨Z1347,(R Z4108 u53 53),Z1347,Z1347⟩,Z2064,Z2679⟩,⟨⟨(R u70 Z667 70),Z3898,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1482,Z2225,Z2838⟩,⟨⟨(R Z892 u84 84),Z3971,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u65 Z1685 65),Z2363,(R Z3076 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3439,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1168,Z4056,Z1168,Z1168⟩,Z1895,(R Z2588 u122 122)⟩,⟨⟨Z526,Z3733,Z526,Z526⟩,⟨Z1376,Z4126,Z1376,Z1376⟩,(R u121 Z2109 121),Z2739⟩,⟨⟨(R u71 Z717 71),Z3916,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,(R u112 Z2256 112),Z2858⟩,⟨⟨Z942,Z3987,Z942,Z942⟩,Z1731,(R u112 Z2409 112),(R Z3183 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3208 u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z3992,Z954,Z954⟩,Z1743,(R u112 Z2414 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3471,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1210 u84 84) u96 96),Z4061,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u6 Z1915 6),Z2594⟩,⟨⟨Z548,Z3763,Z548,Z548⟩,⟨Z1381,Z4131,Z1381,Z1381⟩,(R Z2138 u58 58),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3925,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R u112 Z2261 112),Z2875⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3269 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1045,Z4010,Z1045,Z1045⟩,Z1783,(R u112 Z2468 112)⟩,⟨⟨Z421,Z3566,Z421,Z421⟩,⟨(R u121 Z1257 121),Z4078,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1958,(R Z2645 u123 123)⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,⟨Z1405,Z4155,Z1405,Z1405⟩,(R Z2167 u122 122),Z2788⟩,⟨⟨(R u1 Z800 1),Z3942,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1578,Z2304,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),(R Z4027 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1823,(R u57 Z2503 57)⟩,⟨⟨Z460,Z3613,Z460,Z460⟩,⟨Z1309,(R Z4096 u96 96),Z1309,Z1309⟩,(R u71 Z2003 71),Z2661⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1460,Z2205,Z2812⟩,⟨⟨Z854,Z3958,Z854,Z854⟩,Z1608,Z2335,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3385,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1142 71),(R Z4044 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1850,(R Z2563 u58 58)⟩,⟨⟨Z503,Z3708,Z503,Z503⟩,⟨Z1353,Z4113,Z1353,Z1353⟩,(R u57 Z2080 57),Z2690⟩,⟨⟨(R u70 Z676 70),(R Z3905 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1492,Z2233,Z2844⟩,⟨⟨Z900,Z3976,Z900,Z900⟩,Z1701,(R u112 Z2369 112),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3219 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z3996,Z975,Z975⟩,Z1748,Z2419⟩,⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1225 57),Z4065,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),Z2619⟩,⟨⟨Z553,Z3778,Z553,Z553⟩,⟨Z1385,Z4136,Z1385,Z1385⟩,(R Z2143 u58 58),Z2765⟩,⟨⟨Z735,(R Z3929 u53 53),Z735,Z735⟩,Z1539,Z2265,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3277 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1054 u69 69),Z4014,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1794,(R u112 Z2479 112)⟩,⟨⟨Z431,Z3572,Z431,Z431⟩,⟨Z1263,Z4083,Z1263,Z1263⟩,(R u7 Z1974 7),Z2649⟩,⟨⟨Z580,Z3839,Z580,Z580⟩,⟨(R (R Z1423 u84 84) u96 96),(R Z4159 u53 53),(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,Z2174,Z2793⟩,⟨⟨(R u65 Z824 65),(R Z3946 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1583 u96 96),Z2313,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3339,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),Z4031,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,(R u121 Z2522 121)⟩,⟨⟨Z469,Z3620,Z469,Z469⟩,⟨(R Z1320 u122 122),(R Z4100 u96 96),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2035 u48 48),Z2665⟩,⟨⟨(R Z630 u69 69),Z3876,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1471,Z2214,Z2823⟩,⟨⟨Z863,Z3962,Z863,Z863⟩,(R u65 Z1673 65),(R u112 Z2356 112),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3408,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1150 71),Z4048,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2570⟩,⟨⟨Z510,Z3715,Z510,Z510⟩,⟨Z1365,(R Z4118 u53 53),Z1365,Z1365⟩,(R u121 Z2096 121),(R Z2697 u84 84)⟩,⟨⟨Z686,Z3909,Z686,Z686⟩,Z1500,Z2243,Z2849⟩,⟨⟨Z907,Z3980,Z907,Z907⟩,Z1710,Z2380,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3258 u123 123) u125 125) u128 128),Z35,Z35⟩,⟨(R (R Z1027 u5 5) u53 53),Z4002,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1754,Z2424⟩,⟨⟨(R u65 Z402 65),Z3515,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1232 57),Z4070,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),Z2626⟩,⟨⟨Z561,Z3784,Z561,Z561⟩,⟨Z1389,Z4147,Z1389,Z1389⟩,Z2152,Z2780⟩,⟨⟨(R Z761 u48 48),Z3933,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1549,Z2269,Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z4018,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1798,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z440,Z3578,Z440,Z440⟩,⟨(R Z1293 u58 58),Z4087,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1988 71),Z2653⟩,⟨⟨Z599,Z3858,Z599,Z599⟩,⟨Z1449,Z4163,Z1449,Z1449⟩,Z2185,Z2800⟩,⟨⟨(R u65 Z832 65),Z3950,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1589,(R Z2323 u125 125),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1118 7),(R (R Z4035 u84 84) u96 96),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,(R u121 Z2529 121)⟩,⟨⟨Z474,Z3656,Z474,Z474⟩,⟨Z1344,Z4104,Z1344,Z1344⟩,(R u112 Z2051 112),Z2675⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1479 u125 125),(R Z2221 u123 123),Z2835⟩,⟨⟨Z878,Z3968,Z878,Z878⟩,(R u65 Z1681 65),Z2360,(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3432,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2580⟩,⟨⟨Z522,Z3721,Z522,Z522⟩,⟨(R Z1373 u123 123),Z4122,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u121 Z2104 121),Z2729⟩,⟨⟨(R u7 Z706 7),(R Z3913 u96 96),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,Z2253,Z2855⟩,⟨⟨Z935,Z3984,Z935,Z935⟩,Z1725,Z2395,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1037,(R Z4006 u53 53),Z1037,Z1037⟩,Z1775,(R u112 Z2462 112)⟩,⟨⟨(R u65 Z409 65),Z3524,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u121 Z1249 121),Z4074,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1949 70),Z2636⟩,⟨⟨Z569,Z3791,Z569,Z569⟩,⟨Z1393,Z4151,Z1393,Z1393⟩,Z2161,Z2784⟩,⟨⟨(R u112 Z778 112),Z3937,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1572,Z2297,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3323,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1814,(R u57 Z2490 57)⟩,⟨⟨Z453,Z3593,Z453,Z453⟩,⟨Z1297,(R Z4091 u96 96),Z1297,Z1297⟩,(R u71 Z1997 71),Z2657⟩,⟨⟨Z612,Z3862,Z612,Z612⟩,⟨Z1455,Z4167,Z1455,Z1455⟩,Z2195,Z2804⟩,⟨⟨Z845,(R Z3954 u96 96),Z845,Z845⟩,(R u64 Z1596 64),(R Z2327 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1126 7),(R Z4039 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1844,Z2541⟩,⟨⟨Z484,Z3690,Z484,Z484⟩,⟨Z1348,Z4109,Z1348,Z1348⟩,(R u57 Z2067 57),Z2681⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,Z2226,Z2839⟩,⟨⟨(R Z894 u84 84),Z3972,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1687,Z2365,Z3098⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3446,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1174,Z4057,Z1174,Z1174⟩,(R Z1900 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z527,Z3735,Z527,Z527⟩,⟨Z1377,(R Z4127 u53 53),Z1377,Z1377⟩,Z2112,Z2745⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2257,Z2859⟩,⟨⟨(R Z945 u84 84),Z3988,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1733,(R u112 Z2410 112),Z3204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
