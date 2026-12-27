import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 9372022478413690945710) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 3539301) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117023) (lf 136354877866086) (lf 140200686117023) (lf 140200686117023)) (lf 121510733439179)) (node (node (lf 99516339658901) (lf 13946306041454304903226) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 16643981317) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 102815008792731) (lf 3293455) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091735) (lf 128653061865496) (lf 105015777091735) (lf 105015777091735)) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 123708011454617) (lf 3277119) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399648923) (lf 116561118134336) (lf 103916399648923) (lf 103916399648923)) (lf 119311307530437) (lf 68727060930667))) (node (node (node (lf 92369178460297) (lf 16175145169) (lf 92369178460297) (lf 92369178460297)) (node (lf 8560118005452542083208) (lf 3342703) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568160) (lf 53332555816989)) (node (node (lf 47832446984211) (lf 17114587327) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446953) (lf 1015815) (lf 62126769446953) (lf 62126769446953)) (lf 1477224663142154308) (lf 9371954918370892693662)) (node (node (lf 10537361557) (lf 3490073) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 128654135607336) (lf 35737953558569) (lf 35737953558569)) (lf 6375989319) (lf 9076870068535266394310)) (node (node (lf 1351717) (lf 3342661) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 126457259802696) (lf 68723570860085) (lf 68723570860085)) (lf 188022797295686) (lf 132507057873101))) (node (node (node (lf 1302673) (lf 17114783959) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 18143619751945) (lf 139654621561024) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 14228267092) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906181) (lf 15101321377)) (node (node (lf 6375596055) (lf 3227943) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719541) (lf 131953475846196) (lf 106115288719541) (lf 106115288719541)) (lf 62127843434569) (lf 136905372803301)) (node (node (lf 125906229502117) (lf 3375445) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 119861129461846) (lf 106115557138605) (lf 106115557138605)) (lf 123709622509781) (lf 62129856897103))) (node (node (node (lf 1543675923) (lf 136905775456441) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 1187845) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 119307817394325) (lf 3547567) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608667668) (lf 1015825) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 195720318328900)) (node (node (lf 53330676293663) (lf 3391797) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 12214829110) (lf 106115288604825) (lf 106115288604825)) (lf 8265082710607389065360) (lf 1925227)) (node (node (lf 12282355879) (lf 3162463) (lf 12282355879) (lf 12282355879)) (node (lf 69823350956063) (lf 139652607492186) (lf 69823350956063) (lf 69823350956063)) (lf 136904298930377) (lf 132507192058063)))) (node (node (node (node (lf 303109) (lf 62129856716849) (lf 303109) (lf 303109)) (node (lf 128104447402121) (lf 3457383) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551866543) (lf 136355146301546) (lf 140200551866543) (lf 140200551866543)) (lf 122610245066907)) (node (node (lf 98966516727957) (lf 68726792364093) (lf 98966516727957) (lf 98966516727957)) (node (lf 16040452267) (lf 10200743943) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 140202833862815)) (node (node (lf 102265185861787) (lf 3522835) (lf 102265185861787) (lf 102265185861787)) (node (lf 135802505322663) (lf 139648178307096) (lf 135802505322663) (lf 135802505322663)) (lf 14027432133) (lf 196819964190790)) (node (node (lf 8265006124671624741008) (lf 3408193) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911211163) (lf 125357211287616) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237829) (lf 59930565189677))) (node (node (node (lf 368669) (lf 2023651) (lf 368669) (lf 368669)) (node (lf 1342104577880981547) (lf 3457393) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12953575613) (lf 53332555767885)) (node (node (lf 100615985504407) (lf 17114800369) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 11275477032) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614661) (lf 53332690051105)) (node (node (lf 12684894365) (lf 3277083) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 139649252048936) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 9076870068535266164902)) (node (node (lf 55528894341157) (lf 3375433) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311917) (lf 13422788680) (lf 68723839311917) (lf 68723839311917)) (lf 119311441748167) (lf 132507057823949))) (node (node (node (lf 1695903) (lf 16577650871) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 3375485) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 1008927827197329612)) (node (node (lf 10330428900450345598984) (lf 3162371) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550840499) (lf 14630920282) (lf 12550840499) (lf 12550840499)) (lf 119311039013001) (lf 15101272273)) (node (node (lf 12819112095) (lf 3408169) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719529) (lf 102266795671606) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192781) (lf 136904835899561)) (node (node (lf 56628003282983) (lf 3490133) (lf 56628003282983) (lf 56628003282983)) (node (lf 864795044787617948) (lf 128657222615126) (lf 864795044787617948) (lf 864795044787617948)) (lf 123709622509769) (lf 69826438324327))) (node (node (node (lf 1220629) (lf 136904835801273) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 12214255621) (lf 1433647) (lf 1433647)) (lf 116561924391109) (lf 69825364451415)) (node (node (lf 7969714099905612644488) (lf 3227913) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 828761849185206420) (lf 92369177608216) (lf 828761849185206420) (lf 828761849185206420)) (lf 119860593524939) (lf 1603340847750348836)) (node (node (lf 53330676293657) (lf 3522869) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084382990303170461848) (lf 116560715481146) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855446076609772716176) (lf 131407546245323)) (node (node (lf 1035927981531660455) (lf 3375457) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 69823216672815) (lf 131956428636256) (lf 69823216672815) (lf 69823216672815)) (lf 9150593986187843240136) (lf 140203773485287)))) (node (node (node (node (lf 319495) (lf 1657386792527724592) (lf 319495) (lf 319495)) (node (lf 128104447385737) (lf 3441003) (lf 128104447385737) (lf 128104447385737)) (node (lf 7084410014100092207262) (lf 16107143280) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 999920078253867162)) (node (node (lf 1237015) (lf 8523604031) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 12885426183) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117661570236615) (lf 140202699612367)) (node (node (lf 1286173) (lf 3277077) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 105564391079976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906480325) (lf 131407277777123)) (node (node (lf 1466533) (lf 3522881) (lf 1466533) (lf 1466533)) (node (lf 846779546229620890) (lf 136352327729216) (lf 846779546229620890) (lf 846779546229620890)) (lf 990910679573217476) (lf 68727060930637))) (node (node (node (lf 1417361) (lf 1859763) (lf 1417361) (lf 1417361)) (node (lf 12550774955) (lf 3252619) (lf 12550774955) (lf 12550774955)) (lf 12953575601) (lf 68725987057693)) (node (node (lf 100066162573463) (lf 17114734785) (lf 100066162573463) (lf 100066162573463)) (node (lf 132503030849705) (lf 12215001142) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013063) (lf 1585320401457348640)) (node (node (lf 14832607389) (lf 3277089) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023605) (lf 109963242962996) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 128108608659657)) (node (node (lf 12148088997) (lf 3490121) (lf 12148088997) (lf 12148088997)) (node (lf 95507501207548606221221916) (lf 123159530176596) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 118211661586583) (lf 1080994218401956012))) (node (node (node (lf 139273) (lf 25233924152) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 3473789) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 1008927826794610844)) (node (node (lf 101715094462613) (lf 3227907) (lf 101715094462613) (lf 101715094462613)) (node (lf 1532083) (lf 15302008932) (lf 1532083) (lf 1532083)) (lf 8560226109437932765320) (lf 15504023779)) (node (node (lf 14966579355) (lf 3522857) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 117659958689846) (lf 136901614297257) (lf 136901614297257)) (lf 114912858317001) (lf 132506789159081)) (node (node (lf 10847144907794660253702) (lf 3424599) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 35738356244535) (lf 139652339056726) (lf 35738356244535) (lf 35738356244535)) (lf 119311441666201) (lf 69826438291503))) (node (node (node (lf 46731190509587) (lf 1024091) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 14227767301) (lf 7449485359) (lf 7449485359)) (lf 1026937276964864197) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161560200) (lf 3244301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307581975) (lf 105563317338136) (lf 34638307581975) (lf 34638307581975)) (lf 5436448843) (lf 130307497681093)) (node (node (lf 88521357631641) (lf 3473719) (lf 88521357631641) (lf 88521357631641)) (node (lf 9150449853405433495704) (lf 125356808634426) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 119861130461395) (lf 131407411765419)) (node (node (lf 26940786663433) (lf 3490145) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405495) (lf 126459138850916) (lf 106115691405495) (lf 106115691405495)) (lf 9150593986187843141784) (lf 140203773485231)))) (node (node (node (node (lf 79790579942186610048679940) (lf 16175194289) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 3162479) (lf 128105521160329) (lf 128105521160329)) (node (lf 1581121) (lf 17046683772) (lf 1581121) (lf 1581121)) (lf 1810525)) (node (node (lf 47830836387863) (lf 17114783967) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 14630469639) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 9371954918371161194702)) (node (node (lf 4093878293) (lf 3375385) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558581) (lf 119858042454056) (lf 35737953558581) (lf 35737953558581)) (lf 5436465223) (lf 135805324288167)) (node (node (lf 1859751) (lf 3490115) (lf 1859751) (lf 1859751)) (node (lf 35738222026797) (lf 117661166649416) (lf 35738222026797) (lf 35738222026797)) (lf 990909030104334484) (lf 110016382146554406048989228))) (node (node (node (lf 1679533) (lf 16712130791) (lf 1679533) (lf 1679533)) (node (lf 15772016811) (lf 3449251) (lf 15772016811) (lf 15772016811)) (lf 12953559201) (lf 105181121531399715726917660)) (node (node (lf 117659959279767) (lf 16711950529) (lf 117659959279767) (lf 117659959279767)) (node (lf 132504104607917) (lf 12886089792) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147913) (lf 123710025212121)) (node (node (lf 4228128799) (lf 3309861) (lf 4228128799) (lf 4228128799)) (node (lf 35737953443865) (lf 123157382692916) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 132506789404841)) (node (node (lf 15369412773) (lf 3342667) (lf 15369412773) (lf 15369412773)) (node (lf 106115557187757) (lf 131955623329876) (lf 106115557187757) (lf 106115557187757)) (lf 9076798002144061571222) (lf 62129856929895))) (node (node (node (lf 1187977) (lf 16712130793) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 3383707) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387141674337476644) (lf 15704662122) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1663051) (lf 1892579)) (node (node (lf 8191210140627843104918) (lf 3178801) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 126456051843126) (lf 136902151184565) (lf 136902151184565)) (lf 123709085556937) (lf 8855486620552901755048)) (node (node (lf 15503532199) (lf 3391835) (lf 15503532199) (lf 15503532199)) (node (lf 35738356211759) (lf 128657491050586) (lf 35738356211759) (lf 35738356211759)) (lf 123709622493337) (lf 140203907735787))) (node (node (node (lf 46732801155093) (lf 1040443) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 15301640197) (lf 7449600047) (lf 7449600047)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 50029859659795) (lf 3162383) (lf 50029859659795) (lf 50029859659795)) (node (lf 11437260579666835849238) (lf 119856968712216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 130307497435301)) (node (node (lf 123705863954585) (lf 3178813) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584834534455803985946) (lf 136351925076026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 186923151433748) (lf 1062978719843958954)) (node (node (lf 10920724719606218145800) (lf 3391845) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115691372719) (lf 15301836900) (lf 106115691372719) (lf 106115691372719)) (lf 12765570287955624935450) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 1161964988953313284) (lf 1974385) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 128104984289447) (lf 3359079) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911309487) (lf 15436054630) (lf 105015911309487) (lf 105015911309487)) (lf 121510733439131)) (node (node (lf 117108525703317) (lf 8389501021) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 1015813) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 140202833862871)) (node (node (lf 120407194837147) (lf 3326223) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 131951596797976) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 7084274890716363292816) (lf 3309887) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399583387) (lf 117660629778496) (lf 103916399583387) (lf 103916399583387)) (lf 119311307530389) (lf 62129722712141))) (node (node (node (lf 109961364504713) (lf 16175145137) (lf 109961364504713) (lf 109961364504713)) (node (lf 8560118009301034123400) (lf 3375473) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779502624) (lf 51133398294605)) (node (node (lf 47832447049751) (lf 140204310388927) (lf 47832447049751) (lf 47832447049751)) (node (lf 91880723694654925561987088) (lf 17046683655) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1477220814650114056) (lf 9371950412022486253726)) (node (node (lf 12684861595) (lf 3522841) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 131952670539816) (lf 35737953558553) (lf 35737953558553)) (lf 7449731143) (lf 9076870068535266394278)) (node (node (lf 29140078370853) (lf 3162439) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977645) (lf 128656283091016) (lf 35738221977645) (lf 35738221977645)) (lf 188022797295638) (lf 132507057873069))) (node (node (node (lf 1433745) (lf 17114783927) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 3195259) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 31338296188937) (lf 139654084690112) (lf 31338296188937) (lf 31338296188937)) (node (lf 8855301943827497287824) (lf 14362001425) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502109321) (lf 15101305049)) (node (node (lf 6375858207) (lf 3309863) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974313) (lf 136351522422836) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192783) (lf 132506789388489)) (node (node (lf 1026919682631073957) (lf 3391829) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 106115557138589) (lf 123159664394326) (lf 106115557138589) (lf 106115557138589)) (lf 119311441764553) (lf 62129856897071))) (node (node (node (lf 1812111379) (lf 16712016089) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 10200743941) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 119307280490633) (lf 3383707) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447573) (lf 1187964) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 195720318328868)) (node (node (lf 35736342732825) (lf 3424565) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184553) (lf 139650191573046) (lf 136902151184553) (lf 136902151184553)) (lf 8855378520966094717072) (lf 7449976939)) (node (node (lf 15503581351) (lf 3211615) (lf 15503581351) (lf 15503581351)) (node (lf 34638576148527) (lf 125359358771296) (lf 34638576148527) (lf 34638576148527)) (lf 123709622395033) (lf 132507192058031)))) (node (node (node (node (lf 565253) (lf 1657386792662171728) (lf 565253) (lf 565253)) (node (lf 97318121808009) (lf 3506535) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551866527) (lf 15704490090) (lf 140200551866527) (lf 140200551866527)) (lf 122610245001371)) (node (node (lf 116558702772373) (lf 1711436585126035516) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819226791) (lf 12080021511) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 119857371906203) (lf 3178773) (lf 119857371906203) (lf 119857371906203)) (node (lf 7010591510958326464662) (lf 98967321215016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832771277) (lf 196819964190758)) (node (node (lf 8265006124671490523280) (lf 3440961) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844221098) (lf 126456722931776) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237781) (lf 68727060930661))) (node (node (node (lf 630829) (lf 2023635) (lf 630829) (lf 630829)) (node (lf 11745468587) (lf 3482023) (lf 11745468587) (lf 11745468587)) (lf 106115691389105) (lf 68725987057749)) (node (node (lf 118208171548823) (lf 17114800353) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 12080021521) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 53332689952801)) (node (node (lf 14832378013) (lf 3178785) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 100067638165556) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 9076870067985174806694)) (node (node (lf 10773132750418941878276) (lf 3408201) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 68723839311901) (lf 139651399532616) (lf 68723839311901) (lf 68723839311901)) (lf 135804653084887) (lf 132507057823917))) (node (node (node (lf 1695919) (lf 9372063017957162926262) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 3391869) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 1008927827197329564)) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482931) (lf 15033171985) (lf 1482931) (lf 1482931)) (lf 128107668906121) (lf 15101272225)) (node (node (lf 14966595743) (lf 3424553) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192777) (lf 128108474212521)) (node (node (lf 56628540153895) (lf 3539285) (lf 56628540153895) (lf 56628540153895)) (node (lf 851282596235411612) (lf 131955757547606) (lf 851282596235411612) (lf 851282596235411612)) (lf 136904298930391) (lf 61030076833871))) (node (node (node (lf 29138736029715) (lf 1121531562716496056) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 12482723845) (lf 3288719403) (lf 3288719403)) (lf 125358017413317) (lf 52232909938719)) (node (node (lf 7969822190145161576596) (lf 3326217) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846776247694688404) (lf 98966247473176) (lf 846776247694688404) (lf 846776247694688404)) (lf 128656686547147) (lf 130307766132963)) (node (node (lf 87045020344130017658339344) (lf 3359031) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9150449853405433594024) (lf 117660227125306) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14430150867) (lf 131407546245291)) (node (node (lf 1384489) (lf 3408225) (lf 1384489) (lf 1384489)) (node (lf 69823216672799) (lf 136354475212896) (lf 69823216672799) (lf 69823216672799)) (lf 8265118743802991411352) (lf 131407411994831)))) (node (node (node (node (lf 581639) (lf 132507192107241) (lf 581639) (lf 581639)) (node (lf 101716705222793) (lf 3178861) (lf 101716705222793) (lf 101716705222793)) (node (lf 9371810785588751483038) (lf 139654083887216) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 999920078253801626)) (node (node (lf 30238247673875) (lf 69826438225983) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 13422362631) (lf 1450033) (lf 1450033)) (lf 126457663258823) (lf 140202699612319)) (node (node (lf 2214830101) (lf 3211543) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651826838) (lf 109962437656616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906611405) (lf 135805726957799)) (node (node (lf 1859749) (lf 3547567) (lf 1859749) (lf 1859749)) (node (lf 855786745484361882) (lf 12885917760) (lf 855786745484361882) (lf 855786745484361882)) (lf 8117540287063797563540) (lf 68727060930605))) (node (node (node (lf 1679505) (lf 1728691) (lf 1679505) (lf 1679505)) (node (lf 15772000427) (lf 3375481) (lf 15772000427) (lf 15772000427)) (lf 12953575585) (lf 68725718556749)) (node (node (lf 117658348617879) (lf 17114603713) (lf 117658348617879) (lf 117658348617879)) (node (lf 132504104607919) (lf 12482723857) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614601) (lf 12986944728738600452128)) (node (node (lf 8117414157133615939732) (lf 3178789) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 116560312827956) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 128108608659625)) (node (node (lf 15369314469) (lf 3539273) (lf 15369314469) (lf 15369314469)) (node (lf 95509714830349899919622172) (lf 125358553464916) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122609976533143) (lf 1067481769849749676))) (node (node (node (lf 270353) (lf 25233924152) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 3506557) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 1826911)) (node (node (lf 119307280507029) (lf 3260675) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 15435874321) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 15772459235)) (node (node (lf 12819095703) (lf 3195179) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 119858981978166) (lf 136901614297241) (lf 136901614297241)) (lf 123709085573321) (lf 136904835670185)) (node (node (lf 88859811120685952419553286) (lf 3473751) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 35738356244527) (lf 123159932829786) (lf 35738356244527) (lf 35738356244527)) (lf 136903762043033) (lf 110621361578709332567638062))) (node (node (node (lf 46732801122323) (lf 1024059) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 14362001413) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 105785658228184424664121374)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 1396149973103861798) (lf 109961363914776) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5167996997) (lf 130307766132933)) (node (node (lf 106113677910173) (lf 3506487) (lf 106113677910173) (lf 106113677910173)) (node (lf 9150449853405299277976) (lf 126456320278586) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1744981) (lf 1071986469458690250)) (node (node (lf 26940786647049) (lf 3514795) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405487) (lf 128658162139236) (lf 106115691405487) (lf 106115691405487)) (lf 9150593986187708924056) (lf 140203773452495)))) (node (node (node (node (lf 79791760533807327459983364) (lf 16175177961) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 3211631) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260913) (lf 53332555817045)) (node (node (lf 47832447000599) (lf 17114783935) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 15301640199) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 8265145767599913156766)) (node (node (lf 6241361941) (lf 3408153) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 123156577386536) (lf 31339772813353) (lf 31339772813353)) (lf 6376005711) (lf 128108608413863)) (node (node (lf 1466539) (lf 3178821) (lf 1466539) (lf 1466539)) (node (lf 68723839311931) (lf 119860189937736) (lf 68723839311931) (lf 68723839311931)) (lf 990910679573102740) (lf 110016824881924623630434348))) (node (node (node (lf 112161730035856) (lf 16712130775) (lf 112161730035856) (lf 112161730035856)) (node (lf 129205167055019) (lf 3473785) (lf 129205167055019) (lf 129205167055019)) (lf 12953526449) (lf 123709890978005)) (node (node (lf 1253401) (lf 16175079617) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 13422362641) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013061) (lf 15101321437)) (node (node (lf 6375612447) (lf 3326245) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023593) (lf 125356405981236) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297862) (lf 136904835915977)) (node (node (lf 99517413531813) (lf 3178833) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187741) (lf 136353669906516) (lf 106115557187741) (lf 106115557187741)) (lf 9076770979996205891734) (lf 69826572574827))) (node (node (node (lf 1319057) (lf 16712130777) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 3441023) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 53332690034719)) (node (node (lf 119307280507017) (lf 3449251) (lf 119307280507017) (lf 119307280507017)) (node (lf 1387141674337476628) (lf 16107044881) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 58829040083011) (lf 1925347)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 128655075131446) (lf 101716973658265) (lf 101716973658265)) (lf 132505178579145) (lf 9150634525732254580904)) (node (node (lf 100617059377319) (lf 3195229) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356211743) (lf 131956025983066) (lf 35738356211743) (lf 35738356211743)) (lf 136903762026697) (lf 132507192090831))) (node (node (node (lf 46732801187861) (lf 876635) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943850287122169894) (lf 15435874309) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 10404224882845128286226) (lf 3211535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973036613654) (lf 123155503644696) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6241755205) (lf 1062977070778040516)) (node (node (lf 106113677893785) (lf 3277117) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559987) (lf 12483264570) (lf 105016045559987) (lf 105016045559987)) (lf 186922681532436) (lf 1071985919098699946)) (node (node (lf 10920724719606218129416) (lf 3424613) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115691372703) (lf 139653278580836) (lf 106115691372703) (lf 106115691372703)) (lf 122610379350227) (lf 8855513644349823500462))))) (node (node (node (node (node (lf 73733) (lf 62129856946257) (lf 73733) (lf 73733)) (node (lf 101716168335497) (lf 3408231) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015911309471) (lf 139653412798566) (lf 105015911309471) (lf 105015911309471)) (lf 121510733373595)) (node (node (lf 117110136316053) (lf 8389500989) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 17046683653) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 120409073885339) (lf 3358995) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 136349643374616) (lf 105015642841239) (lf 105015642841239)) (lf 14832738507) (lf 1892455)) (node (node (lf 8264866511433774596240) (lf 3350935) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911276715) (lf 119859653066816) (lf 105015911276715) (lf 105015911276715)) (lf 121510330785989) (lf 68726792478821))) (node (node (node (lf 109962438246537) (lf 16174948529) (lf 109962438246537) (lf 109962438246537)) (node (lf 8560118009301034107016) (lf 3408241) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238511067168) (lf 68725718605909)) (node (node (lf 84022336846697872777953286) (lf 140203773386943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494582086001678942224) (lf 10200743953) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1477224663142154248) (lf 1843297)) (node (node (lf 14832345243) (lf 3162395) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 136350717116456) (lf 66524816023607) (lf 66524816023607)) (lf 7449862223) (lf 8781695141208057757862)) (node (node (lf 55528357437477) (lf 3211591) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977629) (lf 131954818023496) (lf 35738221977629) (lf 35738221977629)) (lf 188022327394326) (lf 130307900350669))) (node (node (node (lf 1695889) (lf 16577781975) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 3219847) (lf 4094009387) (lf 4094009387)) (lf 1450199766641705027) (lf 123709890928845)) (node (node (lf 10330428900450345598996) (lf 1144050660901912768) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827363070096) (lf 14362484822) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128106595131529) (lf 15101305041)) (node (node (lf 10805829787) (lf 3326247) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 12080611380) (lf 101717107974297) (lf 101717107974297)) (lf 53331750395977) (lf 132506789388457)) (node (node (lf 1368103) (lf 3424597) (lf 1368103) (lf 1368103)) (node (lf 864795044787683500) (lf 125358687682646) (lf 864795044787683500) (lf 864795044787683500)) (lf 136903762043093) (lf 69826572574799))) (node (node (node (lf 1812127763) (lf 16712016057) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 11274616837) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 119309428007061) (lf 3178761) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163571364) (lf 17046683665) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314784459) (lf 195719848296484)) (node (node (lf 53328528777241) (lf 3473717) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184537) (lf 105565599039546) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906966672) (lf 7315742763)) (node (node (lf 15503646887) (lf 3318163) (lf 15503646887) (lf 15503646887)) (node (lf 34638576148511) (lf 126458870415456) (lf 34638576148511) (lf 34638576148511)) (lf 136904298930329) (lf 140203907735759)))) (node (node (node (node (lf 73735) (lf 1657386792662171696) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 3539303) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551833775) (lf 139653681234026) (lf 140200551833775) (lf 140200551833775)) (lf 120410684874907)) (node (node (lf 116560313385109) (lf 2089087) (lf 116560313385109) (lf 116560313385109)) (node (lf 16040452263) (lf 12214255623) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 140202699612375)) (node (node (lf 119859250954395) (lf 3195157) (lf 119859250954395) (lf 119859250954395)) (node (lf 9076653869361651925158) (lf 100066832859176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906513101) (lf 196819494158374)) (node (node (lf 1368229) (lf 3473729) (lf 1368229) (lf 1368229)) (node (lf 855787295844221082) (lf 128655746220096) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311307415701) (lf 62129722662989))) (node (node (node (lf 9887797121271134814212) (lf 2023603) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 3506545) (lf 102816082665643) (lf 102816082665643)) (lf 12953575609) (lf 53332555767837)) (node (node (lf 118209782161559) (lf 17114800321) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 12080783412) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147973) (lf 53332555735073)) (node (node (lf 12684861589) (lf 3211553) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542185) (lf 102266661453876) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 132506789404901)) (node (node (lf 10773348923201055662084) (lf 3424585) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 68723570810925) (lf 117661971955796) (lf 68723570810925) (lf 68723570810925)) (lf 122609976631495) (lf 1080994218402152652))) (node (node (node (lf 113261375897744) (lf 2039929) (lf 113261375897744) (lf 113261375897744)) (node (lf 4094009381) (lf 3416479) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 1008927827197264028)) (node (node (lf 88520954929301) (lf 3195139) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550856883) (lf 15033573472) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443769540) (lf 15101206689)) (node (node (lf 10671579287) (lf 3457321) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 109963377180726) (lf 136902151184567) (lf 136902151184567)) (lf 101553310987325458780586000) (lf 136905372803273)) (node (node (lf 56628540203047) (lf 3359063) (lf 56628540203047) (lf 56628540203047)) (node (lf 864795044384964764) (lf 136353804124246) (lf 864795044384964764) (lf 864795044384964764)) (lf 123709622509721) (lf 61030076833839))) (node (node (node (lf 46730922074131) (lf 1040509) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 12885426181) (lf 3288719399) (lf 3288719399)) (lf 125358554284229) (lf 69825364418639)) (node (node (lf 7969822186296669536392) (lf 3178765) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163456660) (lf 100065759117336) (lf 846777897163456660) (lf 846777897163456660)) (lf 128657491869899) (lf 128108474425541)) (node (node (lf 87046200935750735069642768) (lf 3408183) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405433594008) (lf 119859250413626) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14698586323) (lf 130307900137643)) (node (node (lf 26940786663461) (lf 3440993) (lf 26940786663461) (lf 26940786663461)) (node (lf 96114251527134608856825886) (lf 15033401440) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 9150593986187843240088) (lf 131407411994799)))) (node (node (node (node (lf 1122313) (lf 16175194345) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 3309933) (lf 128105521225897) (lf 128105521225897)) (node (lf 9371810785588483047582) (lf 16644014200) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 990912328639266970)) (node (node (lf 47830433718291) (lf 1720444884026638398) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 14227767303) (lf 35737416622121) (lf 35737416622121)) (lf 126458200129735) (lf 140202699579599)) (node (node (lf 4093911069) (lf 3227927) (lf 4093911069) (lf 4093911069)) (node (lf 9076653868811560468630) (lf 116559507521576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8707854109071898132676) (lf 131407277777095)) (node (node (lf 1400999) (lf 3359043) (lf 1400999) (lf 1400999)) (node (lf 1548349) (lf 139650862661696) (lf 1548349) (lf 1548349)) (lf 990910679573217428) (lf 68726792429645))) (node (node (node (lf 1417373) (lf 135255098540210) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 3408249) (lf 129205167038635) (lf 129205167038635)) (lf 12953559225) (lf 68725718556701)) (node (node (lf 117659959230615) (lf 16712081633) (lf 117659959230615) (lf 117659959230615)) (node (lf 106114751766697) (lf 12483436602) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 1585320401457250336)) (node (node (lf 1302559) (lf 3195173) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 117659824472116) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 136905372803303)) (node (node (lf 12148121765) (lf 3162443) (lf 12148121765) (lf 12148121765)) (node (lf 95509714816837451367415836) (lf 126458065109076) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 9076798002144061571270) (lf 1080994217999302828))) (node (node (node (lf 401425) (lf 25233924152) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 3539325) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 53332690034775)) (node (node (lf 88520954929289) (lf 3326211) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638464533) (lf 15436226662) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443769480) (lf 1876195)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 123157516910646) (lf 106115288703145) (lf 106115288703145)) (lf 132505178595529) (lf 9150666052579048063176)) (node (node (lf 11745435815) (lf 3490135) (lf 11745435815) (lf 11745435815)) (node (lf 35738356244511) (lf 125358956118106) (lf 35738356244511) (lf 35738356244511)) (lf 123709622493385) (lf 110621361574202983892762670))) (node (node (node (lf 29139004497941) (lf 1040491) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 14630469637) (lf 4228243495) (lf 4228243495)) (lf 47833655337027) (lf 105785658228184424395685918)) (node (node (lf 32437539397651) (lf 3293453) (lf 32437539397651) (lf 32437539397651)) (node (lf 1396149973103861782) (lf 116558433779736) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5436448837) (lf 130307766132901)) (node (node (lf 123705863954589) (lf 3522871) (lf 123705863954589) (lf 123705863954589)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (lf 51132995510293) (lf 1071986469458690218)) (node (node (lf 10920724719606218145828) (lf 3539297) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691405471) (lf 131956697071716) (lf 106115691405471) (lf 106115691405471)) (lf 1794139) (lf 140203773452463)))) (node (node (node (node (lf 79791760605864921497911300) (lf 16175177937) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 3285391) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356162593) (lf 53332555817037)) (node (node (lf 30238650327059) (lf 17114718431) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695672361) (lf 15704342535) (lf 62125695672361) (lf 62125695672361)) (lf 40136939708425) (lf 9371954918371161194654)) (node (node (lf 6241624093) (lf 3424537) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 125355600674856) (lf 31339772813337) (lf 31339772813337)) (lf 7449747535) (lf 131407143526567)) (node (node (lf 1859755) (lf 3195205) (lf 1859755) (lf 1859755)) (node (lf 33539064504365) (lf 123158724870216) (lf 33539064504365) (lf 33539064504365)) (lf 1761367) (lf 110016824868412175078228012))) (node (node (node (lf 647215) (lf 16712130743) (lf 647215) (lf 647215)) (node (lf 15772115115) (lf 3506553) (lf 15772115115) (lf 15772115115)) (lf 12953460897) (lf 123709890977997)) (node (node (lf 18143619768341) (lf 139654621692128) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 13422960712) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 15101321433)) (node (node (lf 2080595991) (lf 3162407) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023577) (lf 126455917625396) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 136904835915945)) (node (node (lf 125905692598437) (lf 3211601) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665325) (lf 14228095060) (lf 103916399665325) (lf 103916399665325)) (lf 9076798002144061472918) (lf 62129856929871))) (node (node (node (lf 1450129) (lf 16712130745) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 3473791) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 53332690001999)) (node (node (lf 119309428007063) (lf 3482023) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387139475112755220) (lf 16107315312) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 35736342749209) (lf 3309873) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280873) (lf 131953610063926) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741) (lf 9150666052579047833768)) (node (node (lf 127005338443943) (lf 3277149) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956087) (lf 136354072559706) (lf 69823350956087) (lf 69823350956087)) (lf 119311307448473) (lf 132507192090799))) (node (node (node (lf 83417800140907063963435012) (lf 876603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 15704342533) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 10404368998033204142098) (lf 3244303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107957911) (lf 125354526933016) (lf 101717107957911) (lf 101717107957911)) (lf 7315497029) (lf 1062977070778040484)) (node (node (lf 123705863938201) (lf 3211583) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559979) (lf 139650460008506) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456545656852) (lf 1941613)) (node (node (lf 97318121824421) (lf 3457381) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117047) (lf 128658296356966) (lf 140200686117047) (lf 140200686117047)) (lf 122610379350219) (lf 9372026984762365821102))))) (node (node (node (node (node (lf 172037) (lf 62129856946225) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 3424615) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551866551) (lf 131957099724906) (lf 140200551866551) (lf 140200551866551)) (lf 122610245066955)) (node (node (lf 117110136348821) (lf 8389369917) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 1187847) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 140202833862863)) (node (node (lf 120409073901723) (lf 3391763) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 10201563160) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 61029808136231)) (node (node (lf 8265006124671624773776) (lf 3375425) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911276699) (lf 123158187999296) (lf 105015911276699) (lf 105015911276699)) (lf 117112149942421) (lf 59930565189709))) (node (node (node (lf 368645) (lf 8892402629997261095088) (lf 368645) (lf 368645)) (node (lf 1400875) (lf 3441009) (lf 1400875) (lf 1400875)) (lf 11806208974138999439392) (lf 68725718605901)) (node (node (lf 84023517438318590189256710) (lf 1148553160883421374) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645491191824) (lf 10201735192) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1477224663142137864) (lf 53332690051153)) (node (node (lf 10805813397) (lf 3195163) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 11275305000) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 9076843046387410583718)) (node (node (lf 55528894308389) (lf 3227975) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311925) (lf 136352864600136) (lf 68723839311925) (lf 68723839311925)) (lf 1540282755446259734) (lf 130307900350637))) (node (node (node (lf 1433759) (lf 16577781943) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 3342715) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 123709890928797)) (node (node (lf 10330428896601853558792) (lf 136355549806784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12282405043) (lf 14630469649) (lf 12282405043) (lf 12282405043)) (lf 128107668971721) (lf 15101304993)) (node (node (lf 10805829783) (lf 3375401) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (lf 62127843418185) (lf 136904835899593)) (node (node (lf 30239724216359) (lf 3473749) (lf 30239724216359) (lf 30239724216359)) (node (lf 864795044787683484) (lf 126458199326806) (lf 864795044787683484) (lf 864795044787683484)) (lf 119311441764505) (lf 69826572574767))) (node (node (node (lf 1234000593027235859) (lf 16711884985) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 8707709976289488486564) (lf 12080021509) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 52232909938767)) (node (node (lf 6789122479188201341064) (lf 3211529) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163571348) (lf 17046839422) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314800843) (lf 1603340847750348836)) (node (node (lf 53330676293661) (lf 3506485) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614182553) (lf 109963645616186) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906933904) (lf 13355938164705535279146)) (node (node (lf 127005875364007) (lf 3342687) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705591) (lf 128657893703776) (lf 69823216705591) (lf 69823216705591)) (lf 136903761928345) (lf 140203907735727)))) (node (node (node (node (lf 188423) (lf 1657386792661942320) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 3391851) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200551833759) (lf 136355548954736) (lf 140200551833759) (lf 140200551833759)) (lf 999920078253867210)) (node (node (lf 116560313417877) (lf 8523735135) (lf 116560313417877) (lf 116560313417877)) (node (lf 16040583343) (lf 12482723847) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 122610245099679)) (node (node (lf 119859250970779) (lf 3227925) (lf 119859250970779) (lf 119859250970779)) (node (lf 9076653869361651925142) (lf 102265856147496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 1400997) (lf 3506497) (lf 1400997) (lf 1400997)) (node (lf 855787295844155546) (lf 131954281152576) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330671253) (lf 62129722662957))) (node (node (node (lf 1286289) (lf 1859795) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 3539313) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 68725987057741)) (node (node (lf 118209782210711) (lf 17114734817) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783081) (lf 12214255633) (lf 106114751783081) (lf 106114751783081)) (lf 110514274869385) (lf 1585320401457348688)) (node (node (lf 14832345237) (lf 3244321) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542169) (lf 105565196386356) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 136904835916005)) (node (node (lf 11611218085) (lf 3457353) (lf 11611218085) (lf 11611218085)) (node (lf 68723570810909) (lf 119860995244116) (lf 68723570810909) (lf 68723570810909)) (lf 122609976631447) (lf 1080994218402152620))) (node (node (node (lf 1187857) (lf 3080313) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 3441021) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 995415378645057692)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499315) (lf 15301640209) (lf 1499315) (lf 1499315)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 12819095707) (lf 3506473) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 116560447045686) (lf 101717107875993) (lf 101717107875993)) (lf 101553901283135817486237712) (lf 136905372803241)) (node (node (lf 10846928735012546469894) (lf 3408215) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1564735) (lf 14362312790) (lf 1564735) (lf 1564735)) (lf 136903762043081) (lf 69826438291535))) (node (node (node (lf 29139004465171) (lf 1024107) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 13422362629) (lf 4228259887) (lf 4228259887)) (lf 125358554316997) (lf 69825364418591)) (node (node (lf 7969822190145161576584) (lf 3195149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 128108474425509)) (node (node (lf 87046201075363972919820304) (lf 3424567) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9150418326558640242840) (lf 123157785346106) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14698602707) (lf 131407411962059)) (node (node (lf 22542605918217) (lf 3473761) (lf 22542605918217) (lf 22542605918217)) (node (lf 96114251522628260181950494) (lf 139653010145376) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9150562459341049888920) (lf 140203773485263)))) (node (node (node (node (lf 40134926082057) (lf 16175194321) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 3342701) (lf 128104984289417) (lf 128104984289417)) (node (lf 9371806279240076607646) (lf 139654620758136) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 999919527894007962)) (node (node (lf 30238650343447) (lf 17114783983) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 14362001415) (lf 62125695688745) (lf 62125695688745)) (lf 126458200178887) (lf 140202699579551)) (node (node (lf 6241394717) (lf 3277079) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 131407277777063)) (node (node (lf 1466535) (lf 3457347) (lf 1466535) (lf 1466535)) (node (lf 35738222026805) (lf 116561655005256) (lf 35738222026805) (lf 35738222026805)) (lf 972894631594852500) (lf 68726792429613))) (node (node (node (lf 1679517) (lf 17114800375) (lf 1679517) (lf 1679517)) (node (lf 12550791339) (lf 3424633) (lf 12550791339) (lf 12550791339)) (lf 12953559217) (lf 105180088500219139439820828)) (node (node (lf 963870386419859607) (lf 16712081601) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 132503030833321) (lf 12885426193) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125705) (lf 1585320401323032608)) (node (node (lf 2214846487) (lf 3227941) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119897) (lf 119858847760436) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 132506789404873)) (node (node (lf 15369347237) (lf 3195211) (lf 15369347237) (lf 15369347237)) (node (lf 106115557187765) (lf 128657088397396) (lf 106115557187765) (lf 106115557187765)) (lf 8191327264458147414166) (lf 1957999))) (node (node (node (lf 663569) (lf 25233924152) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 3359103) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 53332690034767)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661720085) (lf 15704342545) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443753096) (lf 15772475619)) (node (node (lf 14966841503) (lf 3440943) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703129) (lf 125356540198966) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353743) (lf 9150666052579048063144)) (node (node (lf 12282306727) (lf 3539287) (lf 12282306727) (lf 12282306727)) (node (lf 69823350956091) (lf 126458467762266) (lf 69823350956091) (lf 69823350956091)) (lf 136904298930389) (lf 132507192090855))) (node (node (node (lf 46731190542357) (lf 1040475) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 15033171973) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 105785658223678075989245982)) (node (node (lf 32437673615379) (lf 3326221) (lf 32437673615379) (lf 32437673615379)) (node (lf 1396146674501730326) (lf 117657945423896) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6241787981) (lf 128108474179749)) (node (node (lf 106113677910169) (lf 3391803) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228358203) (lf 131953878499386) (lf 4228358203) (lf 4228358203)) (lf 186923151433796) (lf 1071986469458493610)) (node (node (lf 10920724715757726105608) (lf 3375461) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 140200686117051) (lf 136354743648356) (lf 140200686117051) (lf 140200686117051)) (lf 6376104027) (lf 9372026984762366017742)))) (node (node (node (node (lf 110512261243017) (lf 16175177905) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 3309935) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568176) (lf 68725987057755)) (node (node (lf 47830836371475) (lf 17114718399) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446957) (lf 16107044871) (lf 62126769446957) (lf 62126769446957)) (lf 44535120437257) (lf 9371954918371161129118)) (node (node (lf 10805813403) (lf 3473689) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 126455112319016) (lf 66524279136309) (lf 66524279136309)) (lf 6375989323) (lf 135805726941383)) (node (node (lf 1017911383730471076) (lf 3227973) (lf 1017911383730471076) (lf 1017911383730471076)) (node (lf 33539064504349) (lf 125357748158536) (lf 33539064504349) (lf 33539064504349)) (lf 52232641372183) (lf 132507057873125))) (node (node (node (lf 9961593105864873607174) (lf 17114783975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 3539321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 123709890977949)) (node (node (lf 18143619768329) (lf 139654621692096) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855234388183685070992) (lf 14227767313) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455598217) (lf 15101321425)) (node (node (lf 4228112407) (lf 3211559) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 128654940913716) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412361) (lf 128108608430249)) (node (node (lf 125906229469349) (lf 3342673) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399665309) (lf 139652204838996) (lf 103916399665309) (lf 103916399665309)) (lf 9076798001593970114710) (lf 69826572574823))) (node (node (node (lf 1712273) (lf 136905775456473) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 3506559) (lf 15906250925) (lf 15906250925)) (lf 97926681115943859833552900) (lf 69825498701911)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387141674136010772) (lf 16644186232) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 12175328519692063703115) (lf 59930162274341)) (node (node (lf 53328528793625) (lf 3375413) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614280857) (lf 136351656640566) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353737) (lf 9150666052578913616040)) (node (node (lf 127005875314855) (lf 3342685) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956079) (lf 14630748250) (lf 69823350956079) (lf 69823350956079)) (lf 136903762026649) (lf 140203907735783))) (node (node (node (lf 83418980732527781374738436) (lf 745531) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 16107044869) (lf 11879702695) (lf 11879702695)) (lf 56630151012419) (lf 123710025195679)) (node (node (lf 10404369013426501156891) (lf 3260687) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105015777091751) (lf 126454038577176) (lf 105015777091751) (lf 105015777091751)) (lf 7315628109) (lf 1044961022799544484)) (node (node (lf 123708011454621) (lf 3244351) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559963) (lf 109964048269376) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456545656852) (lf 62129722712165)) (node (node (lf 128104447402149) (lf 3506533) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117039) (lf 131956831289446) (lf 140200686117039) (lf 140200686117039)) (lf 122610379350171) (lf 9372026984762097385646))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x258416e8db714cd29be4298a731a6a29b40058009000e28d451d88d911ba25844e189af05ba15ec5338a710ad6342453b8db7150a353c53d8a6f14fd353e6d78cff14ca29e41aa81bf1b62353a6dbc87910ea29ac53e82c91b6b1b6c41a4d359a6a36ce4208cee9a6b214c0058007000a28d451e88d911be270c490857b019629c40b48d0914ed29be6d98a6f1a69278652089e09b67002c0028da894df002c0028473091a128c5374d4d8016001c6a64db185920edc1724daf839634e268ec355057610fa679c6d10e45240e4f388d7807e235c4814cf1812233c404d8a690012001c0028d1d14da36bc533832f05ba258446c891b19e6032a6d7cd571ac335845414dab8a961ad2690ca0314b226a2678c09114e633c46908a691a3a29b419783391b5535fe2b78d7e99e334745368cf11076002c0048007000a05a4065891b11b225844e189f905ba15ec5338a710ad60b2c41a86d51b4229e26c3cd870afd36b64e18a4d13d536ae5338a6503ae33426d4c54b094d369e32986b49b4b0d1c4354da38f5200ea4a8c8e112a1252e51c894a9a430c8c6904da1801600243724d9f88ca1bea6cec84307fa34f26cdcc3512c536663df87089b2f11f43864d958f7e1c2a6c9c3f11abd36460ef87229b1f0b34203838c9b1b35f44a44d8b891a1c826c4c28b0099361e4e286b71b0b236c4f64d839b0226224bcc9790765360652689609aff19e42dc4d7d949a27e26bdc2f3189e251a6bcca3d1aef27cc4904d759076330a6b9c6451ae311842c84d6f92d629644c34d6d91b628da492ca41124935ae51b8a39131535a63a98d109acf1a540264927948a249a6b2c78b0dc5358e1668843061e10d41c64d6190e621b453584071509357e166830e9abb28ec6adcc950e153566233803a9aaf20f41638347061d35564b281f7129b23744a64d538d16139c30b4d5187ee353e5358873150534ee4208d3a9a9b18ac2bf4d4b946a35265268a4a9a8f17144354d458016001c2bd4d438ad616ea6a0cc4f12bd34fe1fb8c3e9a7b0b1c1a0830e9a7715ac2e086830b7134e6004800519c333840fb4d378d1e16fa69accd514dd34c6698896a9a5f15b46974d3399a60b62698c8e31466214a697c63b0c2125a647089689a5734ac4e14d2d9a4e299a695c8d91a5328d44294d2790aa28d4526896105b9349616383430621348e46f89c89a4334745364d1f8af627f64fe8a2b138d34764568cee9a370b7468cc9c91a2f27cc4b34d159356344e52689c29a230d744354d0f8dca343664389649a1721e45424d098ad617042dc86830cf22a1443b8a7499c7338c2514d079466295e52c8a569a0b0b2c1724d038e1234066658a3299ff002c00486e519fb327442a4cfb946e33e651c8a2699ef1a342df4cf5935e28ac51d4cf382d233c653b88ab19df2a14676c86d15052506518894099d7002400382dc99d3123466a4ce199c22532673c46509ad33964a789b191be26c2671c9af19c3237466fca3b10ad337624185a10a4a1c2266dc9d11472296a66cc8fd134f28c44d346678cce120c2d04cd788e61c2266ac56b0b8616ea53fc8b114fd334e42a8c9b99362582668c2c7107a0d1c1884ccf87420b62666c31b03960b74386895f199729645014cc988ae1b92663c7910f2600b2662c3c10075330e2b585c50b7109ae135822899831bfc37e85110f5600ea65fc6ff0dfa32f62888468996314dc6584cbb8fea14dc0264cb9847a1dea65bc1d90e7a1c9a65ac7d70ef532ce41c883499630a3c0264c7198e232be5f3886f17d932b611b839299571ee45f24ca98a0e1852653c1f5140629644a34ca590660e043084ca3888e15da650c2310715327e36a8834993b27e464dca4d1469326605180a11875325e4b88c9594562822649c0690af132460d08700991f21042058697114d323603482dc99170e340ab861099130fd41c64c71847a31c2643c8dd13f9321604d82f49907115c2bb4c8183960bca63ccc79139931fe289877298fb1a4c348804c98f720fc36b883498f3238c4e04c55800606a462a4c7198de31ec6388c7910620e4c4178acd081610240268bed10e22f4c348861698f731c463c883107262b346338bef0816102402684e718d931e65668c6717de31ec631877b18e22fb44388bd309ce01342048c7898f7319c5f78c71081631e6168839298ef0b441c84c71959a31c40918c6d020e1b6c63a8c6318dd31d63ba877b04ca141c01d4c7185a21b6c566838b029e31c43ba877b0a0e31b408284e7007601341318c738516067a638c14f159a0a3c02687ef18df319c5f74c6d97a631ae4388bec98d307140d0819e98cf21b45f64c658db61de2631c7f10fde0132630c8fb18bf00b4467c8cf11dd31765f28c5b8f721c2a464c8c90005316603d8c578006315601688c9148223b2629c85505e631465198c4f94b225aa624cc4911f131364e688e31466213a625c409046e311a624ca411375311e168838a988b238c23e8c4394061c22620c4e70d22183a61fc2c9076e0e3261ec48d0b6930ee0e68c39800600fc4668a4511f530de47d803e986b236c5274c33869e03ba618c1d90e4d30be05685ba985b06c41744c2b810a165a614c32510a5309e04282e8984b06fc37f4c2386622d2a610c33b1619307e18b82e5183b306c5a583311655306e18f8325165d) (ReplayFast.packedGroup 6 0x3a844298abd154e177474a4ea59e3e292c46c8a351dca3a64019802f0c9a1ae44298e95867a3a9455380851d293c7e77f861915c621cc55a8f1715ba3a64329886f10e22b64564867d0bfa17fc5668ea1154e3c7c4458395074e2ab404282c905d6063c1c84f1f8efa1e2c56886d31e3b08f43bc4f1795c63bfc7728e990c32011402086bb1132228444e88a911621a6c56f8ab90ada17f42ff8f1715620c944298a3511b2292c78e8873156a0b241c9819d10693c765718ab9006200bc55683cd074e3c6e445886f10e61df456c8ab50ee620c41c64f178ca63bfc4548adf11622ae430c86bb159a3b947508aa70082011434d85ff1142226478b8ae3006200bc1a28f1a9e2f2b8c5628031005e213c51988e3139a3c5c78dc3cd1b1e3c664398ab49e2f0b1c1878f158122168a789ccef13d13c460e582f69e1f2b347638abc9e1b29645114f0b8ffe1dca784c2c907193c1e4368ae69e0b0f3c1ca843e9e07016c02c8317063e0cac5568aa70b8e3c0604280f09dcb3b9477fcae71dfb21b45714efb90a62b7a77cc39b15693bde6a489ea9deb016c02c80ad1de70d4c0774ef18e7a2aa2777c58f099d3bb63dc87089dd70f3c1794ee98db632e2770c0691dc1237e46f89f09dcf06fc3ae4ee5805e00cc341868d0c99350e0568d429dc70dac04283709dc3111c2cb4edf834e1b8a678ccf112d53b7636d87729db707b44064ed98da63b5e16788349dab1df43704ed390763b461688db49d9f1c2466589c099b3336401f4ecd908a3b2e36b8ec985a220d2763ceb91b0b36144274ec580be0164761c48d0e76173c26a4ec18b9e21aa75fc1690d613af603c82dc9d77072c3854eb98a961aba4b7ca3912dd3ade52d8a079472281a75acd230aed3ace03c8df09d5b016c02c8317066e3ab2758c6d70ee53abe034857c9d5b2a9c05680ee91bf398c46f8a2c9d5711cc69a4ea993aa27cc4b94ea788fa115c2d08c790aed3a9602d8059062e0cf40778aa69d4701a46f8cdf110a53a8619e816910a61ac46c2cd85146d3a7e397874115aa2b740e58e9d854207e274dc473099d3a66019802f0d76194274bc33f10a93a5602d8059008202cc05c834501e13a4e2d18e9199de28ca747c041005e042a746c09b0b453a0e74182da9d170a844064e89832620d2743c7b70e11379602e805906a23792742c8a915b93a0e677895e9d030d441884e7f9b8e332273ec15f0d6939ee53b8ad49cf321bc56c4e0180ba016418b832b1c0139de6e386e29ceb215c64e86e29ce707943954e7182d236aa737c4eb0c2d33de4208cf693230cf442a48e191c22642736c7c90e1139ae4318224986b30d44fd4e69915a2b9a733c347058e0b92732c54b1015398e2a588109cc3017402c83510449397e02e805903be086a72ec7b70e15396e22a86e09cb307bc0634e57813639561e882f49ca7022c1754e518c32393e22385989c9b072c3864e4b87a2215462882f49c930b2c1744e478f0e11643704e45805e022c1764e43819239064b58a59123133e667c891c9c7f173c2e28abd08ae2b0271ec77f0dc138ee0b18075018938e60448598919b29144664da78f6e20246d388a69c6f059c630cc61007d38d61d38ae29c670cac17b4e31848e2042717c09b0b491ece02f805d006600c43ef87b3104d38b61268247084d38ae04d82f69c5334842504e2788fa152c712c80b1446310e52c8c429c470f6c05182f49c4305841ed84249c3f0d741124e1d80ea0b6a70dc0790af538661cb84209c2f162c1754e158f6e384e0e2870a9c230cc41cb82d89c1f06843be86e29c1b168c5624e0b8efe37ea476c8ed005938260d38cc89c0f2b644378ae29c0b017402d8317063e10fc1f88ab09c07352c4294e018446077c5584dff80f215e26fec73f067e2aa26fdc4570dc137e66e386e09bef0cdc42948cb9a3e1b82464c8cb119137d623e85a09be337c451e4df394a637c669185789bdf01e416d4ded88ae1b844fe85769aa715bc6a94deb9a1a1b8a4daca4113690f1e281846e878b0f1c01a83c49bd3063418182e89bcf15b43084de583be088a6f1c50d0a121bea6f0c7e31bbf078c3914ddd86920c326edc50f08d13766287846e9baf1b4437f4dd58666005c0654dd397a217145df4dd186c206040774dcf89161c826e6cd0b12c1350e2e38d429b971cdc3914dc98662214a6e3cc9d109d37160ea82209b87075c1884dc18af636fe4e188d9146a213a6deca5b1b7735b442749af945626ba6dcc2cf061d36de25189af11ba36ce51d884e9b5f1df437d4d6183ca0c426a8c6550d61353e239872a9a7b07141794d399a2628d269ac8e3139a1682696c5d310d5342e52689489a1334341704cf194b227da4e8ca3913a133be52c89cc99db09841744a81854207ea537cccb13ed29960488cf1150229bc04d8a6914ca0cdc19e8a6714da36746774a6594de026c5348cf11502024400480071a5a33b454288431ac2299253fc8ff143a260253dc1bf0e8a1bf253bc47d0e112996163830f062a0d0c0e28d3914c929ce369883494df33c4540809114e629bc18b833706560cf45338a6914da21246c98d3d14d635446854a6f99e22a044298a73012233c45408d3514da29dc5428d511b6600240038a3511b2258416e8a671a7a29bc5344a779b660024003887714ea214c2b78a3511b2)) (q (ReplayFast.packedGroup 6 0xfec054830e9fe32dd41cd8b8c9fdf0c847f6c3d105e53fae0d986fc9fd315ac2e285949fcf069c7ef8ede9fcb20dc4208bcc9fc713ac3094fe1948223e27efcd0d05b13f765ee85db173529be3848a6f0dc13f6e19282f49fb3229c7ebc3f7118d28665208a189fab068c1d182d89f4b1dcc3008fa49fa700fc05288ff143a245a7e8c1b104353f3e2bb89fd0dc93f3624b84ce9f97115c2508d150aed3dc63a68f709f9322a47834fc7838a1c327e2c2a1102139a64368e689ecf21b47b34ee780be0164239847d1dcd39a67348ab893f728e422389fb0dc13f0e16683149f833edc41a4fbf831a1c9a673c5db19cd271651c89c49f7b28e44fd4fbb859e02c27dcc2d11f35247651c891c9f6f0b4478c4fb5915a2ae27d9c36910d53ec64558f069f5f22b478349ad947226b278bc5c31e2d3d967b28efe9f5b1f2475d4fab9d1e2ad24bac99312e9340e1928d0310a53ea636986fa9f4f340c4274fa5906a3e8e0cd87749f431b6c76b4f9f859e327a7b2cf6515c53e7642688bc9f370104017810899eb33d42504f99858e20d27cbc78b1bf53e5616688349f271edc3ba4f919d0e1dd27c7c2cb10693e361e782f49f170d8421f4f8990823c1a7c3c45715a13e160d88db09f071b647644f8183260baa7bfc3cf08493df63dc8ad89ef7152c0b486b69e2f211478b4f79834e0b727bbc47d1eeb16843848f73992a274a7b8c05f00b201147b7c49709a93db67ae898c9ed7017c02e877d0f0a209c3eb8ad89e0707643914ead9e063ab45584f698e5e1c8a7b3cae71ecb3bbc78c4ce78e8e339a7b1c4471ea53d862d08f5f9d22215a673c05f00b2339a7aeca2b14513d6e23e8f598a9612827abc4e90ee53d5642c88349ea7213c7a8cd390aed3d3e0c886fc9e9b19547a5c47d1e933ae478985a09e8f21042da4f45808a00cc0c78f4389d21de27a0c87b15b13cfe2b585b49a2f1b440df87330dfd27264e48d1705b53cf63f48e069e77026c1918e8d07ba3aa417a4f3985ea326417948fd91fa00fa79bc7b70fbe39ea79ac09b1e6711f42d24d4b9a96213a798c72d0df53cbe04880e69c030cfc7008aa89e5b1adc4f8c9f313e13bbe5718eef1e513c5e2b58c3c9ddf2b8c327889f11363bbc5718ec90c0232e473c4eef8db639e2773c4cf157923662b68ec88c9f193c35c88d915c639e43ec88a7105a3a3e11e838a91b7236c034896305b5236646c8e0693871dfc37148d991b2193c416838d1052225c74786051971238e4388ae291b3193c35c8041005e229c168838d0216180c471471d9a96222a327c2d10d7200cc018802f0c9e2ab41e688b1115a22cc56f86510c9a15b478b8ae3072a18644148843112e2ac418f8eee8c9f2b8c1ca861900be016402283b715721c7436188ab115e2b7c56e864f1052210c420883f15620c944288a3511b2270c525888b10e21df43c58ac915a218ec56084970aee111c38086fb099e3b9a327c6b9114e3cac4718033005e193c5718603072608f473c4f2b95c618ec794c87115913c9e3c586e08e3b1ae4019802f0ca219342b6871d115220dc78bc8a711c720d402280430db2238a38ec71d15620edc55c8ae3072a2b7c78b88c69e3721042dc4f17864a1ae430c8d0b114e20a4777c853146a2364525888b10de1df4772cad91d3308f43ba471d805e00cc328864d0ada0edc57186b91086229c41a871d118e342e3ec8e788e3b210c022804311520d1c186871d11c71b6c3fd46b980823a647728eff0d722b7c4718ab11a163c9445080b31aad342e4718ab11dde3bfc0198031005e0f346858ab51b1e17fc35d864c9a1721cc57148e39dde3a6435c8adf1e2e2b7477f8ee5158a194c30c804500821aec450889d159a1a6c2fe85ff1572342c78d89e911c627347928e8d154d3c9602d805906be177c7804f1b80b6016435786b10a9605a455e8aa70bb60d7c7804d0b95722b8c02f805b00b200c40178aad079a0e9c18c8d0b1e3629245258a4f11c6236446d89cd13d6258c35786b105b6152c0b48069157a2a9c2ed84d501d211cc04885a69e4706843714d0b874e0c647918aa90542342c16c895f12c2238c46c89cd129226240fa841f05e2168a791c7490e7a1d4c5688ad5157a1e2c23e888b1a6a2922685c1a71a162b4455e872f15aa072c790c47d0b4223764e988dd14121c32685c73b0e8e2b5456881cb0f16069c44581f51a16292a78fc1691d1a3c3e78986b09ddf3bfc35c8e95915a2b7a6b1c77d0df91ae677f8ee500823a5455c8d630d723bbc55880b31b393bbe7728ac50d722a9c4278a3311c62734752c6531d191ae66b18e9515723c5c56e8e990ca6186402d8059010a0d5c07886b90bba3c3a6b1c6bb1d2a2ae477f8619109e28d446c8ea5146e236c4f689611466238c4e68ee5158a3c5c56e8653008a0104566869b1d8e1ac42ff8abd1ac62ac47728ac51d32194c02f805b00b2168c2d08e8d012211cc55385dd1dde03a26b1cae3155a21cc55a8d6306962a9c6c783950b4602f416d4d6387fa017402d8031005e358c21f4ea5955a213c51988e3139a3a5455c8ee5158a3bfc329805d00b601140208031005e0c5c18f8ab10d76228434d843f0bfe358e1e58f151ac53a5678f8a4b11b228d474a8dc915593a5678f8a4b11b228d47728f1715ba3bfc74c86530c323a9433e8acd1d8e) (ReplayFast.packedGroup 6 0x2edc822c23d2041369e66388372019331e806902f169e412405b8da7208a2ecc21b900f1776213c51e89f3124228cc52c896b147628ac5148a35149a258482d8b33063e0aec5dc843d052610641ba8abf14e22a5444688b3177a2ec48498af501360bdc17a8275212238cc0b2815f07da25f44c18a4513ca23bc4808cc7007e203428e8810a12307143a59090a133425c40787090a7a11cc26a5097a0fa1c1c0a185a6a1272ccc3a5801f01ce01a416e81a10442423e0cb8195071541166d382bb17720abc149900f1776213c822900ca0bf007c2f380eea08b28ec5158a2915822ef43c5880d0f6e229c63e90449b4f40bc5a790491b4e1d2c82d8b33211e0e5421c905ea11f40bc5a78da720b62ccc3a59049157e29c4560843f02b6403c5dd831f109e28d45198a3d149a29644f9896112d624847198225044606840de81c505b20b7417b81190136028457a807f02f6243c01d8a3109de23c401683ad177941d63948bb49b4f40bc5a790491766369c83a8395076e10e4599905f977a417c5dd901f109e28d45198a4d14b225844b582d920b206840e2822505ee007c04d8af4a0ef0bdc0d081c5043941d65d98da7205e2d3c824843f02b6403c5dd884f147a27cc4908e33044a06848068a35149a27e445890771771336e66d8e8c9b4f40bc5a7904909322afc5388ac10e7e1d4c3a88bb517762ee44278a351466293452c89f9149625844e68da7072a0edc1dd843907722ccc5de901f00761e2c16d82d909de1b8444581a9023600b447988f1143a28c4488899f08b600042408e2f00fd369e8178b4f20921d4c5dd884f147a27cc490875117721cfc5da8499087e056c7198da720ea2efa6d3c43f02b622cc5de8da7176138ce00a801f15ea026c19580c89b4f28d452689f90f161b8c0d086e1146e28e44f68a3b145628245148abf14e22b0410d904b038a1edc6d3870d114e204424086530a921ac422d86310c3e267c5d78a3118fa23c4142802d071606a41648b32816f41242ce902f016e424c4168e33086e423a719c829205e1d2c5608bbd1c660eec1dc803b08c61bec3d2903ea12b007c26b5093a05e2d3c05b905b16661d2c04890490b3a02d400f908d17760c7c4288a3314b225ac17b81c5212306cc110505f915a402a05bc0b7086e41242ce902f20be02e2846c5e710d502de05b900c9c6710fc0a380b8842f09541c540b7976602dc048902f169e22b44588bbb17722ef43c5884f146a28cc5268a5913f225ac37181a1043a08940e2801f1c662bd205bd02f2092167439f87530ea22ed45dc80b7086e085c83a8bbf211a20b4847c0b9029a0e3283acbbb0f7e213c83a904aa11b2eec8178bbd01721e2c42781552096422e3db88a6816f1d4c5dd873f176a1d445dc8091205e2d3c824859d08320dd40f58abf152a408c5df88b3177a2ec43c5884f146a28ec5198a4d145629644fc8a2912d61b8c0d08db116660c7c17b82f5038a073410d801f016e04d483e9014a1132eec5d8865f210f3a4c4275037958221445198a5912d60bdc04885bf210e40dc5df5087913a359a618c845105e30c2842c1c505ed420e26a84d30a1211ba840c77d0e05359e4208d66a0ff21d45db507d8f821f0c83dc03f14fe0fb2824d049175941e6272860e9893312401f50778dc641d63c58bbc9acf323c6b388a6a09341248065037958240dc43b804d0d1e2eba839c8331d1d41c641585b6a0930b445de8841209141be1c69043087d41b60c68224a0d70b241c550698ea621aa833c8ef126a331c0d6807505b941960d082d8a0c720ec7605061907621aa82fc14d20bb0b441c65059872a10dc82c505b837e36c282cc2d90342087282bc225031a088a82ac875047a2eda829c6db0ade3b22828cbbd191e413a825ca351476293451589f914522824371880d0e160684825504f90822b044378871176e2ebc631904d8d1a229a825c293038a086a824c86f10e22edc5d786db208f15bc41a504590e22eba821c145023e0612820cd01109d40fe4378bb6a05f40bc421900ca07b1b84405903b888e40e629e84ce9e1b202c501cf0d140540de3458877175d40d651587b714121c3a819ce5d114d40c632985a2a05f0d24166902d83ae0c32815c65f0b4540a60e28d5d109d409e6a48a24a04b118c37d502390da2ef2810c3930716048c63a501f862e0c7c599901d876e10fa6d1cb1503ba2ed442b8a3b145628240e28da31b2a2efa6d1cb1503ba2ed442b8a37147227b451d8a2b141207146d18d971759406e01f8fe111c9368e146828b1082229c3418bb10d1a2ebc3298eb90c3e2ef23d7c7ab1b451eb63d680390f5d4066560888b10e221cc4378619175e2da45db9019020e318a80cc6111066405e11e8392a02b1e2c405880d0dc6150c1239013854600fc7f08958a0232e045de88b117721edc5cb8abf152a404458a873f0e962ed45d9878b0dc61b84384880b101a110428c8247054612144ac89a39482268a808c7b703962ed43988bb30f1620340f686e2a01f22b4806cbbd201721b45df500983be0c32661c1e506290c4e0a9815719850c2e189882d061536464238d90a00f11f44278e910b4d40162028cb0a007197435a90018a3216827ffc43508520c327fec15708253fee2a587b90f02202a7fcc8511fef34043864ff585d20b94096808a9fe7))) (q (q (ReplayFast.packedGroup 6 0x403c5dd80b7172e24841b08af5205e2d3c1aa8b331bee28cc52c89cd12d628dc51c89ed062e10641ba8abf152a2efc4598bb10a96224c5d6809b05ea0bdc13a89070cc2197483d49078d6a169c0af847920f5224e05b8b9711662ec42a5892106c2403c2f98bbd17762bd48178b4f06aa2ccc6fb8a3b145628a451a8a4d12c20c5c20c81eb157e29c44208e331126241c407880b114e092c3c08bb70fd22ed480a81cd203124865de8921201523d601689e511e925f66dd8a269243403c5dd80b7172e2b044598bbd1762213c51d8a2b145228244908bad13f225f4414882d107e2ed47fd909093f3152c3db880b0f022edc3f48a77176925f68178b4f201e2eec05b8b97109e28dc51c89ed0a9607ac56088a70ca63b1c35a861f02b62ebc63e82af203e368c4fc4921a05e2d3c8078bbb016e2e5c5d8884f146e28e44f68a3b145628a451a8a4d12c2152c0f58abf14e22b044208907114e1edc405880f0f021e2c3c9879105262edc5d98c6320b62ccc18f8921072a0b6416d81ad1272279447a802d0c62044c35b4921a0e610fc0bb81470be616e2483c6530d1a3b1c47dc61f175d23e604d831d05ee3aa42d348cd81220bda21eca7f007d10ee4668002816f403405b8317205e2d3c1b18bbb06aa2ccc4288a3314b225ac1b08af50876026c17a82f7087a2ecc4e68a3b1456282451a8a4d120e10d420c8375157e29c454a88b111662ee45de8bb111f223ec416883f071a2ed407987090902120c04d85a30cc230ec035806691f721445198a5912d6026c17a82f704ea273451d8a2b145228d45268961149607ac746888d157e29c43298661114e0fb4752897d148a404247cc8b1177222340e2874b08322afc54a87b711f2425c6798bb4887702dc21a8bad087620b4420838b20aa2efa21dc0b706c62eec1b08af5205e2d3c1aa8b3308760c5c21e8bb3175a24840f58d67176a23ec5df8bad176621dc5d7856f20fe40de1688a72a03340441518a4512b540565198a5912d628ec5158a0905ee1c3c04884730b7923ee20c88b111662ee45de88fb1761359e3a5848d0da230c439381c503ba40da47dc851147628ac5148a35149a25845258abf14e22a54560899d038a07346b3889d1d4a1e4c3c08bb718c604d48088a4511f6256c01f82a30a86203a808c79320cd3a9655f8a712031359e5608d6713f30a4411d903e933b35744284921a01a224e3db9050887b02dc18b8363177640bc5a78851146629644e6896b06c22bd41ba88932022026c17b82f511f2403413a8af501362eec4288a3314b2273451d8a2b141228a451a8a4d13f210640f58abf152a22c4459883f17722ef45d88bb5202a267409c843c91f307142ce882912422efc425873f11f1248620c8abf152a2234458883f1772425c5da4893816e0c5c1b18bbb205e2d3c1aa8b3310a228cc52c89cd12d628ec5158a29146a2934525836115ea07ac490901101360bdc17a82751126403420c8abf14e222c44598ea517722ef45d8889d0f164066406880b203215241d783ad119f0a8c01688cf12b5224e0e2809b0f6e3a945df88930b4e11cc38390749d4b3a944535011a02241265dc88b1201940f6016845b11e2267e518899ea0232eb405b8e3320193a4e0a686169c670c5c1b18bbb205e2d3c1aa8b3310a228cc52c896b147628ac5148a35149a292c20c81eb157e29c44598bbd17621e2c82887b7113a4064406880b075e0eb42a488ef805a23bc522895b0546369e137826d05e5248605b831706c62eec8178b4f10a228cc52c89cd12d628ec5158a09145228d452689f906c22bd41ba873f0ea208645da8bb91242026c17b82f5133a2efc4488e92933b167420c8abf152a22344599097177a17b4384878b08e640f2490c751016e0d8c490899d1179331e11d838a933b2eb439f8bb5016e0c5c1b18bbb205e2d3c4288a3b145628245148a35149a27e424c8419158226746b387b70e160734808499d977a2eb4023904e924322cc806443d90aa35e4719420b937a05be522899c816f40bc5a7904906ea02dc663882d1b4e2eec4278a3b146628ac52c8a29141225ac4e6904b087a10dc1c6816f20b62ccc18f83eb20de2bd404d82f505ee082c80648f98f6e224c84d420b8e960aec5dc82931052167420c8abf152a2234459883f0bda2ed484c90970416358c40643eb8242023a0b7ccc7105a412c21b838b05762ee421e8293205e2d3c8248da71776167405b884f147a27cc4908a3314b227344b58a3b145628a420c8375157e2a545d9905905ce2ccc18f906f15ea026c17a82f704ea07148498bbf10960fac39f818f0442005471980c700ea4224352816f177a24ac3c58a41101a23e43e2803ea137169c2398724a127106455f8a95111a20fc5de8bb50f16425c406506f803e039a82cccc7105a412c21b838d02423e14047504ba05e2d3c8248da71776213c51e89f3124228cc52c896b146a29344b0904b17661d2c82d8b33063e41bc57a809b05ee071411190591c66056c21f506f8e96007c0d98224a09740348178b4f2092424c57a809b1b4e2eec4278a3d13e624845198a59139a28d45268a4b198e20b456088b11166412c5dc8bbd176241bc719878b072a222c35485a2a127369c5dd884f198e007c806904b905a20a456088b1107e225c5dc8bbd176a1e2c82587b92123) (ReplayFast.packedGroup 6 0x41548b3cd8305b5459636d82330ee9458e1cb916182c210828afc39f22bb01ec16d515b802e07e28acc18d0dfd455e36987a70e01455600b84a6a2a71b4439686fca2a31e342a4880aa29f069c374514d8a62419a8a5c7d70e414526316862918bd451e03c8d1b1bfd451605680eaa28702446ba51418f3600b450b4c2f909230ba770c1a71dc144fe24d86ae9dc335f46c086e51dc20b7289ec56b0b8e44ee05685b8a273072461c51378c3a44d62a286aea2670cd442951318542107a897c0ad061d44b615089e4a257301c2a58ba2a23b1cbc3a0911d0a962ffa894cdad0aed3aae4298eab1465449e22381a11bad44960c68cbea24714fc63051218e821bf288fc2a1065a107a88ec72f0e8e2e8288dc53709214466368872f10721c8288bcbab222b0a8473151138da21bea888c8d31221443e2a584a4a21b015c02986b495932b24026510b8542276a884c45d0007000c4d0510790f221fc5f04915922a23f2882c629220711642bb5101975e19545d650ffa1fe0cec1988b0aa1ff2c4419a8b2ea1fb43f41948335165543f6585831f161929061cb8a40a1f721e443b8b6c8cd343ec87e8bd30cd22f0a87ec6590cbe2f0287dcbef17a219545f050f9845e1dda87bc52b0a6a135287ac5490a863182879c86f179143c625d84c1104d43be04383c305cd43b604d85a6a1d743ac586833f15d943ae195832915d143a65ad878516ad439e5f7861f17c143960a58184a1c71ebc01d84670e014386144828d033d437e0f1872aa1bb08f44b08774a1b725843b950d98e6e1c8286bc87321ab21bc5ba50d396062bfc7fd8af2a1a314ac2b350cf96063f1457450cd8a6a125a865c871219321bc5ec50c787ae0f9c5a550c1a1824316606878517f5430e0a88108a1831b845fd50bf808a010435050bd8f0a1b82850d0a1180e1e145fa50bb8a96005c25250b9965230147268b62a16f14e43ff90b5808e1a8234ec6db1f1d1a6634e80490d3142ce40a881b0ee542c643990af90da2df2856c155016542ae2d18ea905ed42a60aa80b8995732ac5f350a7859620d40c982e4a14b0b2c173402580b20092851d0a3161a0c8c57450a386720c8457650a18f021e2c5f9509f96ae32dc595509d95f2026c5a9509b833613a43bd4a598b2e04bc2c846b98d72190452c509990e2425e4398b6ca1271c8c39584b50ebd42463b989f30f693d5e3ba8cc3831e1c0265bc1a7199d29662fe864313e600ea526c8ed026e2482523c56d09ca17f42358590948b176c521c73b10d5290619681a705b128c61e88321083d28ae2ed8a1d8e8e21aa4f9c77304b21dea4f2c1690672109a4edc3d10642072c17989d99ade107a4eac6d308ce3d5a4dbc321039607e4746801a933306943714997908e330a4c2c839196d006e028801a8033014400c401d80a2007200dc00d003500660068018803b003400e402d930a00b2001c985000524ee4c2893a928b26144a248eb930a23aa01fc9e5007d23ce50e88f291ab287446a48d3943a234a468ca3111a124de5188936922b28c448a490f9462243a474ca3111d122065228880932b29144ed4993948a26da4a9ca4512a524d65228934921b2914486493d948224f24bbca4d13b1255e526897691ff296447f48f794b223da033c99300cd248e4c98922920327cc480490993e62752222ca2b088922065218880920b291c4404445932e1112480c999088923fe4ca844484f7255c13d40679212019a47bc90500cd00fe480803e91e723fc01f402d91ee00b2478c8f100592356479802c8007235400148d391a6000a468c8d1000541f63df907c9d3f0c8474f4c99801e326261dc0111875422619b8eb2939b1b4c4e64f4583263d127b8c5db1ee138ee1978e3a9bd30b3c6f4507b8f7229da661c2cf1985417e1b3905ea013211c8044ff386963fca6f0c6d91bc1029e00780a6854f01541534cb58dae32d2152c055054905ae029816a82db014c0b6407f800e01fa151c055054506ae00481aa835b00240d640a5801e02920e8c01103a1073e00881ce83a700440e9448580261212243c013090d1176005845c88b7002c22d454d80ae153265bc6d9196d006e002801a8033001400c454f80ae153a00ec005003901f6003807ca0eb1d1c831431390760c4a839c3591b61416e1aa905a9deb174c77a4de58e7a3792674c84519d1159e02f85668ad3017c2b4456180be15822b2c05f0ac9158e02f8562857f017415f42bd80ba0af2161c05d05850b1602e82c48307016c0c1418980b606220c5c05b031509ae121826a830b016c0c242c180ba0b020c3c05b030d410e02d9042a0cf140c27550598e9221aa82ac169065e1082828c1310ca2413e01c83cca097007c077504989ce183a817c4e70ef1407e247872a99731b5c3f584e7197140662738772a02b0714629501189ce1b5c3f58772a01f139c29d4fe1816216fa05bc0b707ee4032752d03f177938ce28386129b47007c0784d8b838a11cc3934d67837a0892679c8451b15318e3b6861494730b644b1ca3912c529fe4228834949706f437e4a3785a23a3a507ca4d141d28a63818a09834234ca4fcca39146e214a4e6c7a50ee6140c37d496b82a20e324b0c7a10f4600ea490cfe1007d02de05b904888bf1294253844108bd241e13c827705e502de81180b6912701d41d782da816f)) (q (ReplayFast.packedGroup 6 0x4cce62789e8a66315d4250532f812e0bd2996c8531d233a442d2532b8ada16621d9c3b3265323544bd53279a2615ea992c2f52647350416d444388861372990c97505ed469633091a4a63f028c2d1531d94664c6e62782f6a63323544bd83b0a62f1a4c3075315886e086a66fcc9519bd4c4e0e5832913394c462e380b0a61f0a0c15f530d879e4c2e32988a6a613109408a841ea60f0a64483880ea60b13d427b8576a6074c042108117022615e2980c11d25ff04642bc52fd8ba216e297dc7b711294be614c890710194bde32a8eb8a5eb152c35b52f380e60b6a978c23b0ee94bbe1ee82f2a5db0b7436f857ea5d7069c73a52e982ae05441c752e782d210844c58d6d1321263e4d8898ea31b069c8c682dca5cb0884112827f05814b8e4e4857ea5c30a840fa52df839607d296ec0b10092124a96dc8630d9d28c61508a30a5b301e47418e8ca5af069c15092831316107a96ac0f101da4b4e0a38186a253115c8948eb8a5a305a46ff92cf9b5a1ac2966c4572597069c7e752c98e761242963c169258b0e9c35b8ef711154b0e8d081a900f6483622c920ca5833a3463c8dfea57f14c430a52bd829e104295dc14b030d4ae63cb92b78752222a91cc5c124714ad60d486e2a5671e9c3d2803aa563021417348dd91ba1692957cd2109494ab60e5809b08fa005c71789d313ae2534491897503f2032420e82f8a5571d3426b52a98a52125a953c481090630e2950c26125414a9603c89c90af54a8e32e90eca543048c1e6529f81362c2294ec12507214a6e1c6825707254a6676f8fe7039627dc1d38ccb189e1c2c17b82f3252f04fc83e52958736442a949c80b252333ec428427384e608a2947c1bf0df94a36150880ea517069c9415253905e494c37052899d164a1e6be8a2482c70eac0b18426a50b0bd493283db12414a0e7de86e2a503101c1c5527f837e1e9c3d282e505d204b401d527d90e631c45b7527b881e02ca8a5c6d7229549e61a3830ca4ef004c62f9268a4eb0e843129182a4e70d5c6d8527190821a54937c7f3114d49b6036862b1be149ae0a680b0a4d31484933c143186d499617a827505ed11d623a85a4a4c7077c1a88220a4c301ac16d4a39874e0cbc51c4d598b2a165c0988d58998b43bc662525f8e96497600f84d2a4b71f5c39152598b76495e29a8492a4ab14dc2495253888e1642798c4671e61494602b8051094e2aea927c8bb1725326e03c8df719360b6a926cf5f0b45358e0d08d62a49701cc46852499246275a923c78b101545161a591449bdf0cbc6f75245895a11aa921c56d0c761652338c9030ce1270e0d389c2a4833d74405523f834e07da91ec05700aa203a8bed17d034e2b3a91dc453094148e62b58594a46f004c00785a4a46b2484919c8e5003548c601689bea38f1b448e3522f89ca158a916cb8b1e2e2e0a915c5d50c7615b48d34c3d8b9230f2914c8390e6a21aa8e4c2cf2391489e138827703f1489619c81690849488e2b785d122e9478e8f18774a443140c235521fa21e166290ec3752162486290dc8b71825486643c8c18a42f0534084521588fa1282909c8e911e14846213920f91c227d28f8d1f1094148362288c56a4171abc09d86b6a413152427e880aa40f06848b9520588ea1682901c16702361ac2900c46523f947fe0348598a3fb15ac2e18590991b068464651d1a3a205b28fdc5e7143947e63c8880aa3ef1bf4380874708d147d66cd82daa3e715ac2b68668a1eb015c87a51f199de26a28b4c32f22d1290e2f38a429de702b42e98ef2948b20e4522511f872e447a8f7c5290ac947b68618614a3d7176c8d351e99fd2443c6f351d5a3aa183a8f3c79f0df547960c78778a3c7063c37e51e18c5a477e03d85789a8721246a151dd872e41528edc54b1d72045c35a51d98a8e1e0c4054d4f838a353a8ebc017094547560a88614a3a705ac8e8c8f31261473e35a84f70d6147360f3872aa397024406351c983c20c32887c12101112a4e009800d221e2a4a629c1cb18a5471e3988cf29c3b452461b40a7a342029a1cfc39f1c3947160f8870ea387006425251c18f2e26628dfc5010ac146f61cd8169084146ee556804ca373214c51a8d13232923ee31588faa36f15ac2cb413d815a21241874065827a019407e51b5827e04e406451b38286197461b49dd8c6e23544ee4cd399a60b6a8d8c965135e128289ac62f226946be03085a2a35b24b461b816b235714fc35a51a9909202b46dc4a65800e001453280c6a27b212489e51a788ca16428d2c1390d61468e0b59002a27720f42b785d3227546860398578a33f148c2d051939242464c61b519d90721caa8cdc473094146664908c37229237c42bb845908a223b4038843aa32f1cdc6795195924230dc8a48df100ee01b48c9c8ed089a10ea8c8ccab17d1463e8a48dfea31b259c6bb8d2312ca26bc03c801708ae320c6ea86ad094d462e3688cbea313248461b88fd11a223b48a4844ca30f25240fa5169872e45a28c2cb9507a22d8a8c1c9c90af146060f7870ca2ff139c3bd517d80a201540fd517b84e209dc0fa517990a628d4689892111fa30dc4769149089a23448bbc0731be111362268576814f0bd44838915014d45d6424913aa2e7111c380517195622a9c77a8ac4a2df115c374516d8b9e135a8b5c80d10160a5c87a516980f2) (q (ReplayFast.packedGroup 6 0x52ae7b28ac515c651c40218041008a21c4436887315922b9c55a86790ade3294a54c8411069529e1d38c9aa94b0b2478c54a395c622cc7834e45954e0c5c19b833f155a2aa40df8e44a943146c292880aa93f37ec55e549d803a032aa4dc2a1084d526603c8aa6a92f1dfc73b5495812e057c0645493900e108aa48c24b083d523e18a8207061d52364278c9d0dc94106820907aa9171ab42135489888e11942bb8ac09b7f36fc2bc54878f0a1b8aa42c3a105b5520e1d78d32a903213c56f547f993a494aa3ec3a705b551ee4588ab8a46348c42a7547980860104022862b0c4a2b3433e8ac8a8ef010c02080450d1a1a0c564861f159951d6470912c9cd7219c73554739a46386aa38c6db1c0d51be2a5845710164a1c370546d8c5637b2a35c7d915b151a64f88eb8a8cf35f44e754658f6e1fa4406878115b1518e4388ac8a8c337c403480b901d1517e2b688349a7b0f3c69e545d80b601640209454a8b7017402c81df069e088a3e3c3e90f8e2252a2cc36101dd515e0dc86fca8ab02e4077472990521ca2a29c847106951466778df4a89f183c564544d810a1652a25c1d9043d51264a181cea03b017402d901ca88f0fc4a228121187d51161a082e6a88728cc62782f701420bcc09f8a3b192a1c2c48392a691232244339479990de3524689862b0aee468403d8799111551065a48b7d1f5a2dd2a1cc2e905ca04b4a1c543f85920b94a1ec3bd077e00eaa1dc2cb0daa0ba417286fd0dfe04b4288943984ca00eaa1bc8d7144131ce36d876904c631cc81054358e7a3442a19c82d071a0e4c0988257007550c61ae835f004150be150885119f62032a15c56b285550b636a8700a85717142c8542990da2d8aa13c513026200eaa12c2c92561508e08f810aa84307743914e5b8f2a396aa0fc95d054550760aa80b0a83718ec91c541997262dec7f68b608017002c00486e8a82f211c0f28722942f36046a48d1306620e9c9e691a110de34cc9c9915d0f33093c62a84fd005a285c3cc541590a2327471e5413810e042a95fc56d257e379aa08c07b281a36b42bc540f86320bca9e7c5490c524f3aa06c1670c5a1ac2a05c83310560c34188940982a602ca954c4d72552134aa03c12d011150163dc8b3ea803500417982f50396026c57f540396162cf45958b41165e442c596540199022f1a9ffc4c11bb54fee02e8059043e21a410d53f7853e31829d9c1a92765121e2238853147a27c46bb8a3319de28ec64a894d146a35f42ce8169017615cc352884d150e013c021804114c201142cc859100d217c406280cb0932026404a93f7159219542d090031d424ff427d862108b6266c4d089a311d6121c9e2801ca7ef05a44298a3d1aee111c2cc8069018a02542ce884d01761a942c885f1093228cc6778573150e29849fd8ae70cbe4fda9fdc4470b2216640b48853147a35dc03480c5012a167442680bb0d4a17c424c8a3319de15cc5438a6127f6194c9fbcea109f64fdc9fec4410b414fee6f380bb0b3201a4703910f018a026c55888430d394fe60218041008a15b42d0865515914fde001845aa7eb1fa439053ad80f205a49d680cb231e239c00e53f3826204941c7529986364a62961d2c30af14fc618f809b11263a3417a9265265a0bdc93b870724114fbe288846aa7db1ee47bb4e2988fa38a477653eb8bba02229f4cd7d0dc14f9e8a888eca7cb111c37053e38bba03a29f0c50309d14f7e12e82c0a7bb0cf497353db93f2262a9ecc12302114f5e0958184a7ab0c7c69952678a36499a9e9c6d7107e1caa79dc65f1e754f46422872a87c319bc1f08894a79f197c35753cd874e222a62ac45908a231529e5c6d70fae1c929e3ccdd0902137c48053c5a7824f1c8bd93c4a793169429085a2a78f266462b53c5a27230dc0fa824b18bd45ee0e4917b0e154f0e04c85a3027603120f9c1f3018d4f060d28c5699370cdc64d53bf87fa4ef61a4830aa777026c0624d1f80f2347a9dcc6d70fda4bc29dbc3951a654ed66be8dfaa7670eb469953b1829a02ca9d7c14d0215347e22b8d1f1c114eb61d181a905c14eae23e93a98caa16829d3c3a71a6510f621e83eea74b026433585a2a7470a6c0d281f4a723005c9c853a1872e3f9a9cfc0af06294e761d7807505c14e6e21f882311794e661fd80b2a72f112c372539582d203129c9c8831ea54e4623b84a2a71f1a346f3538d8caa168a9c5c47d11b94e263158576a70f139c3ed8772a4c71cf493153858c1e14e43b953838fde1a44453538185020b029bfc815114d4df60568d92a6f702b42e68d7ea6f3101c4535377862a0d2c05953759406203a9b9cd4913113cbe79785a4a6e324fc0e7536f84ea09b420f536d9a26320a9b5c1691d424da635b851b0a9d4d9e23e854ea6cb0f3c210536385424d862a5880ea6bf219c073535d88120e2a9adc3a305b24d66123841ea6af01cc03352f580520e9416d842702364bd41525355874a059c9a153538fb2231a8dbc5c7236d4d4639c8722a69f08ec1c9534da42600629a5c8f1269324dc0d65347851e1052711c3191c454d160d18c56a2bb0e948ae534390a635ac210534182b603a270cc31907a2386299fc73d10d54cf61d38c9aa67719547465339874e01e43159182a35719748d549c980f227246ff53378f16222a8c6c07923194cd60e5847d11f1) (ReplayFast.packedGroup 6 0x26b47ae81fb22aa1b7c73152298bbe48a2a76cd8105c14d9e543804f11ae26fc9b385a0a9d711647a954e9893e032aa73c24b04a2109aa72c4ff09f21adaa71c11d18bd53861979338a9bf0d4c05954dda8e2010c020804510ee20d4a6dc56d15915366a388f94a9af0b1c93c54d5a8e2010c020804510f221dc55a8ac929a70b342b78849106953463c58add0e6a3daaa67c6e3072a068417254cd86762142a5dc78f11d9528e19081cb0e1628344ba92ee9f570e541cd8faa9f630104017823d02113cae2e385b89d573d940198dfd88d650aa181cae306063ec2351cdfd1c010c0e77f805b1e56017c1818ac10d462af42ea86cf0ca622cca5d8ab929463aac4598ab9294622bc56e805b1e56017c1818ac10d462af42ea86cf0cfa2274a388059008a00cc267844708ca13a45689091282a2b62351cae30d463c62a62c117084139ee03482db010a2ab2351c6a31dfa2b9c45594bb15be213c51d8c95299a531441f8e7aa99b0c0c5608ae32997010c02080450ada518aa62d4711d91528e1818ac100b6016418b833d06622a9c55685d91e011a8e5718e790d462b8c4578f069f2b21247ca46a386062b043db94c7294610643518ae705a25312a5dc30315822b142e094baa98b51c4a6288352993210456254c7808a00cc2b684e91dd153164558adf109e28cc6778f2b06062b04a38805f00b620d463d884311322b5455886cf08fa17647178aa6a987050c61d46a395ba1edc7958303158251c402f805b0082011444687bf117e2b542eb88390d9e530c46c86a2a987016c795805f0d9e0c0c56094710ad619e441a9471008a00cc84d54c18ffe1dd2795c3031e562b02a5fc3f120390c0e57183031e0d52f64708426a8f318cc2298576a8c34d6c6304f87888e15f2471c05b00b200bc04780f091130d4c435430391c602ec5719471115e22cc4558add15722b7ca5f83030c6a18943199479109e28ec5198a3f1eba313c67788e11f0e2b5441f88890b4616949e4847328c2050c09d94bd05422aa4a5c81c503be2ac419282f8a97b20fca328423084a53144535461907e223457186a5297a19cca3289e1114e0f3ca6048899f0e2b5441f8ae311c652fc4558adf115e2b7402d83030c32017ca3c86cf0bc62af44278a3f11c228cc6778a351afa1894319863511662ae444680bb0d4a51c40278a6111121edc8cf88a7079e5184a5e94c113c219cc2d084730e42530c46a893102da108c21294c587360c9455a84071561530e1d487931bf6107c568833b0e662aa2a60cae30d4a013c530892b11da05b41d48422a97b2a1c0278a61296f0a649fb546181462ac42038f1891133e1c56a883f15c6238ca5f88ab15be22bc56e805b0606186402f94790d9e178c55e884f147e23845198cef147626bc7ae86250c6618d44598ab9111a02ec3529471009e2984a2d88ed11e223544f088e9126251842d0847308f252dc051813f026e2ac444482a11552077ca5ccf3d0e5522264068889084552de41f8ae30d4a2a1c027816d12420a64a32880d114e22241e78422a8c305042cf86730a8212949468018a8b71e4c14f880c9f0f2b8c47194bf11562b7c4578add00b60c0c30c805f28f21b3c2f18abd109e28cc6778a3b192a189444686a508fa37d42d281410e122a1c027919f0f8652ba77cc3cf1df1357e2038d5e8607238ca5f88ab15be22cc55c88af15ba2b8ca5e8447296e0c0ca5c8ad48607518455883031552516c39f87331f0e2af2181d4611562016c02c82a10676213c6f88a3b146601a47ae8cef01d203c4437946501220c0c56c85a508e64f4aa30c59d00b6016402082ef064a5182a5bc8e3297e52f422388ab15be22cc55c88af15ba02ec57186a5009e298435e85e3157a21bc2298457109e2b645688a35146628fc6898c4f19de23842bc8873296e2ad456a883f0fd2229c1e7840715620c9498194c115520a8420f8425074e0ea447888d5121e24c403e816d027646baa60d4710086010402287331a2e1c8c8dd81c5281d52fe56285cd297552f64558f5315bd52de4558adf11c6111ca5b94bb297352e442754bb80be016c5628f650d061b3aa5cca3319de28d4689805b00b23b9c2bc85a500d2024407454b791562b7c4718a8700b601640278a610b9a178c4278ac5157a28d451d8a3308fa11246898c9519de16842d2857901220504030806901ce3374386913918762aa41a78ab0a96b1bec380820f0eb934d623e8d35135152ce20a94b1832a0e4aa57c8d713ce19ca77cc41f080e3be299ec07905c1467e292919e9c8b022c481c1b905d5238e7228aa715c61a94543804f0086010402288e3159221b4439886f15ce2ad456c867d116622ac55c8adf067a264499e8a3b14662ab464a8c4f19de0b24a5794b11562026c7469265190a4f240a1889192062242a58c59d0082210c45387b70fd22b5438581c501660c52a57c3cf080e32145584a81802e0ce4540549f888e1bea722cae31c8a3ec67d88ade9b5f111c6d74e45954e3914568949f067a528ea518ab8a95718942bb549f9eca2b14571805f00b6010c020804510e221b44298ac915ce28d433c88af1afa1b3c56e85c90f16527a722cac5154e15cc57194710086010402294ab1c8a21c44368ac915ce15bc42088b315723e3c99e91ba9f3751c4308883505923e6aa56c1a103ed))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac64141d39dfa2b9c0e98ab129fe0c0c5668edb157a071441f9471196e1cac391847314361ce439a8aa915be071c00b8855147628f44d78d77094a128c29f844b012603240b4947a81272a1c0278a61012e024c61c4d2586062b342b593f91589286e0e294711dfa2b9c41f8cb70e5611cc39181d3156253fc1818acd1db62af438286dd009e298456e854b1a4a262c4f68a271a522b7c3af885103d628d451d8d81135e128422a8a1b15b21dfca4b92931022091c13b81d1127e24f449a8c5f12b206ac0b292f50545286e76d8abd06062b3456e854b038a51c477e8ae7107e32dc395847303a62ac4a7f8d2915be214451d89af0942115c5608f65008a00cc50d877d1de31dcc3ba849109d215ac3468fb10c21286e77e8ae70ec23b6c55e8303159a2b742a581c528e220fc65b872b08e6074c55894ff1a522b7c4288a3b135e128422b8ac108aa112c5198cef146a360436e87230ebe07ac6928a270e0a2a1c0278a612526204413b8a1b02be059475592a3158a15ac0e8893f18be10ec12492610d3a2ab2755ca87009e377250dcefd06062b3476d8abd03a62ac456e854b1a4a27b45138d2915be0714a388ae7107e32dc395847329fe214451d89af252609dc4c584a108aa286c55c8a351afa1b74391875f00ba016435a8653114e10b4791821a817f0c0c5668a87009e025c05f86b529423776a1b87d4943720445738761107e1c141818acd009e29840b4829f0d6a1adc32994a1114e1f541e78a1b29c61082694cadd1a4a289c76d8cb71a5253445714d299dfa2b9c0e2883f28e21c8c39e8aa906062b3455e854b1f8a3ed2692c303159a3b6c55e854b038a51c477e8ae7107e32dc39584730e46074c55894ff135a35b42528851002e3bc456f4cb79dfa2b9c0e98ab129fe3b6c55e81c50dba3d9441f8303159a51c402287b70fbe1fa456e8ad90a961dfc4058a271f7a35b465b8e0b10a22aa45608adf0e7a3aac2488726996f005c1818acd0a96010c02080451f7a24744d689d11ada382c8aa88511582111c56f942b158a026c9c680c7159201a499541d39dfa2b9c79e8edb157a074c56f8de51552005c77e8ae7115a2ae41818acd038a20fca38872b0e4611cc39a8add0a9612944d68a2715c61e2c7e241d3859e3bf4573944f1a52074c02280430082349455c81c51dfa2b9c41f83fd061a0d048dd944f0176360465b8ab5086a3bf457383fd107e0c54a388041005e0e3408594d3016532de65b8ae29a4b3b6c55e81d3002e3bf4573944f06062b340e2883f02d2215c51a8a3d147e36046bb88e1019202446928315079e101c2108ab507362b8a692c0430082011416382cd2376290455a41d3859e2aa40e28efd15ce20fc0e98ab912ff0ff46ee41d3808a010c0208aa91a4a46ec77e8ae7289e3b6c55e82ef06062b340e2883f0e0a2a1c0278a6102d2215c51a8a3b147a28fc6be8d811eba26bc6bb89f111c252e418a8091019238eca6c827503a624fc4a1893d128225644bf950102860fbc01f83971c221494290851b084e38b425082a52412317aa80c303159a013c53086b5239e127c47881a90dc9536677e8ae729720c0c56681690176010401791dd08422ad41ca838d021602cc2b794d8a9730c0c56683cf080e477455a4d259dfa2b9ca278303159a071441f8d250686024418683cf07fa2ae44288169147a28fc6bb88e1018a1084034839505cd513e18b833f067a0cdc5548ab9155a0ff416390089db7071476d8ab10d47513c56f86a306062b34a388efd15ce372c56e944f15be20fc4288a33147e33bc47094b92a020b3c0488315079e101c1fe8ab5157247740b48425155a0a846928aa8a97351c477e8ae7107e52e2a27d4711dfa2b9c6e58add107e0c0c5668043008201144568de50e762ae4554872305421edc3f48ad9059e1dfc4068a27145e3ef44709225079e0c341a389c323753b6ea388efd15ce071441f94ff1db6513c4b98975121228fc4288adf0e7654043934edb9dfa2b9ca7f9471038a372c56e883f01362b142468ec50e4e1cac56f873f0f6e1fa44288aa915b228ec3bf94971eba3b6aa27cefd15ce53fca27550188e612342d28ac4a9ff0c8c19594659d2a2ae2a27d4711dfa2b9c0e28dcb15ba20fc382926505ea513c1e78ac128ca2b7ca808851146a28ec5198d131eba33bca7f8ac5091a1c9c395873f0f6e1fa45548ad903da1dfc40654ff86062b34543804f14c2168c9e4866111fa46544a081a503a15196a388efd15ce20fc39d8f3d0e45513ea388efd15ce20fc17a83cf289e0684a328adf10a228cc67794ff1c0d5196a388efd15ce372c56e883f00be017402c85db0e76135c391821f115a111c5548ae315720a843c586e1250e5192a27d4711dfa2b9c6e58add1eca20fc1818acd00be01640218041008a00cca808adf1d8a176c39d8ac509ae1354391889d088e11cc3f48ae309d61e2c37389f719de4e349fc944eaa0351c477e8ae71b962b7441f8851146633bca4b8ad929ff1fa4453872b0ca611cc24690ed1589372e41f87df1b9553f60c78c4699d3024404d8ce9158953ee02e805b06920fc421f4f0580ba016c02c80ef01e2024473d8f0505e952fe1a094bea9f3068473b54f788d6166aa7ac33322e153cea388834a9e3219c18754ef802e0ce40b482a10a961ad44f689ef1296) (ReplayFast.packedGroup 6 0xbac1b8839503d64d0c2138d2504de0f6c4ac8d91924234c624192a2987327e41818acd15c63bf45738841106e2b7c4278a351a92210c5588323158a160c56e83b11c7e30e49e686e10c32121a4fccefd15ce02fc2c18add07622b8c7038e3f06062b340b49471009e010c0208a61008a34c441a94a52376069c0d4832f074e3ca473086190c5e18c462f895b1a4a262c4b18d911f721844a3b865313a22b144fc8adf240a3dc455e4e61874e0c0c56687d9279a294c52a89f111c210841e7930b0d6138fe1818acd00860104022856b0ada2b1456486551152187c7508ade9a63160c56e8efd15ce381c3ec83b128e20114019877d0ee630e455684e928e215b47c74c398b062b7477e8ae715c622a456f8303159a213c51f88e1146a360419e87950f2e05a40278a61034e0e9c4498c389a4b1084213826f054930e6210842718be09bc4ad82a48763160c56e8efd15ce2b8c4548ac106062b34315858315ba3bf4573804f14c22b7c4278a35147a344c4f883b10f2e1e544588ab90d46317c4de8c8326d51a8e19e864f80ee37c21d8c303159a213c51e89f1146a3524689862b0b06013c530946d0dc61b844458459049a21cc2bc8dff00ee317c46a89bd12f64dac1d84583817e2b54571878b0dc2111c6b281a106062b344018efd15ce51c402f80590c9e2ae44638f65106e160c41a86a31552276c2c88ac128da2af43a984d693b7017402c8e6a8d47069c1508aad058e0b245588ab50736276a2c1c0bf15c60c0c3c58d650dc2200c32788c70d46011424b8303017e2b54571878b1aca1b84401864f118e1a8c5628f651572111c0d080bb00be01640218041008a160c8dd8edf155234c40e28c391cc213445588abd01364e2a61cc44710c61d4c7738abd0e1a115c5058c391581160e41980bb00ba01642c18aa906ba089410d8863038a3b9c3868ff5141630e64848d248b070c0c56681690176017c02c82a10672160c432834709a22ac49568abc8b0720cc17282e9072a109c7fa898b0b0627447738d248d473d9422381a101760c0c566805f00b238fca158ac128da2af426b88650ea62aa40d38aad05963fd2327cae30f161b846b28efd15ce51c40218041008a22b456f884f146a3524351888b10e221cc1ca824d15922ad41fb864f18722104346856f0c223ee441a4c3980b6017477e8ae707ee10fc05f8ad515be213c5198cef189e28ec7ae8a351b02111c40186dd00be016456281d318722aa43ab81a709a22ab455e94bf08fa38bc5584c3986062b34027804300822984022835529f646ec9f88ab08d473bf457388ad15be2b8c3c586e1088e0c0c56680bb0086010402286190c5618bc30f8ac1159215b42c8859900d239e42f884990d462ab461c80b3065636745584e79805e21043468f9b011130e61818acd109e28f46bb8a3319de02ec0208ac501663674558809b018a1aa474646a395c602fc56a884f146a360419b8893276628ec64a878b0dc2013c530802d13421a8c61c87090882116a351cae30f1602fc56a8edf06062b344278a351b020cdc4498a61009e4ecc62f88e7003a00b44d088ed127a28f46bb8a3b192a1b8454387c30f822484351815f08b6032422080971c03073c3864d91950e013c530832f074e49844498c569a631b7402e8059005e00cc10f93fb0ea62af422b8ac1011253da61cc0bf15aa0c0c566884f147632543858f5d1bf6202c406854304da1a8e1818acd109e28d403c8a3d1aee344c543804f14c23b7c37181a9231e4654473815f2939074e0228496817f2b8c1818acd18722b7c05f8abd0d461cfc554833f0e6e2b744288a351a26074c5608a87009e2984315878b271211642288e7724da37c403b93c09a53065c674c18d1fe91a8e61c81d3017e2af477e8ae701761b7479e830328e2017c02c803319e617b423784d683a702fc55e81d303ca1a8a0e9cc3915be02fc55e81d31dfa2b9c55894ff19d24c7477e8ae729fe214a65bcd3105ed30e605f8abd0dba3bf4573883f28e200c4019873b11521ed470387e90eea1ece0ca8722817f074c77e8ae70f662b7405f8adf18722ae465b8aa90e7a2b8c73c883f28e21fa47814cb786062b340b4854b009e298419c8017054253bc0fc894f129a252c6bb89b1131a289c0659155094a27949128811101e046422a825104f249da61ccefd15ce3a5405fc3030f6621344638e070dba213424c87b318721d7c56e8ae30f160c0c566854b01763bf45738cb7156253fc4298a3b1eba4a4c4088271017d32de3f4883f28e201040ef83fd277e1cac45385b3016502fe3b087b315ba1e2c1818acd0a96074c3828efd15ce53fc4298a3b146628f44d78c4f1aee27c465b80bf05ed32de1818acd094a148ca4a8eaa98731ecc56e8ae30f161b7401880330f6a0c0c566854b09323d9477e8ae7107e51c40228e0110ae28ec7ae89af10161edc39084730942115c560886f1de22b6250dcfb11bcd1ece1818acd1dfa2b9c41f80bb0dba51c402e80590fbe22a456f88b115722b8c19e8857146a28cc6be8d1319de30e455487390f661c846c88f6b08e61b8c0d0822506da0b2c65b8a1b158132de6928c7a98733bf457388a915be22c455c833d10ae28ec4a68a351a262b8c3ef81d3002e07dc0d38aad18722b04439886f156a2b6416494c718f530e61818acd1437)) (q (ReplayFast.packedGroup 6 0x4a5a727c31706c22ae442883a7146a360473d4e03817e393c18b83611572532c7018045008601047b891bb06062b3479e8ad500fe2b447b393cd0b32165422384650b8e2af44298ac5147628cc23e89af19de12843538df49c9f3cf456a8303159a02fc03f8ad100ba016c02c80f1044a171c2ee8745158a2af4a65884f15ba11f451d854b135e12847b38e4e9ee302fc03f8ad1037e0b2c7b88f9b810a3e261ad82e89ee301fc56880bf037e3cf456a9471154e532c4278a3319de3e2437f874b1ee13e2603f8ad11e7a2b54a658aa7109e28cc67784651ee32af4a38886d1f1e2b9c421884115623cd45624f6b90821a7279ec0bf00fe2b44399805d00b206cca254e1f837e387a794c35505c93bbe0d986fe9d5b20fc41a40bf955202fc56f8ead15aa3b94558832910a228ec64a8eef1c9a3b94558832910a228cc62781cb1e4a3e245624f2588e601fc568805f00b211f455e8465099e1774782ce2b154d3bbea6594711f813b9676d88431e0d3b6e03f8ad100860104022886f10e221cc56c8ac9156a15b41668a729d5b01fc5688043008201144368ae7107e21bc438887315b22b2455a8e858ada40da05fc0bf15510ec60cb8834817f01fc5688ce7157a02fc5538f07115222b456e8ab906720ec2735c70f18734c8450645b18e5e20e4435409383960c0c566854b002e252c4b789ad03f20bdc8aa84a5052e110423d809287630c0c566854b002e013c530816905423f145138a2d145e252c4d689f111c207e40fd9155094a1adc35a8427084a058c13a824d09f649da05fc0bf1f922b7205fc0450086010479291bb0bbe01fc5688ce7157a3d941818acd0a9639a41d3832d1f8a289c51289631a924f341d88e7b0b2901fe0218041008a02fc553807f1d0a16c479291bb1872293c7728c3914a23d745278fbd00fe3bf45738ae311522b7476d86dd006200cc3da8e85106e02fc5538303159a51c402e805906ce21ac3a9873d157a2b542a586e31ff6202c0d08ad90f6e397c10d4c39808a010c02080bf154e01fc2d88f2523763bf457388ad15722b8c7428e6b106e51c461c93cc8b633bf4573807f15c63b6c7428837017e2a9c1818acd15823bbc1af886b0b622aa43a98eac8b6302fc553807f1dde0d7c77e8ae715c60c0c5668ac10c5622b455c86dd006200cc45487b515ba3a1473594710b62321c6be8a51144a4cdc4378e8b072a2b643db82e51de3063c3ba45b180fe3bbc77e8ae715c622a456e80bf154e0d7c1818acd158218ac7428e6b0b6228946a494cf266d16c603f8efd15ce22b455c88a915ba0a8441b8ae31db602fc553835f10d6016c02c80ef1d0a39ac1818acd28e2017c0228e63157a1cec3708447099e20d42d884969ddf3bf4573807f15c60c0c5668ac10c563b6c4568ab91d0a02fc5538043008201148dd88e3279a0d9c5278ee5a5162aa276dce8500fe02fc5538303159a177c2f38ac11d5b51b455e4e8580fe3bf45738ae30f163a1274ac5d3017139ae7db8ae29cbf06543ba49f9a6520ed223fc47f0e1101fe56f80bf154e0c0c0218041008a2b8c4fc88030f16231c73591bb00fe0c5c1b092eb155101fe0228043008239ac8dd830313f2200c4638ae30f162b7c05f8aa71dfa2b9c36e8acd00be017402d8059009e298473c83f7087e0e54a408a35146635f46a48d81189e222c371862b0c5e18c40d081a703521b8456088d51552111c48882250436071474a807f1562397c3aa81d31d571774267407f863e0bdc16d806100fd3a5605f8aa72352171c5588ead1e0939e678c8ae29cd70c0c4fc8803118e2b8c05f8aa71dfa2b9c1ab8f1907ee4072730c5dd0b2938fe03482ec93f32b745718873156a27e440a881b28e221bc77249f993f23bf4573805f00ba1df43c2946b104d27e656f8efd15ce22c455c884f146a35244398ab513f22ac442182cd080e3494437888b1f562b624fccadf1dfa2b9c4588ab9109e28d46c08d491afa02fc5538303159a0c944fc888b0c3218ac1d886e11582111c73d85989c0f028417b49f99dfa2b9c4588ab915be0c944278a3510e62ad45198c4f28e20e541d38aad1c0e2aa44fc8ad5107e1f7c39181c51dd6423a703cd7d017e2a9c02e805906b63c8c1124d25a8e230e61d8883493f3072c7fc8473039628cc6278efd15ce2a1c027804300822984022887128860bdc5648ac50122276e2b78cf68b07344c2bb448786b617740428da2817f02fc6438a51147628044b48efd15ce1b741818acd00860104018804500662b8c4278adf1eca22a44568add0f6a2ae43c5848723760cbc1d393cd1fce4ce41d882d905b62aa456081a100d2276c2ca4487915a2ae44398ab5106e51c4a528835076221bc4458ad9047a3eac44f877487630c0c566804300820114315861f29b62b0205fcefd15ce0c0c566858315ba0ec457180bf115222c456f8ab9109e39dc19e8a3f0f0a238456c8e3f13f22ab42438ab5237a1a741e888431561121e1d88efd15ce2b8c05f858315ba22c44548adf06062b34a3889f9155a2ae471f948d067a0b247778835090e53224fccab9067a4e9c57140bf8b062b7477e8ae728f606842c180bf15aa02ec77e8ae706062b34543804f083205a44fc882d1082210c41b8ac515622b7c191809b109e28cc51e8a3f19de35dc47080c51c5a01a461c8aad05d2) (q (ReplayFast.packedGroup 6 0x7fc0d08efb15ce3d045588f45156a333c5714f4590860b34203830c9e83011402180412376213c51a8d8100ba016c9ea839515c6333c1d38ab515720fdc21f4c8d81262b1456a847d00fe2b443a28c8d15622aa41948855147632547264c8d9efa01fc568874501262b1456a9471008601040228c8d1df62b9c7a091bb10aa28d46c08701034206440c78ae3199e2ad49db92809e8301fc5688f2f9efa51c47b84efb86062b3432f88571c8b51445194c8d955201fc5689471066a3bea049c07f15a251c40498add0e821d1456f8aa91efa323419a833f06522ab45538ab11c8a06343804c8d9efa01fc5689471191a3bee7b88aac9c8b0b1c42480ad068a0c42646c0931efa3234558807f15a251c40218041008a1c040c88e450ade2b247a28f409c8b2124a794c8d80fe2b4456e874115be215451a8d811efa3d94a388e45158215ac3808c8d0b31391656e8e451572393e4588efe9c8b01fc5688add0e822b7c3968ad510aa28cc62787451552072c17983cf1476325451a92ef15ce39744208303159a15cc543804f14c2229c3468ae311f6285a049c59d1eca01fc5688303159a51c40218041008a152c7228adf0e921cbca158aa915aa2b040498a271f6a46ec77d8f2f1c9e2ae41508fc5101e1df43db87b90e023bc456c4e4f95aa072c1778f7d008a010c02091bb158201fc56894710e0206846aa8aa706ca393a6aac0171aaa3af2797c59d15520114021804123763bec1818acd1076152c55891711e5e005c48f894d135e12947db8ab9115a53545734fb78542203c38381f89f6b2aa41818acd0a963ed270ec7c31c393ed603f8ad128e23bd455c8fc50efa3dc60dc87009deb22b477f40939eca391456f942b00fe2b443978ad50e922aa450380931ee23bd40e58321157222b46ca8ae69deb0c5c03f8ad11dea2ac27b8ce4515be01fc56887490e5e3d94a15809312de252c7b88ab1068e3bd677a81b91f5f0b1c7fa4f7180fe2b443978ad50e922aa4a3881cb1ee22a9c00b81f703423eae3808f7d95c61df405f4f7180fe2b443a48aa90e5e2b540e5805b00b20d7c2e98f67919a03ba049c96f123a2b0456a8aa91076167402d805900860104017804523763bec79781cb01260bdc55380910ba63cf604780e89e5f2aa40228043008246ec77d8303159a2ac48b880791baa005c0b480c715720244456834d1b26487455a4efb863653d2772c803118d3916722877d15c61e0456c849915c6200c03f8ad128e21c044368ae71de251c403f8ad10e0221343f481b30eb9391605f8ae29c07065c39141ef8f6e01fc56894710df61c04398818f15aa1dd47be40bf817e2b041818acd0c563edc0f78e0315be36ec527888b10de21cc1ca8ad9156a3b947834e059d2a20d2651cca309a1380e7d781ee85372104823429591622b720f7ce051c8a293c6b68efb1c8a29544708a5313e2293c4e28e0506062b340f78fb7017e2b04315807f15a206e47018aa915722b041818acd150e013c5308f2f072a3cf4174835f154e05a44f285790aee1adc3588421052a0a6c03b84f518be499a79ecc9315813cbe0178ec585ca0bac1af808a9c8b38141818acd03de3edc05f8ac10c5600bc03f8ad111160e547628f2f15be0d7c7224f2f872a0c0c566862b00fe2b446f8806912053b1603f8e6915a138161818acd03de3edc05f8ac10c5601fc56883171c0a222c1ca8e6983720b92702ca4f138a0c5c03f8ad10af201a46f2c1b905d107be05f8ac106062b34315805b00b2010c0208045237607bc18b8e051cd22ae41968319279a0cbc5548ab1149e2a9c8b88de5138a274447185e70af22b5455e806908fa3cba734cfaf1c0b0114021804123762b7c6a5833115720c0c56680bf158218ac439888b156a0e5470241ef9e7a2b7c0f78045008601048dd80bf15820c0c566862b138a39a20f7cf3d15be01140218041237602fc5608303159a18ac0f78e69949e4f3473441ef90e62ad479e8adf008a010c02091bb1f6e02fc5608303159a18aca38896313a207bc6ff85790aee2a9c03484471d8a20d441b8f069d8b2b140228043008246ec1818acd00b60164018802f10563b1472780e7012240ac57388ad080e0f34847830c9d8b01fc568947100b60164020836506a62ae405c83a701d20b6443481a10dfd07be0228043008246ec05f8ac106062b343158dff0b3a25bc4b1894b1e7a2b7c0228043008246ec05f807f15a2016c02c8aa722e2174c471836706ca2aa455c83a705b20b6c0d0806901d2024417b81cb03de2b5474f8ec523153cf678c8045008601048dd8303159a3edc05f8ac10c5621b4437885315ce2b6451a8d49279a222c55c83951dcb0fdc7474e959132183a742c079063a0b6a73dc39b14610f2e1e5843e9c9f00bc047805b00b201044718e9501cd02fe03f8ad10086010402280bf15be21b4437887110e62b9c56c8ac9156a20dc7424e0380fe2b443a4805d00b2387a05fcf71017e380c01780889c073b9418180bf00fe2b4479e8045008601047b38871159215b42cc8465109a16542f88493016233dc78340bf817e01fc56881b3008a010c0208f7123763cf456a8303159a02fc03f8ad1150e017402c804f1c0601a4727822504361d143a581c503ae2b7455e8ab10a960c7c9498853146a28cc6c08c4f05b60bdc17983a1074e) (ReplayFast.packedGroup 6 0x342e7b28031157a01fc9008ad099ef01a417343cb87962ac46468adf06062b3403f8ad100622af4a388cf715c602fc43688530efa2b9c51a8a3b107e344c4a68ad50a7e1d2c3a18aa915ba0a840e581f503421c04223846527122b0267bcae307962ac46468adf00fe2b440188abd28e202fc429877d146a28ec51f8d13129a238429f874b0e861cc45548add15aa0a8473d81cb03ea2ad40d082c91a4a5224380453f817e1df40188abd00fe2b44a3886fb0a7e11945604c8d80fe2b440188abd0e8e51c457180bf0efa515a1e5c3cb00fe2b440188abd08ca3cba1e5cae3017e1df45608303159a18ac6468adf00fe2b44a388853146a344c2bb83cb22e5339e0dc86fe991b0b1c03f8ad100622af4673883d068e2ab68fd82948a7f01fc5688303159a51c405f862b0efa527c2bb429583723fd20f8c3a700670c6416c403180622b7c55688a91dfd00c657181f1158a0a5455c884f0a7e28cc6278033093200c46468aad1efa01fc568805f00ba010c02080451a16209c3a2872d15522b54249833b1c9e2ac40e582f7012233dca314e4f83e22b145719471006612640188c8d1f2a3c62685c53f15c6342c556453f852a0c0c42688c083e32134181829511822ab47be807f15a2017c02e884f1476325472788270e5a2b5423e870d06062b3457182951572213c51d8c95146633bc51f88e100fe2b44556805d1efa017c72788270e8a2aa43968ad5067626bc018844708fa128453b84a30a7e02fc27c880304ee072c0f88ab110863be4985900726ce058409f84249c9f3cdc5564e3787ba072ca074c8d8ad611a2556caad06060a544614aad8062126401984691efa2ab456c8e4f00623df471b8adf15c620dc56e8aad15b2323456a80450932124c1818acd0a960a5455c844728e2010c02088351f1e0b3c8dd8ab1074e3a7c76d921515893b6e41b9471106a011401985c51e7e1a3444e909a9d3f0a5455c831900fe2b447b29471135626cc6c0895105b20b6c0d080690dfa16543a485df15522a9c00b8e9e9c6f3df45568ad9191a2b5456e8303159a213414a8ab90a9600c4223849900fe2b44a388a87009e010c0208045006611a471b82cb059e066c168819123762ac43ba8ab50dfa0cc442787b707a20e5c3ae8a3b146628fc94993d503d63d744d78c4f11c2093c0d693070942458c49a847b186d38de7be8aad15b2323456a8add06062b342a58031088e51c471b4e4fa8e20114019856d09d23c7473c4e379e0e2b1423e8cf5109d3236018849928e2011401987e90ee61dd423484e90ada3b6a556caad15b927560b08e36852b3df414a88b715ba2754564cad9155b2b8c50dc781017d275655694710086011456487ff1f4600c414a8aad00661264234804500862b243ff89d529ba2b9a4eacf6500fe2b441819471008a20ec3ba89d5217e286a564c03100661264234807f15a20a54a38872f0dfa20e403f8ad10e5e3d9401781b9191a17147f4906106ca0222556c8ad052b00c4223807f15a20c0c5669471008a2b7c14a8aad1dfe2b8c05f877d15920b2c7278add0a961e0456c884f147626bc2508f07158a11f456a87e918f615b44ea4f07908215ac41a4ac995c60c0c5668ac10c562b2456f4295852a2b8a564cf6300610a5656f8f07052a02fc3be8303159a00c4223849928e20114019854b0f022b644278a3b135e128456487b70eea1dcc23484e90ada3ec476d8ad508fa2b147b2938e9db7066c63d4ac986062b3405f8ac911063b1a564c0bf0f022b643c9879106062b342a584190062111c4278a35147628cc51e8d811eba26bc64a8c4f13e2203c56483af0c624e4c35b8ac102260b6c18f8ab110863b6a564c303159a152c01884470942148423984a7150e013c021804114c2011447a88ed18be25747d5892124d20a8c32d866102820cd48aa81f115922b1417c8aa70ade2ac40568cf69f5711cc03f8ad128e20a5c1368aa90e162b54399883f27e93e4619893a69e8325f44054efb802e0ce40fd4c8da8e201142488fbe806300c403f8ad128e23df437d41ff8a961ee4786907a806301fc568947100623df47b84093944e3f12018c03115be024c562807f15a251c47d5807f15a21d0456e872f15aa11f4a3886f5031e07fc665907b1f222b620ffc303159a01fc568872f15aa11f43a08add0e922aa40ff8ae7106e0114021804103221bd40c7854b28e2016c02c802f1352129400b8aa7191a282c48485a10b4a19540488ac9106a15b404780e710d203a2646c303159a11f42a589a9094a288ca38907b15b21dd43db91c5101d07fe23e8303159a152c543804f14c2197c3df8c4313d2288c4d491db0d6a203c40584a509420a5c150829d09fa005c0f88c5f0e1e46b464a813914ba2252018c09300fe2b4401887330e5a2b740ff86f5191a2b6477f94710fd23bc2646caa906062b342a5849928e2010c0208045079646ec899818d147612447ae887515ce20fc39587b710161e0457143cb80fe06e456841ff80fe2b44a388faa806301fc56894711f560c0c5668c8d109a12643ae8ad501262b1403f8ad1037e07fc107884f14663bec0188ae70cbe5142018c045008601048dd831f15620cc455c805d00b600c401783fd1e8a0f2a77dc093158a2b5464680450086010403f8ad1109a12643ae81bf2376213c51a8d81041e)))) (q (q (ReplayFast.packedGroup 6 0xc3275ac079065e4e5274fc12d07993a3e200840b17260e5c5bd4e7988fa115c2a58e4fa3e237d271ac28f0ff5383618c809b00f205a46428e410189373e9918c849b13125c8414d2ba2d22c1a685c2810445328e0a98cb0991b06846b24c55978a2e0c5e58b17074e1e2c1968fe695cf007c1124ae3803e088a56fc28d00892b7605785b8809b00bc34b804c95b32bfca708b8a8f330b5c3cc4ad58f164a62568c33323191fe618e8c848fef1e2495a4729805e048401d47258e521c92325c7f700961fe2324c649006e192a3ccc0070f312b3619692d6959300249e04ac580123152560c32125592af600992a69573004489c4ab5866a4baa558c31d25b12aa602991d2954f20c484d4a87865a4e82530c32d1fa9290e3d48f30943720e452148e38db2437a378c6db1e390f2e3f493d2860721249bd4301859a4a020e9c52f092501fe37893ee80bf111c266405d89a614a426b405b90e62da202cc8a91749013e6e78045805e0132021c02f1b1101063158d24806330648158bce805f013c20c83cb00622af403f8ad128e201743a3874b0e861cc456f8aa921fe2b7456a82a110a228ec4a68f7d005e2ac40e581f503421c0422384650982286a017c303159a013c03f8ad100622af402e874715be1d0c56e874b15520a84022804300820f2c8dd841921fe214451f88e1005e2a9c71a89e4805f01fc5688031157a0174398802f14c22b02017c07f15a200c455e805d0e8e2b7c0178ac51dfa2b9c421804f0e9601140218041079646ec20c90ff10a23df45198cef146a3604a38805909821c040d081911c22063455a8407150e0c5202cc02f158a15cc1818acd00fe2b440188abd00ba1d1c56f8efd15ce210c02783cb0e862b7420c874b21fe1cc456a8851146633bc51d8f5d146a344c554805b00b2238c02f806901d2024418085a30b4a4c2c77387b7088e4a34353857680bf01fc5688031157a1d1c56f804f079610643a590ff0e62214451a8d1300be01642bd844703a6133a017c031157a0f2c02d8059005e342c05685d11e792a1e1818acd012203748158ae7031a3d1202ec05d15c5286e0278045008601041e591bb15620c6456f8ac110a628d420c836b264e238ca4c41ef818a02fe49189ca80bb013c022804300820f2c8dd807f15a20c0c5669471017e0e9c3be81ef0dfa1bec56081a1088e18ac02e8ab100663ad44b3405d817e1df40f78ac128e201fc56886fd034201745538045008601041e591bb009e286c7c88ade943700c455e807f15a2282641e857f86a647ea02ec04f008a010c02083cb23760c0ca708acc809f3bfca328031157a01fc568804f15521d2c02e8ac11efa07ba02ec04f15522ae402e8ae28a7f213c51d87bf1ab501761818acd00fe2b440188abd0e9601140218041079646ec02e805b00b202fc315877d109e28d45198d131b02313c29f8a09156215fc5538361044a088c0d081c505ba01a4466906e8aff01140218041079646ec03f8ad100f23af42bf81a1088e1c0a504c045008601041e591bb10e62ad403f8ad100622af43a5805d00b20d24a7d8225072a282229fc303159a18ac022804300820f2c8dd884f146a344c2b9807f15a200c455e874b00be017402c8317063e0cdc1118ab1154e077c47185d103a6328a027c04f15c60c0c56680bf0efa07bc560862b00fe2b44a3886fb088e3d44022804300820f2c89991ba83df00c455e807f15a251c46cf404f9dfe2b8c03f8ad100622af43a18add008a010c02083cb23760cd43988ad510a228cc6278ab903de286c55881cb05ee0bcc09f8a87009e21cc29f4a1b80fe2b440188abd0e862b741fe8ae3143621cc56c8ab5059a10d4747453fa0fa4c4a0f7c07f15a200c455e874315ba01140218041079646ec19a873115aa21445198cef189e28ec64a8ab90a7e323456084651a162b1405981ef1a562ac456482cf00fe2b440188abd0e621d0ca388043008a3df4380818f031a0c4442194c083df01fc5688031157a11943a18add1efa07ba646caa7008a010c02083cb23760c0c5668ae30c56422229fcad500820f2c0188abd06062b3402d8059005e2984560808f11c614fc07385d1012202e4562902b059e2b9c1fe8843061a071472e930a94c300c455e807f15a2017c02c804508ca342c2ee8fcc8a7f0f2c0188abd00b601640178573011e238c07385d1012238321e5c3cb191a2b7c5308aa90a7e0cec55c4a6187960c5c0188abd00fe2b4402e8059037e1d2c112453f991a2b7c1e58031157a01fc5688ae3017e1df429f874b15520ca47278ab08a7f01fc568947128ad0f2e1e58ab91dea0f2c55c807f15a200c455e805b00b22b7c29f874b0e861cc45548add15aa215c5198c4f1cf2342c5608ae31c9e2ac40e58a61154e17441ab8f6694c3215c51e89f1262602fc3c98303159a18ac543804f14c21f043e188050d5e1adc09d91b89cf301fc5688031157a51c47be8e7908ca3dc273ccac51cf21edc1e58ab90a7e2b7c03f8ad100622af43a18add10ae28cc3988ad50f722b64a388f7d0eea313c3a58aa91c9e2ac40e58e9f06ae3c1274fc07f15a200c455e9471033606e414a87010982517273cc3cb157214fc56f807f15a200c455e873115aa1d2c5548e4f26262ac2727d4bf1cf134ae0e58f250e1d14fe56f8ae31a5614fa692cd2b0aed) (ReplayFast.packedGroup 6 0x55d6157821aaae71b0c30754cb8fe6532aab8c40f01520c2a9a8c7df26a149d603c8b6524ea2e4aab7c0af2a854e7e207939eaadb0e9c210556b869e009407455698806559e2028044aacb14e40ab828f0089558e29684ceaac31b6439547e38fda1fac02247e18fc21f8c022555f926e23c2aaec2c706864022aadc1e50db201143f9901eaab3239400e53dba7b65432aabc7e72aab1f940225553808a103456f88a6aaa3088c110825b0581553e3f788a6aa9b0b1c1a18edaaa9700ec2338590aa9300dc09385630d9d551e5d4954590de2e8a6bcc33f002e215c6bc80c699c30cfc00b8ce0aa871fcc3fa8044aa8300942f480ecaa7f0094077553d838250e4380553b891216f2365c02501da039c36585e8a61719fc98555398fba0ac44135537832e064410f5535a582026c75e8ab10c5618b43148eb503520ecaa99c31f10a909fe13f82bea4774c1491d55318f923dda748ce91109d41c604082e68b7b41c42de552f8096012401d810b09ce54bc16187ad04cd54be411881b04cd54b61e183c1007554a6a948610aa5715b46f395298c1e0414272803aa4ef0e9c9b7841f05b24d6c0f681d124ee06b2a93c82f2a1d549620f8d839b060b62a91c35306a20082a90c83b0b8a3cfaa8fc7530bb60d44435551d86860b1ca1c551baa362bc41928aecaa370cf41958b4aaa3321f443d8b6caa2f075ca05551582f2103c0548158aa27388487a55118f4a1cbc88c8723263a543e0ca877aaa1b0a84912550b83620b9288dc72322361c9aa84c2390089541e0ca823f00964384a82c72b0e461cc4248550383ca075c3ae5501829e042aa7fc833010e0baaa7dcbc110e22f3aa7bc3bb077200eaa7ac731009d53ce4178ee90eea099428387b498d331a417954e390e22f02a6ec2e51dc60baaa6dc82b105e1fcc45385350e5549be415868724dd52461289490a6b309349ac54d9862e0ba487e54d58bea4262639cbeb0c362f72017c02f18e5509e0179426a86300bca185433805e50caa1cc02f287150fe017943ea87700bca1d52b3805e4aca93fc02f24fd35660178d58a1c700bc87150dd805e4372822c02f2089436e01790da8f5f00bc3d75005805e4012810c02f204125860178960997700bc65d4cc1805e3302010c02f0041008e0178022996300bc658403b805e00ea63ac02f18e9534616c82dd0dca046427e88f0a99f06a4371825105b1532e2458724a9932f7c43b8c18a98f1f7c41f8dcb0e42122c02154c5805e190c320803aa98320cc61654bf810a04a409592b110661652662c085198952e62b582cd108234ec34185c1015e229c2da8537008a4fd41448393294b048c085512f869e44baa4fc32f24c1527613182ea98fb00bc63e54998f0a37b2a4ac02f037e4a3c37f8511287152266658e4ca9032d540e58be4a8f70a840fc894b131639eaa3bc82910564ce2a38ceed192e0bd2a1ec02f2879331601792b105d23314130946b82620f22a32c26504c60bb2918c6af240648c2a31c5b50b7e17440584ca3805e211c188872719461c8aa2ec86f17f9514634188c6a89f194c75c544b837e0ba2a02c5c9118d500e2b7861713b6183c9fdc125242d4fe605885b90ad6022a9fac40907160a24453496b82ae25aa4bcc31b0396069c37289f71402332c627895112d21c2c38682f305ee45ec0fa82d905ba148c09f8249083604644908978a3e347c42d253f18b2a16642ea846aa7a700bc3228647007535ee1509225160e0d7c20f839515c22a8454181cb27a62dec16482e5034235ec0fa53d39c42107c98482f3073225c47ae8c950e1a1c2c29187c321ea30dc408878d18bd4f0644a8eb70e154efe3208614a76f0f7444a53a7a71e4e8660c939590e22f829c7c86d10ee2f7a9c5cc1126f721b4609536b87a24d9e1928f38a67f04bc1735339805e11948d386fb0dfe2964289826300754ca641c933ea64f22b48c553239416242432f8df4a64311f483d8f730b4d4c7629784e8a61700bc272803b0c7e4c1e0818610a5eb20e439e872280cf317c21d807101ea019a977c1b321c14b663fa88a6a5af049c0c152ad8f022cfa953c72d0e454a8e3988722a53304141c85297891216d2571c75115c54446888807ca5031f0c4065277927a24ca933d267165949b6478893705e649a60e581aaa4cf21cc5a2520187520a7c20f51db947e238451a8d490756531444545478a8e115425051d391da4be449051c590de2cfa109c02f042600828dcc527237d46b63b88616a3531a4c8dd518f8b9e074a8c6c1d90441462e5a2917390da2d1a8b8c5cb0b69458e22b8a6ea27309841c55133805e13940828c730075437e22b90bf88fa29ba84fc8a91681426e28284eaa0c321c459b501d8caa1aba7eac3191ca93f365bb8b71161e2dcc5598b49151e2b527e4cb71034e2c3a7e0d09f16193ee618c832d16193ede5978b2d0736500a7dac15308213ec630b860f024a04227d5c0350ca13df64398b2c9ecf21cc7b2cb770f162dc27b1c87316c93d665978b2b15d62cb479ec32307a246f279bc4571eb12b6656c8be49e632d04a028b3c9e5f23ec5d8862517a53c960d081c50526087278ec23707153c663308ab89e0b3bfc30b860f024a142c3284eff8a4e14042b24efd878e185c30781250a1e194277cc87f16f53bd605585b89dcf16845e74edb83b6)) (q (ReplayFast.packedGroup 6 0xe437887370ea24314417960f28fe19ec304837d0386063c1c8842b876e23021bec2d106ea012c1be842b11820fc4b10437d85a20df40cf81e907e22302a3fc203078e2054a3f561b90da300a325c64b1831583e34887e528fd431637886150c1e0dfc345867b0d2243129f6d48d17f14316168837511820fc4b10884b1d1210aa184c835033e0c24425464b982e2ca45fd90c5156a2d1a215c04b00920b94175808b24e60d1420a420385a2012c32593ed257e15b41c495db04061b5437b87492c1e20d2101c2d10c964fb42b695db257e0dfc082838904060dd4223961b0d1614c433d86f12c3e1304262875308c2165401d842b032606d441a883d2c43540c4bc561faa065852b0ec35d2a1558565d496151821586e168864b27da15b495f837f020a0e2430784e10a5e11ac01d9521098213143a985950856064c7aa497997f22a845708c03164e2d844bc8b44ac3330645e7865f17d9582e5728aa316522fec6028b4715aa2d8a217cc131796197c5f4442b8096012413382c3085610bc1f8907328aa0222aedc6d919654fb632582032c161d1c23495db0a061a2c37893ecac2f11f45e453ed8ca61d1c39793ecac2b30645e78c0b17da300c991907aa7db540c5d48c11179e302c9f68c02a1a7434c580561397fe11f45d2561185a2185441a83892c1f20f4b06c1e9033d582e10183c72c131bc4b03d5032bd5581643a8bf2ac07067c0f483091069540e436945f90de3032325c20305a20124a2f86d50dee192c95f856d08ca119c1c4837f020a20d40cf803b0e32540cae08267056a1d72325c203088e192c298867b2ba31bc4afe464ba8be080c22395db098212b425e87310c96139cae895fdabd657844278a351a2621b4afdcbef27122efaaf7c62b1ea5192e378864b0a75576e7ca86f70daa080c16884690e36140c37886130c960e2438b819e9f2b1bdc36a82d1009615bc7ca88350c1e184442284e1071211a40cf874b03d1517e10195fd257e57ec270860b0a4e11ac260945f2ba31b3c21995d0a8bf080cafe856d257e0e241bf95fb0c16138423581050076139c16884472bde1d5caed81af04ce0ad4aea945f2bb22d12a2fd45f109d57be39f96012bde304460a8c0b17f22d14593877f156957ee10184472bf5517e51a8d7d28bd580636c81b5106a1c640cf55ff981221d460b55fd8406111c1e395fb8de257e6af595efabde517aafbcc0b292e2fe2afac84b106957ce3158be2abdf321c51d884f2bdd57c64368bfaabdf21b460b55ed85ca0bac1ad808aabd73064af4c8751815579e83f8bbea8bf21b486052d7978a2f2c71e8bc884070b4402584070d22080c41b92d70daa1d1c37b872f0e9220d40f4856d033e11a41c485030c254b5e3488203106e0fdc16892d7257e15b41c4837f020a183c41a84e1032611ac3a9952ea5af1a441e3889f28fd35ae41f86d928bd080e16892d70daa1bdc6b592bf0ada1194233838906fe0414756875d033e00ec10182669ad735ac96b55e5969a2d745ad8b591ff62d52aefd1c5168935ae37b86d50d220fdc20382d100960f3c44f88c7113620d42b7871b098212b425e87310e96118c367853b03d2056c273819f06fa08c401d812702fa0bac6b595df172630545b08c03164e578e1988c52abbf577caf0c86f1811577e87f8851147a28fc6bb88e12ada2e045c18af1169601e49dd4d6b96562cbc5758b4316822c2c19482a1084a35ac74b471b8dee1b5416884690a061424309853b0712125438d819eabbb21bc3708bf2abaf575c5a155db8362576c95f846107120414a1f803b042a099aaedc1b105a20f1c77e8613105e0e241728207033d4b5e348889f25ae51fe307856d08de11b428484ad0a754b5e44d83f7118e1a4420382d10092111c27084e70a4e0f1c235856d0baa490c41a86cf25ae0214aea95d728fe57666088b9318162fe41989414a8ff42844378b8d17e651fc6e455d796562d0459f8b3b18365052aeacc092ba721bc60a55d189c20b44ae7861107120dfc08288bf10b21d1c3a98835032654baae7c56d08de1d1c45f55cd8cfe052436744bb8976142423455cb908a16eaae4c105025a0e42ae3cc3b05e5436e01d84e521b5571616487750f42258494cd43d2531570e0a9814d072557061458414ab7f053405c55bd980618945eb55bb81e2416401255b987c60f9461b55b7837e0d5417655b583921f3438555b38f1639daa21c2bb0e72088a66cc1cb1476325438585231466313ca2182f705e6241c242813f19b156c62b692bf20ce1852ad7c59900d2334aad6c7db2b571f7402255a9807654b4838518d83624632ad3c50f2a59561e2ea9586ab4b1fa445355a38da21cccad0c1b3197d36be7ae89af101636bc250559f8db23e3aacec1bb05d9566e7a385b9091e02ac022534d82ce05a49a65599894a005410d559792b20a8aacac98307dd564e0898aa8ab2302148db558f8da21ccc391558d867644c2ac5c6970d2a0112a7ac6d129e956262078689114d561e3688731267156164e1877f2511560e593955b960e304485d8beca3ff18648ff404daab61a54450889d009a0b3c0f383150b66238aaadd55b114e55bc4cb555b881a103caad5581820e0112abfc61b1bfd4a5e2e19296aafb076c18a557b8b2e296404455798b32034c2c85577869e55c2a65c73f2995) (q (ReplayFast.packedGroup 6 0x57a4b46569390e63062b48d45f183151065b99441161d5a3e28184689a03302c6018c151822213c6808c5aad1b2de443c8c16ad1754b41754d2b9a562d128ebc47d23ad5a265328a62ab07560c5d4568797062dfc5c5907b171d4356b42887921a95a1690e8b7cad072d141cb8c9aad03012c208567f858e0ba27e4cfc9165959f65b1831f168d59ee2568490acf321cc5bb567798161f246015321973e2d5c5f98bf1178a4c8457e567586b60b9ab39cba32c07580c5fe56719a3e2c02b37c1cb18b5308e6118b5f06322e42611cc1b184555864229560acc32dec5a28b9314822c9a238c4bd0a1211c2b0fc03700720f22ae6c4ad08d9080e10195cd2cc60114b30961eacdb1b5437b965eacd72e241d38b3aacd30e9c7f3564b90ca2164853561fac96080cae696632c3d592e10195cd2cc6592c02256679752302c6018bcf18222c1c9908b60a66b2ffc5918ba516ba2c0c99a8bcaa643026c99056659752302c6018bcf20823042b31c157029e379ab25d6612c963b8ab2dc31f28294286850965b17f1592eb2596618db65912b25c2032b9a15b483388a10c1d573610195cd2c961b5437b96572cbe011408381570c26419c272823d08d21dd439887430ffd597e168828b2cbb08dc0cf56578812102c022564bab9a080c1e396572c95596e605877f1821595e0ab804508125822b26d51b10a1592e3788613020e587e02284092c0d5736ae6882f0dda11bc1e3803723db47b430755cd8406592c25e84c1088e593437b87310e961d1c3a1961f20ce591402295cd2cae3e567ca9659a16221e45bd5657ac8a595602296538802231ab27cb7916d2326c5775645851e0a1c3ba561fac8a593c0ab9565008a010c3b98287033e0b3cb0f56519652305c5a383351652301460b8c5316c5593e3098103008a010c143819f1066183ab26c20308de0f1cb248037008a0a3c3b98ee302122284309564b88da11a436a86f7006e140cb22d6452c93055c0a78612ac8b01140218109050e1854419819ea7b7103c184c40d0089080e10193db06121304024856d257e590e7148594a09342c4b234e6d836a00ea714c12102110c260248203009638a420b93db0ada590c36a86f72c8a0c2434585310cf614e43b98e6c861315b4824856d0092012c20b86d52c8a0b3c95f8835021220f44248035047e0c22736d21d16ce2df45b58b7316ea2dbc23e93231cd9591e90e8b7aac8b0b3ca2956438092080c9ed846b006e042495f564197a230146cb8baa9c534f6c2b68203009601243488c410c1e4afc270852f0a66042401a8121047e38a4b19c4c10b2958be5fc8c111c7a302a714c56d088e11ac36a86f70b2a58bcb19963510c61d74b1b8197059e104421888b3085a086c00a963921ae2ea45e78c0b17da300c2a58e28ac7f41ecb1eca031ff558ee59e8b35167e41ec5985639981e2ffc5d28bcb1b6f11f46db5637913620d2b1ac83f07621caab19c6d50e8a1cb4b1882cf11621042b18c835033e210c0f4562f93b63c1c2e38fbaa7b7080c9ed84e72c5558b62b788490b6958ae86b8b7b10fa302ab14cb7910fa3022b13c0ed01de049c047562196ee2e3c5a08be922d22c0ab0fd0d72c2330546088c0b164e2d8460187b926255206a408b1aabfb0ff446355f38ade3d1a9edd5f30dee1b54101804b00924f6c20b961f2bfa47dc01b81090c261a2c33d85390ee61d1c3a090b12c2957f610195f327b61b5422396112c4219ec29c87732bf95896a96962386820b92b10c0490c26042401b811f08d2130425e86cf1179587e16786f70daa012c808873103ca11a40cf8039047d5846024820327b657cc36a84470e8611a401b80390212184c33d853921b657f2b01cdf517914f6eaf986f70daa080c0258049079e1a441be860f021220cc01b80350242048c08f91f708d20bac26084c5095a12f4398874b0e861b3c29d87ef047e067c0f4830705fe0ff407790d7182a30445f68b2717262c1c87f93daabe7080c024846f078e00dc084837d0c2614e476e8ee3a16257aa38dd5f317650df634886128407012c168820306fa4afc2b683890e361b5437b87450e5a580a38dc37d0ada080c16884470e361d343a7873508d6140c378960f0c1e1a2c7718193106a20f4a988bab1652303460c8bfb17a230145b1847d217a52244fb4ee38ada183c34587350ca61bc43a782d1009658444148199116e1cd43a6804b009210544328311012254c477155f98dca42f459f81a716413b8e5d58c1917a2301423e90c128ce169a38dc37d1dc614c4378844704061c6cafc55e9a1fa2142a98c86d2bd154be1ab92b09dc7080c1be92bf06fe1c6c08283890ada183c270852f09ce11ac01d84c10e6e1d4477188bb2a5e06d432590c5aa0657a2771c03b08d60dd42238ee305a223041f882b910963a241334ee380924a5c2de8595109202c4042897910da192a38dd2bf020a15b402486912c1e1384297846b098213143a88f47115e101c01d83f7030e16547719455221e06d4a1f437d84060df43a6874108d90df6101844706fa1d0c39684690a061bc4862871b0ca61a2c33d9530abdf43fc42b55319f2a586ca818ba9179e54c46054f95982e30645df95ef17dd1c6e101837d0e863e5440a871aa8ff213c60050c58e861a443f28f950e350df610182d1088e11bc1e3846d006e) (ReplayFast.packedGroup 6 0x2ee471e8bb6ad5b5aacb568f53181238f460756ff908a16d2b7dcc1128a721bc6034711859a514a325c2350ef10e16101850f070a18ec388864b2cda22f2b6fcbfb2d5f304c7938c18acdb1d143a8846a8c970e1438882190c9659b41f983f52df611943ae960720220112b36c64b0e22080c1c294c50ada0864b6f96fb0dda1bdc232875d2cda08d49dc877505861c4c1bd8a72acdb59b420a81572d5d5bf64228ec8adf7080c10c8385298a1c44325856d0eae581c11a86d70eea1c4c76456df8ada0b34b6f86ed08ca20d4423875cadbf0b343ab8847106a579e36b96068c97080c1c28711298a086432586f72bce0ee415c82672d4b08d4b03464b84060e1438894c50b1e0864287844708d61cdcaf383f307ea0fc432595f3836a228a325c37512f240bcaff864b2bd2581451a8d7d2bf1579e10187112dbe0e12388c203070a18ec10c83f70e22579c3a288c6abcf0e1438884650dee1bb410c83f70812080ca62856d2bce5a943ae55e784060e1410c87110dda5314af98219080e080c9ff838508161c4423280250c760fdc32181870b1e143c37b88a306d603c4af395d50e5a086420383cf088e57a451d8a33135e313c8eb886f2db32f3c5a28b610ff22c1aaf3c56d10821a3405885b88e23080c1c2863b04320fdc321840b030e101c20494c50b1e15b49ff850f079e111c922846b098a5744b6c826104aa579c0d787570e225be61688eacabcf1d44af382c905ce0e441b895bf27c55b66203840b07ee10241e788a32bce5b62b75c6910fde403a388c8290eae1c4463e8fd8abcf0dd439b875112f20dac078902f2bcd5b6681796d3abae308cb66d5d52bb34284aec885127d321bc51a93e917e55a96161837b1d5957ce11a87d90ee9579eb6095e1109e28d46be95f916ae2fc46298b1caba31a34af948a385925a921c2c20327fe08642878dd91bb61bb437b84ad0e621d0c45183850c7e00ecb039401ac8a08d4452c7750ef2212e27387fe870b37642878447114a0e1430095d0870b579cb2294012d9a0e1427387790712185a1c2d6450ffe1dd41c28a73109616f40a98044ad9b0b341f8865120a20414b5cc23d0721579e30c95ff1ea6579ab10cb5b0f022d72452c50f287e10b446248a3840637646ed87430e961cc437b86ed0432143c20483f705865884452863f007608d41bd87750ef2228c3008a72914b2294b5c86010de15ae620584090ca20414b5c5621880e186422396112da657821bdc38506f6099aa00c5fd0ee614e43ff53ff8b124ffa10cc21920914f7622396d8843358acb6686ed2c8a1bdc101850f114a5bac10c87410e5e1d243a391f7106e00942b6863b0b1e1624a628835059e58849ee83cf08223ed40a480e92de650044398e8f2d6150065b78b4916ee2c3c5b28aef06365004b7bcd6f2a195bce7db8b44ac4320dc34e48a58bfa22943b94219ac565b3437682030a1e186422382190c7e18ec01d8ddb27fe1314398874b2c421804b68c2330ef158861e796211dae5b440a9814908020dac07796c12d7e4b8cb78c8732dad5b46b2296d0ac43226c34e4219840658acb7596cd0dda5914b10856d08ca163c2c494c52de25bccb7b96f904324f76200902e84330f3c2088fb527ba0524074821901d55be6b1596cd0dda59141e7875d004a22c49ee836b1f6a03b2b7bc6ed107e404463d87e92cf6065c39556f3ac8a103c81756f1840658acb1094c50b1e5b34232856d0a1e5bc4b79875d2db6231ab79d6cd0dda58ac37b87d90eea095c175882d0d395bc641f869cac4358acb6686ed2c8a080c30c8ddb27fe1314398874b0e865bc4b7986010ee61fbc9ed96212deb100402256f3ac8a143c30c8ed72c42100432896d5824a5ae630b84e7008958861e7844706d610447da814901de5b04b5c898b2c422da458a8bb91702447c5995621ad825ae44c596211ea257a45bc96d516493b5e4218ed6ade3226c34e8601113e1dcab77c32918a55bb64218f98add758acb6686ed2c8a080c2b788412dd61624a6285b902a640bab75cddb27fe12b4af956e98c7e00ea971cb7916860e8497156e785d60b941a2808aa5c72eec5928b05168601e419992e2adcb3d4c5de56e3825e04c417556e1868659fab6fc63b118158eeb1d8b40adbb302c5d48bcf180641ec60856dbaa5a56dab6cd68d243a5b5e7a98b68adab2e4488f8b42ac4b0b1cb1256d3909e3d4c51d8bb717722ed458a8b4f192a59bab68c8b308215b3e1a2967ead9b5b3482450afa15e2dea817c233008a1b6c81756cd840658ac6ec889f2d855b26b648b7b17262d14b65c3972d615b267db88731f994f76b648b7b17da2e4c60a8b45160e0e5c9ee56c990e62dbc5b28aef16f22cb41d393dcad8f0e841cd8b2ead8b143c3ec846f2d874594a6256c1a1fe428c5c856bf96c2300c60a8c53164d5af64398b78ad7721cc5b856b992de35b44288b25180232045af56b78a1e11aab5ad52d05cd5ace21682e6ad632dec5b08b93180630448858b26ad5f01240a790670c2d5ab65d98f5317ed5aae4ff8c871a4628ec427857717755aa65de8f5318295a9e092814f02115a96a1e82eaad4721b4b50d60b182558ce2b6860f0c2248847149632ad3f305cb4ec86d18295a6e1478edcad332de44398c14a3af2e8c5908bfd1792475c58056978b7e16d42e9926aad2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33f4b1c95072e521dc43db814d028a5c9c02486f70dda111c41a869d059e5dcc232875d0926158c4ed8da911661b3c1e285d904ce0a4cbc58b7b182a2f3c5c98b61160e5934a8d83d118a15e2ebc58b79179a2e445af8b43160a5b1c1e88c2313b23212bc5c84f2f1328ec64a978790e62d9c5b9978194ee2daa6d4c8c71b525a52bb9c4472d1e023c26084c5097a1d2c07486cf2ee64b8caf48a351a265e04bc183a12f0b2dbc9c48b68af072ccc9c48b38af0321ccb2755078d26011c02486f70dda419c307882b106615b42b788a70ff61cc438b8469033e00e4a8356398d260124101937f10564c5c308850320ce1f64b944db7969a2d745ac8b5b20822d4267ac84f0a9611f467a4da9802a58e46d48c1518062f3c6db8ba89b535af44278a3b135e21cc5b38da916dd33ae6758a66aeff2274bb040e786d6039abbec2cb06d55dee23e8e4caef32d346fa8b58ae9b047c084573f84065cfc415962b27065d32bbbc8331056078418a5775976a2eb46fa8b9698bb31745f3576d90664382b9fd62b2e7e310444b972aae7f58ac620973f2ed95dce60a8bbd168a2c1cbb8c0791b815dbe8868acaaedb310410188a72ed71fc40225769978618ac5d65767913220d2b27d64f16595d96a4686e10f1e557eaaf81aaa187430c5a757639b82046c7a9576191c60112bafc1cd2ebb028455e574796c63a34584573f913a5caa861c3d117013e567468af09b6b1fd44714cfd9b6a111cb158cfd105e15b46ec846f08da11c41e38037098213143b987792eb2430c7ca867f2e7d3e56024818f0ada20cc7ca87570ffe5a643498613118e05140a69747011e022c1aa80eeae8f213c51a8d1301d25d54ba3575b8c562f92baac35505d13e562b687e91f29430e08495090a72184a67ecdb519fa5d54b4f84472186213abacc77305121de2babc31f066e2bb2baad70b0cfa5c4c3078611098212f41e386cf028a58ca67ecdb519fa22f2b6fc87916ed430e51a8d7d2cb25b7a7d1c22f2ea533f66da962b19fa430c3aa84ad097a5bac7d186932e995d4e0ea819eae9f2d5cba78b3aaea32d745a0974f863e0b6aba6c0450fe25caaba3d7472e972ef45a28e1b160d3e8e6da8fa311795d260d7819eae834f8c0768361030d4b9e02387fe9f4736d4b158cfd21861d5477e8461098a111c7d186190b1e5314b4c9741105220b442191650f6e4b9cba48bf918062d845a2831f291a26740d081c50466067aba4d6992e8f213c51a8d7d1e4d4b9e0dd82eb05d25a2c1ca831706b6593451a8d492e8a2dec5c98bed16c22c1c1e892e6ae8b3d9c4454f27acf221cc7938b70ae871fc41178774ae831b6c46388352d2b0ad40cd81af032e099c21a821aad1b213c51d8c950e16300c51d8c950e1651664398b729f4758ac3088cfd218636d43aa84c11dfa118426285952c663e8c44b814d028a1a748879459118d430e39f9741244211acb8993bf006e430a67ed62b1b6a080c223875f0eae12b4ba096950b1e531467e9601ad1a5c9a67ec7572c0233f2b93c83f2b495a56b158db50ebe1d5c26084ad2e82118422396952d1a33f42ca869d010e1c4cb93568d8dae4044349889d07961dd4142804499fb591c90e968d16e22c3c7e48b2d1eca1ba419a8cfcad2b58ac3088db50ebe1d5c260974108c2080c22385952c663e8c0a687130fd2265c34e96952c8e487451a8f6516e23f246be86e8ae831b5c8088dd9078e1de48ea9508ae7f184c367814502115cf6022973b83b60c34b9cc315069e02cab9bc8a72e66183ab9ad0a1088e0f1c307867d2baa38f44278a351afa58bc370871aae6306ec17257198cf23cfab00c2cb2c0206d4b985709ae1256c4b8c8594ae6714cc833573184ae0baab97c95706f15cb65b283dd169136d6b158db5105e15b41e390b29b6b36d4824572b8db654243ba56d18db65b42b94c1032e4f459401d571f8c1e5c6430a56c5a4421d6c3eb8eb09b6b58acb62971f098258ac3ec8db510521dcc27283c70b2a22647d1c61122ca1ca26dad62b0fb236d44188fa29b6b36d4b1552e397d62eec31592e2ae4b38a4175571fac565c7cb8986530d1a5a644278a3319de5c84439972396ce2dac6fa8b72ae432f3c6018df517515c7e39b86d7244242cab8ec34521595c6e18681e100895c660a88e28ae2f21242dd4c1b9836308c59543e796f60f9c5b04c5198a23212874cb5721d21b82b8ac5c11afd5c4e910846b0a1e183ab88cb7b07ae2e4ab87c1a716895c363498044ae1718ec6ec56bf96f630545938b6117260ca41e896beae13183cb19804920cd5c060ce804503321f9c4118290abbb2fdc5d9871b1ea53d661e88b888f932dec5f68b93168a477458347bb9eb22ce21c2c3850f7e1eec5fe438597fe1f24603437b9d722dfa10cc67b0a75080e1c282190406143cb8095dd2e121bb437b872f0e9247dc2b694c506f65002b84d5dd0406143c1c29701043211bc23594c50e765c2436d9400ae131024205902eabbb080c28783850432577437686f723ee15b4b83c2d11ea95c16166883d10690dee20483f7106e0b0c1bd8834abbb080c28783852e0208641ba8619088e11bc235858f298a1d4c39d90a12be6581c20383f712f257748e2886f279a2e32aeeca4f1f7a5772b81c86f17e55c063a0874d08d55ab6143828104cd38f6b5596ad1766) (ReplayFast.packedGroup 6 0x30d49e64d098ea613044548e930ada1654034887316e22c3c7e48b77165a2d946b283a7065a3422749c56d236248842358759006e143cb0f835d1d265c7c17351b1915615b441b84c10ea646c45bd8bf917da300c6088b27172648542c78e89266b2d847f792cb87a20c844b7898b1af548562b6869d2e1146c63a9856d088e21cc8d851ed963a2e2494a8b569d130b1c1a38e892cfd46c641b8b71161e2dcc5bb8f6516ca1b846be8a251d161ee434e8b74946331444568a309f734cd45a04a3198a23b5c41b856d0dda20d43a487410dee080c16583c5146253147dc96d12c553ee62fe88a72e661fc43b882c304cd28c662888371dae15b437687410e9220d410188ab05961d1c22388630ada49542ca806914622d9c5878b7b16de2dcc5bb8b2d16d62d9423e854b074e4b2a518ca31168a0b3cb654a3180d25b1c5188bff16462e3c5a0832d059e0b6c5ae895f189e3fba518d6c700d23ee458f8b8b167a0cb416782db16b236044c48a309f735b1c03491ed059e5bcc7dc8b171706442c5a84fb9a3622c4c588847d0a963ee490a51b1a3622dfc5a5847d0a960c6c90a51b1a2160cb45a682db08fa152c8d852cb865a48568d882daa3db2f945f482cf2dad3b5e6288447242a3764237846d078e1d343a988ad23da3b5c9658b711f923f3c5b452cbaf3e21cc5fc8b2725962d128f6c8ab2f623b5c8f68bb3177a2ee458a8b8116661e2c54351eda3da18ac687cbf9164e2e4c5a281a71a1e290276bd61f006e3a4c76b882f2e3e3e0276bced7031e1de4b15521598a222b42238c5111561d043a388370dda376cb4786f723ee00dc74988350ade5e1490a9786af0b2d9c5bd8b6f16e62da45bb978516d55e1ebad85772f3d5d6e4e389af10e65b9290acc5111565ec462888ab0e8e1bb46ed968f0dee47dc01b8e930e821d2476b92152eb55da6bb48bceaeb75bccb6596c72eb62ed45dc8b151702442c5a7575ba7fe569431596d6ad975b2c5c956d797da2c6c5c38b552d8e442a90acc510dee1bb48fb803704061d043a38ddb2d1e3a4c41b88351dae15bcbcf88ab27fe4854ad2cc110c562fa29ffd75b180548564558837088e47b43158ba9179e5b9423e854b135647c468980912e960d4c18751ed90e62fb276bc0371d8a22b4b0f4e93906647b267ecb151fde2d3a628d0492d32080c62893ff1dae33f437687311bb64854396856d0c76163c3998619109e28ec51e89af13e2435c41f8025088e2c9c6088bed17523ae42a5865322aa1adc45392d9160e056c3f99733008a3a4c0745215907e56943f486b89daf3b5c82451818c7622f276bced72d313fbe0e58fee9daf080c62893ff19fa5b5c2329255298a163c2b686f70dda111c90a87451162460476b96bea303213c51d8c95135e5f5cbc3887316ce2c3c5b98b2d16ca2dac23e8f912302128abc3d6ed05d65df41765215840631449ff8cfd2f9e5b5c23292550b1e143c22392150eb9495642095d124aa413290ac619118e5b6c4278a35147635244d78c952dca59e490a8da92f1a0e84bc95215af0e222c402887316ce2dcc90a8b6aafaf095cbc387b70eea435ab72cc03179e30445f68f5b17515b5e22396990c325b5c43996e4af9f314467e86f70dda18ec6ed874b0e865f3abeac0a900895f3e287863f00765f3c459962b2e860b0cbe9c23304cd5f464398b0f16e64c4c5a457cf8a1e18fc01d825711660f14b1587790eea180444b8f8eaf9b16ac41a57cb8ade19e430757c9827e30dabe3c30d01a20c52be2cb6707ae2dfabe1c5d928995f0608b8426af7f302c5f39389176d5ef63c0880c9e5354b479457bb872a01a417557b9859e0c52956d2ad16815ede4d88a2caf6b30145948b6303965ed28c2d18516f95ed660b884f14763254b204d378ade34dabd9c82b23a95ec65bd8b6f0c562da2bd5c1552f555ebe4d79154af5b05342df57ab829a184abd4c87910da2dea9c2c4e727095e9e1558266af335424bcc57a5968e0cc45ca57a3858e0d0c17257a196d25e7e4398bbcaf3b42dc3074c5198a24122bcdc4e70cf6183abccc77515be067abcbcb8117264e245c3561797fa2e8c895961709415e5630886150d22419a23bc47718755e4e5b38b6f1eb62dcabc8d2370e1633740e6803eaf1f2f9453b8b9caf1b2cc459c8f5b16795e2e011836d04355e265e38e8d15fd5dde5e48e8d16015cfebbb8044aa0f229cb998612a97b203c125880a99eb2bd458a912d1701314667e86f70dda080cb9f80470d2658e4a83972718a220ac419856d0ade229c3db8cf511665e2426084bd0e96118c36782c32f16056c0ba8147033e00ec0f48267061e0e5418b978d182a30445938b93109e0a84a5e8a3eaf1b5af44278a3f11c221cc5878b7729362d92bc4d699109e28ec64a97892ee7300cb12cbcf25c729dc5d44cf5808e33f437b86ed088e231c67a874b08c65e2c0cf81e92c4a3fccbb992e318295e2e3b882330c265e0e081803aaee7213c51a8d132c4a3fccba5884f146a344cbc1977316de2ec457d83a119355dce9c4805a99eb111cbb98c1518222fb46018bcf19ea2ea2bb9d773174e2fac6008bcd1776303cbc2c54b08fa4e2468a84a0aee7213c51a8d1310e65e126d4c87316d53146101973f0d2633f4b1c9507262e18442819729112e5cfc349861102064c5c281803b0406)) (q (ReplayFast.packedGroup 6 0x410c2b682c90db25f3475685f11182439616483b72a5d410e164875b03621d6cbaa8f890be21a344604d7990d215b421584c11dae163468e86bd2e25347637b8467114510ae76b88690ada080c2238595289a01a404396a50856410cbda971321ca347439c96c50db21ce41648ead2dfa1c4446083b727360c5c6bc8b25182a2e9c5fb8bcd18122d7c58280170f0a026c37080c721c7248c5004d79909e28d46be90e3164e2f3c5d48b611af22c1a871d0e921c642f457e8b9f163a35e45e250e397462f245808d7916413476434856d2d4a3b5c21582c90db23472821c2c90dda1cb468ecead117910ae76b88690ada080ca268595010e5a94871926f0a064efc821846100461d6c8ea965d2fce583c2158d1d118149be164926ea1c7597416486ed0dee119c8719793a87a3282b2ec2c92cba5f3ab52c8690ada165476b82032f265a94bf5873724425c4c8ea97e29af3026c6bc57e38cf6208cbf157eb84063b5c43496a50ada1654bc997eb24421d7cb8991d50cf60b2436c81b103b257d2bf5c56d0b2a5f6604397b585925ed2b52c56d0b2a5e4ca2697d92d4a48843ad80232e26475433d97e7859206c4022823703aa0ac41c582e304355a962b685952fb2021c1648461115e50f401d96a507155f66bc9808705925f3e3aa97b588c249babc9c0872cbb0b24233926fa87a3176650803a90d33b5c164820310d2143cbc98dd890d3080c76b97cf05923174260846d08d21bb437b80371ca65f34434872f0e5a17a445f926f1d5921a676b82c904065f3c62e84c108da1bb4be68469006e1bdcb2e85e90bd61d24434885f1d8a1bc4174883501a6355cb03970d2f6a067abe6c56f2f9a183ab2ecc5d098211b437b8ed70592597443485e51fe959761018ed72f9e3174260846d0dee111cb2e86f12c0e19f49bf882b0c1d5976be585ef05921d747c480690de25f629a1c04503aa57d262eced704065f3c2238c5d08de11b401b93430e9a1d4c39d965d0de25f9c1ca83b72ecf4284a8386e1190e35f45288a252ece2c9c6018c1118162e4cbf4c7b91d155f9e164838b2fcb063c762576790de222c63896398c562edaa83d70317f151fe08386932a0d4d0e62e846d28fe1cdcb1c88bd18ba11b4a3f87371dae58e423780372b9a080cbe782c9088e5804aea90a12e6a213c41795dd146a4d0c7298d7d03421ba2b1ccc5d08da51fc39b846f006e3b5c10197cf2c725d9cbf282c9076e0e2c0c78e52afcb1cdc45f57e385921b6402281e3046e0a441c987130c1220d2bb3d26f2e6958e676b82032f9e1bc2a3fced704065f3c378960718ba080c76b97cf28fe0b24b0796392fc6183cb809766ad575774372948d2d562eec60a862b17d55d9e1649766abbb57745fc547fa8fe317423780371dae1d5c0d88e53118d51fe76b82032f9e51fc4579608a8ff3b5c10197cf18ba11b4262846f007200dc23884470eae51fcb0457d7820e19fc309547f859219f430786130d9e20ac08388b3114e060c37881b121420d6c3db882f2eda3e24160806904360714beb86e113ee321c6658a3b0e1651fabebcbf71b822eca7d6c0691b81317676b82032f9e0b2437686f71f5a1d0439787490e8e47dc83980371d8a597446182c9088e20dc92a88350de25c340cf8c5d2f695c361c182372a0e0df4b8657b583d2065487083930c12229a62ecd57068e49e404882e9038a01a462e8c0318222f3c5d4978d17d931768798c5d176a2ec45dc8b972f1b152c23e91f098bb15ec4e089c7199633bc4d785a52c263174b0bc86f2c2d59764559608abff355c1a397ab2e353eb637b86ed1dae080cbe782c91f5a454c3988469006e394c9a186f722a622faafad65d00894d0e75688c724df20fc33e926f0c264b64ac04fad8dee3b5c10197cf05925e343a18469006e394c70288c11dae0b2410197cf2f1a1bdc3a18469006e381428487450dda111cbe590b31f5a19ec33f8045046e0e4c0cf860903c257d27d6d7cb092a394c30786130d9e041c0ad8183102a08649a18069019a5f5cb9f97b52bfe213c6e08a3b176a2c545a78c951f594d0e16482e905d65b3c18b83952f6a21d46048b8d16b60f749a14e5385920edc9398e529c0b58e43768ed704063814bf1c82b26fe1a44bf0c609195a0112bedc7d921b55e3676b82032f1a1d7482d97db117d5f7e3b997590ffd5f6e76b82032f9e5e3423480370a12111c92a97db0de25f76aea884f146a28ec68989af2f7e21bcb7257db84065f3c3ae86f7059257b482d86ed088e19f430986cf020e0e0c0c187791f1201a4becd7d710de30546e08bbcafaf30246e08bb69b6f36dc5af578d8dee0b24231943d2f195f3e1648503078e5e4ea1e86f72f1b0e2c78488a304621ca2bc3d7ab016542d602590b4ae1315b4b6bd71f0b2948566018c11164e2e4c5b087bf294531466288c18a363587c1724f0b96163aec5954ed794624122749c56d2e3e56c483380491c51343e5c68b5b17fa442c5904d09aeb24e147854c5196fa30146098b29172a4a545b14a3198a228c4397873b244211ac236850f0ada343a518cc511dae28c474988ad1a113f367e68b2c9d2715b4910846b0a1e343eb8f88630b2934265188c511dae22a474984470ea634246878b7a9a1331443a98ed7146222a47498d090c3221cc5b88fc916ee3d945968b651aca) (ReplayFast.packedGroup 6 0x3b5c1018c471e3a0e04307861124a2329483383832bb60984025914d2e261d4ca6d88292e6e581a8a6c6ed0e92536a260d32314ed0e0676b8f1d02fe311c8a68615070204141068375042e080caed95d7106e22a4aec8f55033257fc41b84472c0213043a98595280e5f1c4bc886f167e2b5c54e8bfd17e62c845ad8ad5180d57feaff846e9d2b3a548748ebb1639580623595ff807222b41e655d98dda20d2aebcc472c0d536eb82960c9e3b311c0bf8ed704063c7492882d119413c768a691d52c0e1a441688f1d0089311e0bf8ed7188e536c30786112a523294083826109ce1b6cbcc54db9dae080ca6d4c479dae080c51b420d841a3b5c1018c4729b7536c37855cf8fb21a4cb9554db8c16405e1689016988f083476b817f2a5208d430881070c1e139c1018c47194a098436d904521c201129dfc1d505213a5660195f917e10836b038e9502fe3b5c1019795020e4efc10687512442583c02287e7227308dc0ea82b1052108369df8ed702fe3a541068217040644e4bca810505a20dd42238c7d0fce08dc1c5839511620f34156829103c24e6e4bc886f1af144e676b82d102fe080cb9b9251105208c489c939aa77f3b5c0bf8e95041a085c10187570eaa130426284ad2ba24efaa3fc8432e794efe1689795020e4efc3488045046e0e2c0ea8105088e5cd4230803b035e348415483b91052086cb9e83172d9a575a9dfc2d1088e5cdc928884304620e2c1dc96d29d2b083437686f71d2a1d14b03939b9dae05fc168883511320b44307925120ce08c402596309d2b3a54b0352518c1e1844281810500753a5676b817f0dda0b4441a820d042e080c74a9795020a1bb416888351082210c37b86dd088e140c833803b0096145c12082311a4258c41c581c503d61d2c1ca83b91b6e575460d8851147628cc4d78c95189e58ec17b93d5001e0bcc0d6813f1266494449083d904f21c2c5c5420d9dae080c106901127724d0e168823d26430114680c10707251d7e39b87392d8908360bf8d01041a1cdcb89875f2c0d410ea4686e10f0a32b26bccc0917e62cfc5908b5b034e4f523afc737244220fcb0787df0d1a59ec4718c7c841b34040bf8ed7040635e4ad8810726421d7c39f9713041a22f2389c5350a721caa106c1d90db20b4433d8045208608dc10682910e2620d23afc2d12b6204143af8461007608c41c583b9117d4c8641f97370d1a1a44b3d80450fea5d826bccd0102fe3b5c10b846f08da0f1cae680390e7e475430781c31af2581a937c2d120871b64afa81e3008935e641f86911af220c4b7c4d798db257d438b97609a4308c40cf4d019dae05fc37696f92c0d05fe76b856d1a020f1c378960702fe15b4680846d0ea61d342378039006e086476b82170406111c455856d06ea428443288ad079a541c84786e11e8a27fc4bc8d2310de5efa680c56d02fe3b5c3a3968f0de2340268acc0516522eac5e88b63172a2b045844d01905e05fc2b686f723ee00dc10c8ed7042e080cb03856d011e1d1c3a487410ade20ac22388ab28fe218c43288ad030e56ec25d886f23ae3454bdf44bbadca3484b6e42198e5e1cec236417f8ada05fc1e3882f043242cc1018ed7043212ecb034cadae1e2c9a25dc83310564dfc3048cad18f9086610c856d02fe11b426284c1078e11c410b8ed704061d5cb04856d078e1bc4415856d08de00e401b844728fe15b425d842b00961a44aea90a11a0237e4aee4d018d9e22cc0c183cd0582423c10d8317069e5764aeb44bb8ada20cc0d0818f2d560e2c45983cc843305fc2b683c71dae0864b04446997f22c9c55a8b44843305fc10b856d08de00e4236873f038657341e38ed704065804680417fa0863b5c10b86f702fe13042b684bb2d1e15bc2f484952fae11a401c8037040635e445d856f0ada17a4beb8833105e0f3410c4d798ada5a3c76b86f11af105fe0bf90438ada1cc4b4786f71dae080c3788d012c0d07be04d81ee9c0b56945dc4d01906620ac417947f1a02423ca6d95f49a0320cc415882f2e1a0e4c0cf86090e2e229a0bfc6f702fe340476b856d2d1e11a42848039006e15bc24a82170406381482188bb0799410ebeb8833105e086684795f5102a0862702c56d2d1e3b5c37897d708d214246bcc56f092a1d7421582190f6e57544278a3b192a5b7468ec86f17462ff453b8bc89a0315bc2b6817f2d1e3b5c22386f12fba581c2b6817f2d1e20cc702442b906620bc9a1417f8dda3b5c10184630e8605fc6809609106610ac82296069a0320cc4158d010c0e1824378838d2e1a0e4a680c83310563f64463842b0c26041462ec03b077232820bfc74308c61d2c25e88330dee1bb410b8ed7040634040bf867b0cfe5f820bfc4bd10663b5c10186cf2b9e10e40bf8c5c9a0320cc415867d0d9e229c0ad88b308561bc43098105007608c41c5819f072a071468095e121fe214451f88e110de21a66038b8d29362c82215c8332e66183480b42179dae080c16488690856143c2c794c5287a085c451442b8856218c76b88690ada10ac16495db08563b5c434856d1a3a080c2ca97d92e264884b0486530ada4754a2682c9106e495434888352bfe1bc4b809667214235e492989f719de21bcb394d79a6422fd268ec2c90dda1bdc233883510c250fa215ced710d215b421584c10b1a347491097131af2))) (q (q (ReplayFast.packedGroup 6 0x49fc38058118dea1e94a1c580f81020bb2615c56d185522960ca81e1114960362df84b50b7132463be8c90a38723a48e158098546203a90fcd55298a487a974d2e930125a12c05c87316f95fce2b680872fe560269749658b00b0504c02580781223a42c02c13b01912ae60a18ab8af8715b431d97c2afe315bc42496b98daa3e62b1bcb0f06522d22a69c6f3042d4ba6a69960725661e9c3d2963725d149062a59240a5d3041445f94f72fe2600cb5c876d09ce5e3c97483f300895ae630a88332d71600ea94861310661db41c85801a71621b46018b6117261efc9db5787862a0c341a59786ac6f206ca694d55a98a379a3a1c74317511d7e08283cc8e872e5c3158b9c8d9705fc38081b902fe1c040d096370e861d14a69818f036e0b44c0088b10bf60414ae48393079e226c450840708161bdc41a8de706d615bc05c86cb1aaa21bc3af580185a205fc1c583911042226c08288350076183428a5637a9a605fc38081b92c6d5ffe5d4847d179d1d7e3af8bfcac6f22c4457818f036e5314168905107220e2c3019636affb139437857fb8cc237d2bfbc2d107260a44ac054d3a9a65fdcb0357f9a87a0e32bfbc6d305a21bc411e97f509ca139c3ba81b700761ffc0829645202d5fd6378823d033e139c3ba828d0ffd5fcea628598afe35ba445e57ef98163bb460857ed8ada53142cc93eb0b2159461dc908f1a41534e0bf87452c0e534cb284e459c8a213ab28c6d31ee21b4c9c392f1008a041c80b83cf080a5942ad4c3572b515e9e4369720a9a75a74b0386d302fe3dc4b03874302fe534c369884f2f4e1c02becd6e92a515e9e0c787750f6e5e9abe3c83307255e9e51d8c9510da5dca978c7dd25e1331eb228cc6add318f4b7454d3ac36213c5198c4f0e8a05fc369938729a61c0487e81a1031e21b43ba8b27168a2d843ee81cb27aa01141798395020e0f3c1c757358b7e02ac2f956e783a616fab66c63b0b21578e19f8b06abb316442cc80850be1534e36a94d2a7bb4a6ca62518184c253127d5c0391f554176b7196e69aab30045dd8b25174e2d0c5af8b0519c30c6c0e58d548ebf2c845ad81cb19c11bde6018b27182a2e4c5b095e3168917ee13083cc84071b0c2da417f842e080c0bf850f0e5e5cd2101c203042e17ec37b9727107e229cb9987f325b205fc3af962b1bb215b476bd5810c2d1d7e10b86f7107e05fc76b87311bb615b4b66471997562fbc9b08c128def085c0bf86190dee1c64771875f23024f7238cc17f04061c64a6297c70e32085c0bf94c50db25f6238cd05d0def05fcbd382171dae15b437694c50dee0b44aec87191a415e9e10b87312f4d41766ec817e842f05fc287821720ba11babf5cb91074e2d0abf0c83b0b7d5f760928616a0bb417476b50c7a18e4612073c02501cd5f3658b8bc71d762d42b78d6f12d51417637b86ed042e05fc28791f720b959b64198603253546b65d8854b172d417682e86ed042e17ec0bf850f0406111cb3697cd0ca2041409893f328660e34453883323595f3631f97dd007559b630c96a910de1312b0bc6c32ba145c6a1e82c91d89453641d9170a0bb05fc2878203229a00ec082813120b94536101817f0dda5f8274ac1072d5528c658a81cb169d13166048f53176d085ebe68a31042e17ec0bf850f229a4914a9097cd040620dc45387b7115a21949bf863b298a163c32185890c32111c1ba8c4708d613143a996ab0c0a041c0c380f12da202cc85082d104620e2c1ca830f12f2222c5278fbd140e57e474a51d792c607c28a6d7cd042e20dc2b695d905a23b5a623c8a305920954623421782fe18eca62850f0406085c76b82d104620e2ca7b88c6842f5f3410185fb26fe210c416882902fe162428791d7248a574431d94c50b1e190c2238ed7042e11acb369433098a181408395bf0c9622c40c380e92d8208c41c5839504c257546bc819f038a45328ebd7cd02fe18ec2c4850f0406111c376846524aa3b5c8eb97eb097657544278a3b135e585abf5c63b298a08d432586052fcf5e3c46351d782fe085c232863b04065f342c492551dae1bdc37694c50b1e190c2fd850f088e4dfc3a2882d108650cc01295bf0c0a041c32588b1030e03a4118819f038a475caf495d4a3af28ec4d78c9523ae21bc5e78ba91b2e300abf1c1d52e915f86b0397ddaf8e192abecc64b2c0d5f360bf82031dae581ca6282350db65f32be7d4f7146d5f36a6287792f8f1814b5557b5857253dc13357a79bb605fabccc54b17515e56b3c8c10af1f53dc1c7575596ce2dbc7a58b72ae7b21bc5c657358e7611aab92d4ef160d5c3e5b38b1317422d347f78b7eae1b0a2414293d0adf303a41b856d390923e622fdc17f04063b5c28785ff286617ecb62846f2d9b0b44aec56c58bfe5314b55c2d1253559c6b388b44ad4b177ca2654d7907a535ab43d7690c565e3ab3dc2c91069585eb0b8c70ace32ea45de8b2717f22fb45688b06accf5a1c5c6565d96aa18ac5a75639ac722f9ab07c86d242958265d18b21167e59c45db4381a9ee0e0401d5603a7b25c92670cba316423384580560190421b3aaffcb4f1c562bd27accf5916e1473642391ccabaf0abc21f8207052145364278a35146635f46279043178a2d5c7158afc9e3b28cc6779720988f50f41c54381845a5e9a106cba3189a580a0bfc20d02fe) (ReplayFast.packedGroup 6 0x93c51a8d1319065d8c27f9140a99b5334b4e5851902a1dd28bec7a322f95336a669606b09f0ef40dd984d85920b92b00c8210a29371e6e39600b09700d416483bd037657b2338c1430ce160b636d9387305960f609796e3041e0b9a71fc1a11c7d60b602287dd2e555336a669658afa721cc5b757cf835e5f4abdac87316cd533640d94ccae232fe4b00cba91bf62ef2a66d2e9124a00a4a66961b0ca604748be823500721b6c0d782d122ca5d24bda9600a99b00a43a88653299a213c51a8d1314763254b8897cf2a5215bc4369618af9f08f4329982d2f9e1942c16c105026231dac13d29909ca1de2be7c4e50eee1de43ed87dd2b0220bc30b529985924a6401d5711ae222e845da93ff19055c4611a86db05a2459470a9748ac031edc0e281d718362672af1c82f0c02192aa95c55d307945f61de82b722f95336329881522ca5ba4a9491cf905e3a628bec2350376099a1d9c6af18be14644de83b29cfb15d49184d85820e4a6c6aa4a138db60b4482246b38de228dc27294f6805300a4b4e4665805a317c4df8c370a9e39f2331c3f307ea01121d9cc370a9e05843594029a5d200a4492411da98a54aa014c81b2c36581c0148d8502fe1994974875b111e200c08e84192cb221e44368a8315c22c9c3318b45195a0cd455a8851146a35f46c086e5299e0b7416c84fd02320eca331d8132bc645f208ec76110da319c5418ae1164e2e4ca668a3b192a60b408e8b45195a284a08ecb271726533451f88e1147a27c419d8ae115422a0c169971130262c1c7508169239e108408e8662a9470b24a1e98349b0b05fc97496cd0eb51996974875b2c0e00a444786652c35223e3d084e50ab6118432085148ccb206c974875b2c0e00a43298d852cb221b44478b2729462e4c33287db0fba01141fa97cea9475334a518a3b304e325466b46658ca65804a7b82d10cc9610e0298055084961066f3982fa6565ca471458278ca65864c138b60ac034594a954665a98a08d433287769b0b15b42ea863b1a5e5804bcd881b102a0514b9540298052586a509cab50676533451a8d7d1b020b6453086e5074a13f48a0479b8a321c22332c60507210f5e272855b0a2900a697489250cca00a41eb879b1b0a5dba3cdd02314260f5cb03965910da319c4278b93146a344c882879b06520cd45b08b4507e20edc51b479b946a36046be876110061e6c8be93c58f425ff2927ccd91c991e6e5418b45195a3b7ca67879aa2fb4f14c2083cf18a62d82509c3d722f9198e5198a5710f228fc4708895305e1f3c8b043d787ae0cec92743d7ac0e4ba43ad855f14260f5c33f867b2496198c92753c5aa5a0b249e28c3ea49721b45704663a04610644288a3b192a60dc51a8d7d1b425964436924b008a2d1411d943d05925c441c58c5308062d821ebd2e910a228fc47096070eb600a41eb8663249f21b49275835871a4f161c58105307d198e811841910a228ec64a9837146a35f46d0855f1426198c8e093c5305d198e4288a3314ae21e420c8a3b192a60b4c1b8a351afa368451f88e119de344c2af8a1310da492c5a29711112a314c3e78b610cc62f3cc2385a3260627e462f8421026e30da9e2d71124962d12911ca3d13e228d46be816929ca1adc8ccc4f50dc100a6014961a94271e840bf983c8cdb60ac62f4029805219964368b268cc717244248d7f015e56b440d98428053213c33698350ca64ba4b03875b00520ca419f886d2c322d849118b068497153c35b402994763254c169837146a35f46d08a3d1aee25346c08d130ec21264401917d10da2b84b0c8bbd17262fb4331866523322484014802b1332069412588e50dca07ec0fa8451003607140e58a13278a2d845a2806d10920b1c1a0857906221aa4c24c0910189610eb1684892e55466651d8c95305a60dc51a8d7d1b42344c3319198a2fb1064460466d909e4ba43ad855f306a581c51a8a3b147e35f464a88e1306245f4c1e984310da60b445d8b932e220cec336582d83921f443855711879e5c44a1e8a368cdb28ec64a9837146a35f46d08a3f11c2344c329982f0cda1724c25982d16c119b65e7866d3091612e32985c92c5a11cc4478708b0932ef45e798470cde4c0c630582f947e238451a8d7d305d611e5de84592d52611627f86e0b0870f5c19d984287af0f5cc21c8bb156d0f5e02a805307ae1092c20d52d058e0fc4a23838b307f08d401d583d8f421394c1dc63d0a290f5e02a8053079e0f5c2138ab330730e5451b517d94763254c1b8a351afa36844a6917d10da2d145de924b249d60de00980110e1945f6555833522f960d69748924b067139428a492590da2fe207fc925119203fc9ab56cd8ada1754b665831888e3b5410b516198be27e48b08c36b05f52444cc582d9466313c51d8c9503961c3417c8473012216f28ccc665233160ae22c87950dc153460b386b68a3f147c221479b866a1e6c50a88f500f60b72509c3351242284ca67879aa497069c19a8851146a35f437284511b022ad453094d124960b72c14c145023e060ac13c5c32c5960962e08590b0470244064553d807254f2c10c8731725607e75d8b0eb03b2e845ff8e6517c9606e6038be72256202ac07c317301e43aac0cc0490cfe3f8ac0bc6d31ee116de2b786790b9216dac0ac6d30efa06cc38058138bba30aa93fc1bf0da6)) (q (ReplayFast.packedGroup 6 0x206c0b852e9905a0b9a927c131105a60f28cac35b01e20844176517d91163e2643997b099ff1ac4be9493f90a228ec64a8a351afa5afca2c96bb1b421b84439983715662da45878b4907af11449274171805222c467f893f00521f641eb9601006e1b6c9c381710ea2124c4278a3f11c23e242f995d1059606c4c1686932e5218444158ff526fe0c5c1a183cf22fa2ef45d88b8116d246f457a517d909e28d467e8a3f11c228ec64a8d131afa45ec03482eb072a4ba43a193ff0aea11f4aee86e12f2e1c34a48936f232945ee2bc857b0e86115c38dc71b17f13e2604082cb03623e2267ecda9179d05c601487d90db61dd49c39601006e33fc0c78171059660b434997290c2220ac7fa937f27b60dc20b8c75b0932580401487d90db61dd40c783d7006e33fc49f880301020b2cc16869302e25ca40998611072a20ac2b796cf29b24dfc42883cf1466313c67e96bf22fa5afc4288a351a9236a451f88e1147a27c45198cef147632544a68d131afa5bc4b5d888b0dbe1e5c8bd4cfd976a2e0467e8b68ac0333fc0bf8e612c0146564278a3d1aee546cb448a3319de28ec64a89af146a344c97493ff0e865da456198371e6629dc6fa917d02821494583919517d94ba6c518c831cfd45f6315927ca2f748dc6a294592d765f4cc508cdd3056610c439930330a245ec58743d7a5d233fcc52917d07ad62960bf9601ac0200ea1ebccff02fe1d6c1eb803b1cc300a4700c7d922c933fe01488b119fe2ef449f8fab005221cc7308b6899ff24fc30c802919fe1d6c7008f533146115c73f58a3af6a2ea2700c2c91c0204c4c1e50a583620bb267fc93f00521f643a890a519fe04bc09886db270e1dd43b9818f0bfa0bb41b8884327b64dfa67fcfab19fe00a2852c751127e429401458a19696314c588577d98a62d22852c7d91c0204bc09890a5068a1b6c3ba818f2efa0baa730c2c930e25b8c700cfab19ff1b6cbed49a5a21a33fc8e08cdd246124fe4578028920b020c73040f7909e28d451d8a3f1cee35f47ae8c9503521b84c4a845908a2317c016893f12b62694482989f0546203440887c121ea03dc9ab809f013a1214700589f992a3d743e1870b04da2032c4ec39f11d94f1e9e388c8a4171f0c402920b186d626e0398ac4b13304dc0b65897ae3e4caac4ac6e3158a1b8231cc851146a344c6be8e750dc206a431c48eb91d62682c49d10f0b29624619283db1e7118e622c8ac5005a18e48d0588f965a37fc577588d9dfe15942968772b1172cb419b8aeeb113296c44a58878bba1642730c56d1cc16216130825d0435620e32f93b6b103020c92155178ade545a631c10518c64a62c3cc2b52f9d569e3b6819ea5d300dc01a823d25312496270849681ff178c1ad808102fa368a014d69f109e03fc97480292d3e2fec6098c19180a1d5cc3c8925146a28ec5198d7d192a313c6b2887303422df4ad39606b0134cb4240980598760bdab16c9f30239569e36d823d05a2067c0e281d70e162d8cb3e87b705e60f3c81055758f1618ac42795b3146a344c6a4857905ae222a492cc1317f63064b4f83552b6606844925465a8ca5312649cc9305d91a8e31a86a2a77b23b462f89e111ce19cc00e98049f0b326c4439088924b36c485846b3807e43d44ae98088ce319c444a40ff805203fc45e466f85965644c3995a72a5d03fe97489252c3661e401492e92d3e1d543ab886d01fe213c60887bf147628cc64a8a571b32365444a8473038a54c4b2c83cf0cde520c8438671879e071404882f1277a2d82337c56f0cf217242da8829105a08f451b86b32e92509ca9440ff80524ba4b4f875501fe213c51a8d7d30625b3207fd69f01fe213a08bc1d52ae903fe014902310da30443df8ae115422a0cc3c92e92d3e1d5424c875703d617d451a8a3b146628f451f8d7d1a263d7464a8c4f1aee60c46cc8d9508e614847c28b450ce2520cc23866f0b3e1204b168b0700f20cdc6ff80c5018e045c00e887901fe2392b16c6a506c206042f1801f01e2133c034808f0a7a15e408894bd13bf00b431cc9df0c7119c63298ae115421a942fa859d0b9216dcb16809116c261fc0e686709f0b0d5443c8f8516f561fe18f82f4b0fb08f40cf587b8db6067ac3cc029117d61de093812905cd61d65778873160d520e4368bcea07b520c81e58738bba513264ecc9d2a6561c60c9818f304d61464768c5f124226f40b0824a805300a460c9851216161be0e2899c9a430b446905851903630644378c0d047a1b6cc28586d92c260b2c35c6e51a1a00cac34c2870719619e0bf8514b0cb0424309586392ea0be2c30c22d071543e64b087dd21f1617e19895aeb0b31394774569dae5260b2a66c3970662107a9bec05700a61ada816c2b72f9d00a6b0380292d39371e167902c80534ba449280292cb136f631d97cb24426162014cdbd0051204e424937c805300a450990171026041cc16402990da53344278a3319de00a43a88dc7146a35f4b9083cf112a1edc36d823d1dd20b4486e877509ce00d43be811d0dc61a3c0d080432be96176a62985b8f464592b00c4e52c01616631d856d30492b0e02b8051158611f4252585788fa43b2c2ac86d1751614e16683f1228353dcc1a4dc79b8e5a7273fd6bb17f1371e3b092e900521d44401886d15062b845fc8ba9177a371c22b8e7f109e) (q (ReplayFast.packedGroup 6 0x22bc1c486530d1a136c1698a79109e28d451d8a33147a28fc6be8c9519de27c4470976f041a12643a889a510de2a0c5508c0317f22e4c5de8bed179e611c593940d0b460cecada8cdd1332317cbe4916093331e244cc49a5909e28f44f88a3319de28ec64a8a351a2635f45f98bfd18162e345f38bb716422f249b6982b067626942bc420d909e28cc6778a3b192a28d46be820d153660bc5cf4a79859200a444c88a10d261a442b6970110691e1e2ff93dc89b700a41c4868d0ca622bc0b8880309b6213c51a8a3b146628f46be8d81192a33bc4f8976f0f0e12643a890ff14f221bc5418c0317f22e4c5de8bed168a2f3cc238b2720863de43fb8cdd1cf929e66058b3f153a29f45c68bb726da285a3c3c84f146633bc51a820d14f21d0cbb4886f2d39136e01483890d1a194c45781710ae6213c51a8a33147a35f46c08cef13e20f5c24c8751159e12642b984db21fe1a34329886f15062b845c98bed168a2f3c5938cad0fee2ad49f6878727fa116c4d0802d074a480c1704acfa1fe35f45f98c0b167e2b5c53e8b21179257e48e092eb034e4ff43ca903c87af0f5c4378f1c8eb71f2c38dcc990e190f5e5198cef2ce50e260148815115e5b9c0b89379071212643a8871b0eb6213c56783d7005228ec64a8751093220549bc886f15062a845708c0317262f3c5b08b27064a072c386848119b10f5e51d8c9517e62ff456b8a9d14fa2e345db8b2116b64db4262832507ad2b3e9bc856f191e21048268409008a1224a31475b85921d4440a9379103605fc457856d109e604c51e837121d635dc3ad98a526560ba449fc1b529891d6e9bc8c8f108202c4c06471b805205c4b73881507121d449bc871b2bde28ec64a84db10de300c5a28b61164e3aec3b18ab48e37302c59f8445971a0e9c6bc438980525b9c40a881b02fe208c45781710eb62ecc222871b109e612c51a8a3b146635f46898c9519de0e2449f84db15372b3cbb4886f2b9e2fb249fd36d15350e262b78c8f10824134308860f08120e2402284e125311c6e014856d127e5762222cbb30eb600a4b73881526f2208c45781711006306c4288a35088a29e49b6893f27f21c6a49fd3790ade323c420904d0c22183c1c381d3127e20d42da80b101ba036c0c9819904354db6b1c8c0a888b00a4b73881526f2306c5d981710ada379c307810703a64db422284db27f360f4428537990864de2222cbf318162cfc5c68331109e4ecc222536d908224fc2da937926212ece0b8861927f2213c51a8d131536136c567c86f177a2ea422b96a895372fcc5db8c83174529e653c936d18162cfc56b8a9d14fa2e3450b8bb694f329e45678a9b17f22ecc5c48a1716754db64378bbd26da2ea29fcc75b103605fc4118815005222bcb738171298a190412093f9109e28f46bb8445037650f4c2788a32f460c5c1ad98a580d227564ea886f1cc32e4c5f68b61179e380458349d59cc22f22222ca3f11c228cc6778c4f1476325451a8d7d115e11144218c1b13aa136cc1ec86f15062b846018ba916c22f3c9bfca3b192a11f43868a770f9628cc6778a351afa1d8c79986e1089632624eacbfd17922e8c5ad89d508fa1c341788f32888b3254457881526f24dfc60d83cf0812102c4ea844509b721bc5fc444590de2a0c5508ae118062e4c5f68ba9008a2d845a28bcf08fa4d5428b8e23281e073479c89210896111426d88ec93ab2ff45e48cdd13a94fe632094c50c861d6c0148c8f108241349bc83cf081260f4ac881bb1146162c9fc583d808a145c120875b1836214451a8a33147e35f462788e113aa21bc01488410ada2e4c5b08b4505ea503c04881c50b72171c0d7978a93ab2fcc5fe8c0b167e2b5c54e8a7d171a2f9c5d18b5b2ada396ca0781cd13a960be5f88df517895f6e3f38044aec729dc5cb4e6f821239bab88c68d02a6053c49f8616adcf05c4b1555cf98062ef466e8bf91c8e2b845508a8317525c44b90847d14ee115c3c486610e1a09dcbb18c60a2f70d6c1764e61971a2f9c5808b5b1c0305a49dd493f90826034b734171903605c2410c409142505c60148e01127e20840b8856d02fe00a43ec8e610c2260ccc174fa59c524caa730c1711cc25312700c693305924fe0b8856d00523984a6295291882573a0b8c0291162380449f8751005222bc4278a3319de628c0b88fa50ca61a3467e917b2d3b37d4601517b9bea51627d2c7d926fe20a441588410ee633f42728fa52d3a18427d2c4e50c0a19440958fa501220564c164fa59f4a3ccc6014fa59e6651620b8c171127e1d4401488af109e28d46c08d131c020f14410817f0fb2226c7d29833305a1b6c8b297290292103cbed8133183601a48bd8bbd16662da4b6382da9f4b1f647d257f396c25bc64398b489c0300a43ec97f3142524fe01488b1005205c43ad8e01127e60b4349937f081e5afc4398fc9165a3e445b2493f893222bc42196bf1f1224fa7d2c6db1f4924feaf78a351b0243fc42196bf127e5bc4b5d86df110a21cc16c8b2c9c0305c47308e01314a0414c1e8028b1431dd44188392b07b60b4b00c40b202d3806b7490512ffa00a4700960126fe5fce205982cac0322842fe9835106242ca700c7d9105220b49c387732cae1414c1a4171903605c40bf8e012bbb00d4bf94e018052380401c864131493806700803a82e3) (ReplayFast.packedGroup 6 0x20ac4168843108240a4428964d062e306c07f924f05ca06ecb7490790075493e63a8257079140a65198cef189e28ec64a8f5d146a35246be8873306e2dc45358b7715662da45b28f6516d62d24c4f982b0dc23374192845126ce0f6c46b89bf0a9a204414f841b23a618d4ba246b3805203dc45980f52bc205c445386b32052213a8afc14902a603ba814c8a7146633bc6278a3b192a28d46be83cf10e660dc5b88a6b15662da45b28f6516d61b8466e845126ce2d24184d58906111ace1e781710eaa1d5c014856f0b925c44c0695d10086024402284b9050210343598851062e3f4460d46b39466313c4398b651fb62d2207bd62b02e2231c07a95e10eaa1d5c01486b30f6e1fc444f8897109e28d451d8a33147e344c6c08f5d192a40a46088a8315422b846018bf916f62ef45f680450e16454409a8709038a404c5b080f7039a457c5e78483090230dc64c80670f1e39dc1bbc247101903de0e28473177a2dec627861901ee2f3cb548483090215e403481c5026a2b845508a8320262d8461d837700da2d1458383550362429400f931481ef18645f68bbd15c22a845418761083212640f5888d0bea15bca0185bf202613940558b610ca22c1c088812f02620cac8528b4501ee01e4976502982e203d4359884f14763d7451a8d491a2635f4463841910e640a28afc56f0c220534c06502996d25ec4ba292ff205142961aa90a4a0531edc5b88a6b16ee2acc5b78b691aca4544aba8c7f849a4c62359c171118e03d4af0875700521acc6018bf916f62ef442797a3146a28ec5198abb114e35f46c08c95189e33bc5e78829105620b4421984719ba2d8463f86110c1e13948149729020605143b687b518ea0ad49eb9748a0532dec5708aa11506011471482691d562d1418f94cf22be23b462f89212b72028cc3f4eab86aa5ad21bbc45106ed31fe4278a3b192a2ef45e78a3319de33744148c4f146a344c5708aa1150618647d582172d5200ec228924f168a0dde961831f1a660ddc79c46b382e2231c07a884f146a10646be8d131a9221cc5b88a6b16ee2acc5b78b692f6256ccaba982b0af25d1412681192631085e2728c7e81eb58ac0b8875501ea1754697863b042e051436784bd2d99085e31d8c9c81eb15b42b995e102e21d5424c875703d600a446384192d2a085c6088c0317f22dec4278a35147635f464a98312f461acc6f3860f09ca3aac3db87f1112e1c2c02281c5026a040c809803b16c2090407a4eab8ada183c2728de7114e20b464e932b0b225ca439485dd04c63ca488746b3af46300c5fc9695109e28d46be9831147a27c451d8c951b022dec60884190ae612640f594c50c8209042b28eab0f6e1fc444b870b008a071409a80f520262d8207acbcf17da213c51d8c9517f21c2424084831eba45443858a3315c22a8454181cd193230ec359892101ea24cc4cd88f708b601bc0d593eca0270d24167830c9d57531415a82410c821864bd18bed16f6300c5508a83114e20a4416884316c2125c75581352d861df4132825904c6627c7948b45063e404c21f815b02ee1adc583839f21e9404e10397489d57531415a97a3008a5d0c117829104ca3aacaeb4217805205c43ab87552bc2231cbe4821728b1132e15a843e842f5a542b682170f6e1fc444b80452026379c98b810309ca1da43b8803b02fe06bc15a8267086a40a4c4284cb0b21404e10b87f1008a531415a82410c3204d43db841903d6213c51a8a3b146635247ae8c9519de5d141ca90132a661df4439870b16ee2acc5b58b49039a2034bc8941eaa67186451a8d492e8a0e54c3c94c4a0270d2421f81471b71085e4538829105a210c10b90131bce5ecc0a2810309ca00ecb9482332e920ad413293d7840e10fa809c619298a19046a58241026a10640f5974527ae1df41318f2910e649f4b3c8a6b151e2acc5b58b49165a54cc1d78a3b14663d7464a989f19de43d466e901310214f5eba2839530f1085e4538843105a085c64ed6331ead085ea628641092e4f5c10b858f04c65a2c4398b7116922cb464e9830a7af352c3208565298a0ad430c9745072a5cac12c80452bae0a44755d3d704123aaabe4c8c72f470ffcb7a56958ada21042e1980d2ba212e4ba6904d0fe201140a686171aaa1b6c3b496951e0d5d361ff971100895786af0962aae03154c024853b06fa619425a811f0d9d3a6e00f8e9aabef57dc60856e790824a5ab39ce290b25578601484e70fde05c402495e12c5a1b6c8485639a8b2300ab16c0370a266192af0c4e700521fbc76e55cf977a37fc5a2503d8da63a6264bc47d1fde325c72646cb94b24cac04185f082e300a40b8903d2b9e206c36555cf8da61f643cf8e988d971b5436555b58f561ebc0828d54a70f1b4c9c353f9828a5d329eec1c1298a5762901c123079147060a094aea1d7138401d504394620bcc5a7503d902a206c0b894d31cfa58aa7d2cde72656053c7144f579f4a379a73ec6d31ead2a6e63e87e7104105c60b88a9b182a39f440a8a132bc13de62738acf2fba310278ec4e72c5939f60148171153610242058045182a206caf084e70de12eceb5b963295a7198461d4acf92c24e1a55dc84120992a6eb4c8171805222c40b84a798f6e3aea4d2c60b0a29136e5698ac315750e264378bce841b028c55e4171adce0dd40b888030052))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd431f8fbb0d3a20ccb0195a70c253eeeaf78a3f11c221cc5bb8b0f165a2d9476cc3a72b19314e3f784e725865ba4b804c1b8fde4062103c0f50e9605c426386b30da6534c01485f5201e5ba462984931db2081c6088c0317522f3c427847d147628cc7488f5d192a313c677972102823eec60d87b70fe21c3c02281c5209a20cc0d9819f0ed61c02826d6e92616183a7ddd6e91056183c985904c98372b8455086a5111a41e4453830917260f3c73e8b610efa0c9417981cd294252ba103c029098e03d436994d3201e1d2cb7481710d66314c10387f1008a06cc38092b30ed217be0818612840f17bc419882b0052131c07a86d329a6403c3a596e902e21acc62984931db241e445383cf1cfa1bd44278a33189e3eecac496490eda067c0e28207302221cc60d82f316913eee81481111cfa1e9436980431f7654742088287033d17be01484c701ea1b4ca69900f0e965ba40b886b318a6124c76c860f0c2213949858e290ac600ec088811f024622cc36785ef209a5dac3a588a71cfa3eec37a917aa09b1b4c416804503665424ba94fbb909e28ec4d784db147e23845198cef1eba28d468983cf1cfa1df44398a6b151e2dcc5bb8b6716d22dac0229723165a2d94a3c8f3304d20504a5083312402318276cd6e90ade2104be585bf2ba24c2c41a85cd1f75314e36994d30092145c3f7979b09ce4bb473e88330ade1dec3099865114e1df437a84951166089c0798111079e580c29d853d18a62dec4278b45172628d41cb972e98a7213c51a8a3b146628fc6898f5d19de23844398a6b151e2dcc5bb8ab316ce2da45b59723165a2d944088f3328f20504198920105323182359d4d3245641343ae44c7ac56131c0148897098e1edcb418c0301ea1acc3a58b272a66213c51d8c951466313c01487ef0fe2011409a8b7b15c22a0ca6981712aee2f3c76c8b610652072c62982f70e1e0f8cbae5683898e00a444b953301ea1acc3a584c700521fc43f787b729a605c4abb80452fa23b66369840f118e3b644198ff3092e17b401084cf1dfe15943d2850b0e020634bc355778da615bcc068835008a053430b81910ed21c02a99c0f50d661d2c26380290da61edc2b6953318062c9caeb88432aed58de42b96339476578664a8ebaabaf2c9c6018835059e55de9898b60aa6700a407a84c70d661d2c44b856d0da61edca5ac835059e5f42a0fcb0f25be2d22359c02901ea534c0b8875d209a213c51d8c95098e1fc43f787b7283e5dcca6981710eba1edc359548f826a0112a0fc0290ade2104022971109265cd492a504d8ada403ca628d552656183c2728728a01f06f48ab46b390e649f45bb8b67109e152c51d8f5d302a202a263d62b01ea534c0b8904d0eba131c359802902e21d545b0904d164e0ca460181cb0eba2dec5708a83109e403c6298a3b14662f3c1f283e3192a313c17b80a127db2af438652ed905601240258c411cfa5b5495944c78da64c5c2638f56a09b1acc01481710eaa2d8407a94d30e960a6c2b3904d25da2ea46018bcf08fa2fb45708a83177a213c7488a3b1466028c05089af192a33bcb72969d0892197461d870ca5db1b4c98b8de725da3d5a359c6b32c554c1e24495d0a34b20c437782e48d6700a407a81710eaa1acc983874b201e213c51e89f1283e3e2420c97d110e649f49f68a8f16e62ddc5598b6b234a41f2a0fc171118d4fb64398b73161e58dcbbe500f8ade41342448f05201d4c1eb1580f5005205c414d88c72f4600a407a94d302e20a6c82686b3118e41e441586d3109e28cc67793ed1cfa507c98392b2a83f3eac10b803b025604940ac809110e62dcc5b38f3316d54fb60b8875d00520a6c83c882b008a4fb430786112e564acc3b6811f0246575a9f6c75d055e1b4ca6982170ca204ac09281312bae10fc30b876d29694bfe1aa927ea0f35e8c453504d805215bc82688c685371b4c273877b0ee6066c3d285692dd60a6c24a46b382e2231c83c80f50052534c35992ff114e20a49f68f57262e58aa9f6d4d3098e58aa9ebcab32631131e2b69317234e379c26392eca62f190ca6292b322ae09543ba52ff8ada3e9420086430c8240a473746b3a0f203d40b894d30eba159c97f86b329894bfe6f38f5721ae4bb608192b330665ca2826c8412e9a413283cc0f529a601247ab864320f14b0e27389f2a0f358ac814d2b31cf91d5642195fd114d1ace0de820fa2ae58aa07fc4e7212103de2408c9881eb213c07f8c0317f200a407b88b3172603d45de8b7b15c22a84541817118221a94af0875703d61d542fa8a35147628cc51f8d7d1a26360464a8c4f19de23841078bcf308e3374814884316c20c941e886b326d540a660188b317262dec5708aa1150630440f585f520521edc44f87090e1612040e2936b16c258ac3f880452aee0b3c583830d06865a0a814cae115422a0c35288a7079e0c245b0832526ce1ace98184511ea65d94a6789de841f28cc6278a3b192a300c2b788410b9257442dc847301221c243db88a7079e5c44022840d1fb62d8207fd4592c5600a407b88b301ea57840b887550eae03fc44f8897109e1edc35284991476325435990290fe21edc38581c5008a0b3c186948f041e1b6c0cf877104665ba4bd546b3947632542e48cd72ba103fe01480f711661a9407a81710eaa12643ab86b31052) (ReplayFast.packedGroup 6 0x26241ea83d303f633744f29234b0975aec3a996790f1621ccbd88b0f16ca2cb49459847949e4f32425c84b308b5aec02d96790f1621cc5b7946d16cd60ce41d856f0c22183c0e99696adbf5b7c609570195062b846088bf917522f3cb8097d198221efc60c52e780924b9aae7d5cf160d5f3628987b490972fe470e8bbc8ddf2ee45918bf516ba2c0c5a083e7834e01e4666420f81ea0f9c2b6884b29a61bbc1f394c51096534c0e0820eae1f281cb8797cc90bf1b547c7484b87ce212c42f962a90c30b2c85388350332621242fd7d101e9212e43083e72c5603d43a9856d2e2603d41ae856d2cb2577436d82cb0d3a06c4b0e885f0b221904a62952d28723e8cb68884b249d5f4641b8c52a3db47b45b8486187ce2184b1551b1870a1ee46064861acb21d642b680f5236205fc23087b504c60b2c34e8861287146c6b2c97d101ea1d642ed856d1cfa604c2c880210c8253146298829105a21840da82e52872095cc468779099e139c24b46ef90c61642375c6ef0dd650b273ec56d0c76325e2eb859098a715b434e43e781ea314ca6987470e920f9c73e964b179e46c44568c96a3630d1c16388ad037250b48d894389cfb39f4b15564b81ea20dcb25563f976e58fc5cb4e7d87ce03d44558e7caea711f40e597529cfb0f9c07a88371cfa60be2b7869c9cfb0f9cb2c8c53305e39f43db80f50e9259e43a388ad10e62dac5b78b0f16922d9c5b2847d03964dd62a582a126ea1c3a73ec0f510ca39f294acb1b16aa4a545c34e7da9a639f41659810af235e445b4582f81ea314c1a3982f2c5558fe5d8963f175960be16394d33022605e0dc942ca55f1acc5ba517fa55e1c221f3d62b01ea314c3a4874729a65964c17984522fe42c4c0b8c11179e2ea45938c1916c24acc3df847d03960f9c387975326462c1cc198becb08b1b4c41d856f1f1d60f61658294b0670d7c2f2808102fa56ea8bfc0f50da6534c416886122fd60be36994d3068e0b1c8bfd8111ee1314e8bf982f18a6591ac17d17f2162314e07a883b18a61d4cb25c8632e45314e2b780f5107659643ac85cf301a3d1c16593fb091220d445686db18a6592ac0ac45717555f462b780f510761a728bfc0f522fe5f44beec8ab2c8d5c0622b8a77217e28143c7878d2e015f468bf80f5266b22ac858517facb203d48bf8bf9177a38743a993352c5538765f68bcf18222b845508a831752115c23e854b1cf25b947e5865d0cc226ac4d48d7d199633243708a77049e387299ad17f17da2fe4b2c8c1116f603d45939647115a2e4c99a9765105e49e402487ef09ce306cb1680fea4f30b1c1a3883727b6355c93c971b031a02a47d7517fac56596407a917f0ea621cc5b48b6716e2115cbc257c997962f0c5cc8bad0f1651b28bfc86d2cb203d44398a6b16ee2c3c5be8a8f16e23d945b797b1106e45fc5a481cb115a2d94190967f12de281c75d87b71dd6229ab3fc3210542262c5138a4f1c423a2c7e2933725721f0c1d590f4a2ff20dc5b88b0f068e5d94456882f16ca45fc7de89c51aca59fca0f517f858e289c5278e8b266e1edc1ca88a705ca4f6c0c7917eaf232ee458a8b4f252a2e02b3fc1a100d259fab2cc0f511525964b4257879ade3fbabbec83b0b8a5c8abb2c83d0d395d4e717809b064e618c4eb574d8c7e023ab2cc0f511525962b91c56f2e4616e2b9ac87318055cbe0b480caae03344c2bb97010af55c8e2da81d327f55c4602480370c7a1384c32570f92de281cb874c9796f62ea45938b93192e2d82b87ca772e1d5c0608d89dead075a0c2cb53fb8c1e4fec30b56d581360c9c17b56c39996261ab5ac3d122d15aa62bc969d80f6626a992c0a100e64c9207ac0f52d315a564178601042e4242b41ce290c2d5a0629984eaabaf2ffc5c78b5d1fde2c8aad3c8431f3d55de5e48c85160154ce5f38169160153660df96e0a96b2e341928b5a9c032dbc5b28b4916d63804577541f8af22da2976c0492d0145ee421840d114d43fe1308123007541e65b98b77161e2d94150941ea053150c29086aea0332d3c5958dff15d9403e27d98449fe331040224fbb980e2c849468b8c9a1f0d140594c53ac3e13aa359cff11a1d03d607a962a898f14cc3fd43098092011c3fd42c58b9a02c2103cb7316ee2d9c5b5904116e905d6496816c81eb00a4162889701ea131c16280290da605c4103875d18a61fc418480450bde534c38087b70d6605d4aeb430980520b1444b8029058a1fc43db84c701ea1b4c0b882070eba314c35994d3008a0c242f7870102eb06e40ba45efa5661da431f85ee82eb1edc36987010342063c0db87792dd21394306803b02ea22cc44f90ff2bde0f140ac8a35147604cc6c08f5d00d2023406986cf0a7a0b745a08b0b251a2cba184c6d329690b1601484c701ea1b4c0b882070eba314c7dd82c50612210c8074309914e0c24807c8b32d7d3eee36994d3008e39f437a92b30f4e18fc081904d0c2620ac419876d2b125832162c029098e03d43698171040e1d7462994d31f7620ac4168843108239f437a92b30f4e18fc30786110eda38a409194d905d62144459889b146a28ec51982c5008a36046d48c95189e09a4148887319d607145b98ab3161e2cb45b28b4905ee388c0508abd1c993eee01484c701ea1b4c0b882070eba314ca6988a711660f3c73e90290086)) (q (ReplayFast.packedGroup 6 0x2e4c6088cc91d122d141a3835d06be2d845938b0707a25e1ca864e8998222e4c5f68b7b072e3a24583836706a65ac2744c397062e05a48b4807907a20b6c5b08d8106a22624a4d8b26999343fc5c98bf9177a41245bd9845106e03d443596c7160e47b466497911d122d82664d049106e611487f8b9301ea21ac5de8bf92d8e2c1c8f68bed02d23044760940b175218647d5854b08ae51ac35b8d8713da01a47de82ed03423322bc8c32307a2300c5f6816918222b845418bcf1c3a321404d849912da25cc4b78d131aee262c88280c91af61084981801d0732484ab63cc030ba6179c70e51ed96f62d141cb8c1117da2ef407a916900f205a419783cf07a20b6c5b089671b0235dc4c48eb50196109c048801505260a841879537164d43fec2296c721fe0d1c1ae945923da5b1c87f835d068e6114bc88b6f252b4a545f45791b08a5b1c87f834706ba5e441af943101ea618c2b78efd1e0a45b44398b671eca51b2c31d79110e62bbca618b48af235e445da50ffad7649f4824883701ea21acc2290ff0ba6179c02d94590c565f24b3c8fcb2f6943fea2c805b2d8e412441b80f5308a21cc7b28aef28da2d9c76094c316923a261638ce91d1243fc99fc6171f561414a35933f0ca1530e5b58b6502d22ddc7b28a8f156629ac315809b0646618cba292b90756530c4f686b70d62150c2a4866111da43d4942989f12e1530e5b5809b156629ac7de89c512de2744370941f05ee0bd474693c92985618e5b5809b156629ac5278a531f7a27144b789d113e21b84a0f82f705ea400c74694c388a201b4a6156c7b08a618c93e805b2d8e0d9c1a99864ad8f18ac18b988516ca2cbc57896c7139162167be94e130f321cc5774ec1906e3b02c31d27d308a412441b80f510e62da45b88f6516ca2cb4a3694e116ce4234577584591524122c06cb7f29322e3287fc08b05ce0ba4b0f90fea81703d441d886b0ba6173c2b798331d1318440458e8899d30b1c674940a8117048404557b7a4fa2fb2b64c36710d55a0e55e85a0acb34b4458343e797c62ec458d8afb07ce2d52b25d6192e413f2e23e854b1f9558f61a38faeaae348745b952cd968e2eac9668b28aab730343bf8e8b250e1b8a8ffd5131f8903d607a9638897b0a84a9240f581ea58aa107cb4116722cc4b1d963d167d03d607a84bd29a6083c4318fb78ada1644a62829b836e455a107c0f5209222ac107965901ea12f4824874905363edcab88b449f6f596407a84bd0e8e4124b25829b041e1d24b3c8fb7115a21ccbc88a6b15662dac5478b0f16922d9c5b797852f622d94baa831b0396112415083a7230601cc4ec83d9087646ca4ecc9d9281d3ede07a88ad1f6d0a6eb15965901ea12f43a390492c9622b48ff8ba90e922c9c5c98bcf08fa083c5a28b7b072e0a6c4c7cc1105422fb4583955b131e27928ffd65901ea4124456820f097a3df44398b6916de2d944378b7505363506a708aee853703d441b835305361fc444f87ef2faa36e214dc0f5106e1d1c453829b27b52ece207804491b75edc25244bd841e596407a84bd20926034b6444bd81ea3504107965911b61d4c25e904917662dec5fc8b27168a32b48ff9571915a5b2a8ffcbed17f2304441b88ad172629041968a8705420e5ca9289651b0242841e7894d13124e0c45381f513ca21943f881c5160e55c40224bb3ad7603d4b2c820f11b61d4c82496790f1622b44398b0f165a2d941969668897b18ecb6684bd25b634bc0a28c9c91b73504107965901ea618cc2288db16f630445fc8ba9179e2d145f6854b17662d844568b93072e47fc53b8a051416281c6c089b1144e00ccb7286df101547fe10788db168a2ecc5b080f52cb23504c318b7b115a2e4c18c839707a22ea45e7984517f230445708aa1150620dc2b687b70f82229c43198852d6e165c03482db12ca257c4d78c4f2d065b925d9c8db1752596460880f51a82618cc228bed0a962f3c5bd820f168a11f45fc8ae115061d640f5856d115a2e4c1cb8bb314ee45fc5028a0b140e35f46c089b113e2289cc1896e50a8e202ca5e86df269a0b7c8ff86b69767596446d8c1101ea3504c319845106e1edc3dc88a7181610342079885008a19042738569092a14ea46dd6bb30f203d46a09863041e2ecc6d4878b308a21cc5a48b67165a2dbc2a588ad16ca0c6446d87b71e19236e1d388370ada229c43198850c325adc99b859711b6293ac42d66319395a0e2258f38976761e407a8d4130c636a43c5984510e62d9c5b7854b17663c367868a76976720dc2b687b70f72229c5ba8863081a103c0228bb309ce5a0ac3cd6592cf1618e07a8d412cb242c46088bf9175230645e7847d1b3228149918d7d17da60c473e58458ada18ec73e8c9d244247526a0c20f2cb203d482498631a825b26b258753115a5b228f6d1ed17e95b2eb658b7a9a83083cc3190492cb203d4c22875330f22dec5fc8b2716c22d1418d81cb115a2e4ca0c8d41148161e607a875330cb21cc7e65845a09203d4b2c984517f22ef44558e1cb08b596482480f511566112c31d04901ea083cb2c88ad301a22ac425580d81ea20dc2b7964b301a173c0578f4709120114432984b881a4722425c84b09321d4cc258b7b15422b846088bf9164e2fb45e78b45195a2e4c520832d05420e5c4b2895f1b0254944a68c9519de) (q (ReplayFast.packedGroup 6 0x603c87e4c478072311a749c58f1d255a5e41d9696abeb0b44afa556baad603aa80ec61b2039500e3469402a973101ca5c54c78e6e531a9aac33126a962062ec9880920b190c48250f9806a43e2337c56b0cdd62b63f88820a3631c148d857198b825c62b0ec2cb2c3956264219588aa2b1a24a8a5351907e4d4261ec845187939ce36c8e72a52f15ac94b52a38da24a8a9cfc841273d25fe421897eb157144c3d852ef8daa4bba897c849225d4b6641f92d8a88f0b1ca2350dd8db64372863c375218d245620c89148a3f13cc28f4c2385a6308abb6c82f2ed937961658de4aa3f20f4a8f444389e6110a521c6d11485508e0a294228b5f16bc856542784ca509a573c36115cd05ae6ff86af0d6e19840b558a9a4121172c52c5430d5d11fea6798950f1a45e447687c108fe232202ac05300aa109ac4dc07b0c5a460ac31c661308b0584358536f8f864dbc38553c78f8230da480c9091202168432e84de8fa301cc88294cf313600b447689b9278d0f7e1ef87d111295f863e697d5839a1c2abe2c7991f214e1e3cf9386af13210c453830f0fce1f94bea5169af8a2e745bf8b3122d22bcabc3c82d2f0b06d417256df97e22ed45f28bff17fa39ac5d05571836650ee4178cbea1ff179c435882b0c1e3bfc87f518f907616e48c797e0a8635e245ac538181ee1c2a7e5cbbf1f96304a86acb87171a39ac5bf4d2d907634b283acb09168e45a45ca4fcb97f62f446028bef1f962eaa735c77f28dd33268ee8d6f0ff10a5614a82fd9156412214ac2950ade20ec83a831705fa0d341b188ad2ae233242dc85b5116e024423996df2d0a48743df8b49161e072c7354cc985fa332414a88ad0ade20ec07a85cf28763b8a17ed075052a15bc41d8cc901ea0bf41a3943110ce16e42da90d511866294b9193fb22da0b2c2448a7320cd4356454964701ea332414a883b2eb622a486a51bd972a2fbc584918516c62ca4bc391bc85fb41d414a883b05fa219cb914e89977a3a245a242fda0ea0c5c14a856f1076332407a85cf0b7216d4244984511864fecbc286d3106a0bf40c881970dfe1bf425787a70ed2229c1e79381043e5bccb6596f328b25f764398b6516ee2d2458783a703960a844ec5785a0ce13ac36a8f98aeb715bc369879f1e9e20d2ba9cb611fde2c9a83ad62b052a20ec66480f520ea15bca1dc6d3106a064465f4f998a0e1bea6e7c6d31f3129260dc943a80bf293c52489c518864e24239805e93bf13ec4ef4aad80f20c746e74295852a2ab45bd88ad24312ab685888ad052b2ab4bee8294a7ef2e2c5c18b4b15e22dfcba98b10955b2ab48585331907a17944444aad91560a5248acec106462baa14ac2952c8e03d46648295122a22a45568f389b3725340fa4aad982220dc5f68bcf17262dec5568b611b36387e1e8816901360c8c72b897312de35dc4c580c92a1a109400a8b270526387a79cc6d5267d366e53c8b06922b0a54b23829517262dec5a28397177a2f3c6018bed15c22a845418cc901ea20dc4548c111d1221ac79c82ef24062c1c2f38ba908fa152cb1586d3122a32fc0d08d9b1316063416781b3061a2c9c1e7911e9b37258c4d6933105bd2456369854b240603d47a5865d0cc224544f68a270d6e059c6cd844708a61bec3be880b1cc61f0c9fb491588fa27144e88a072342169453b80a50f862452901c39702d201e419791691bde460c1ea83d312be259c6c08cef13e226248018427186e0a7c8a44f39906e332407a8295177a2d146018bed172622a4744886b18222dec5e78ae115422a0c5b083d11c1a2c1c2f38ba92c5615fc3698bcf177a2dec5a28b6107a20c641cb8ae115422a0c65f81a1006654944b2895f053e0a6464a8c4f19de452466e8e23186d15fe1e88319072e460c7a5807b0cba19842bf898b083e0a7c14c8c3718be114c6cdd75b0aed15fe4e2896f0aee112479c4295a8b242c414a8cc901ea20dc6cd88a92f0a0d1c163886b0bd64cfc41786d330c615fc71496cf05ce0704901578581ea332414a88a900b621cc5358ab316de5ec45b58b65165a2d9c5bb847d0a9621bcbc28b75088e114c36986fb0efa4f345278a5114a626b47ae89f1094a398c35b8fc53151366e14a8cc901ea366c4398b6f16ca2d9c5a488a916ee21bc2a58b752f0a1b4c22386ff0df606840df877d161e0c847e2907912a228bac54c29f2699366e14a8cc901ea21cc5b28b2d16920e9cb1588a90da65e1422386ff0df606843be80331b3645f2c53c7c315514cfe0dc8cbe852b0a54858457fa67e184214accc9106e22a42bf829514f30d7c8fd429581ea332441b8aad314a629c4198a790529629e41b885f199129e64339431311915fe4398b6916ca2dbc41b8cc9165a29e42bf8d4094f321cc5b28b2d074e2dbc5b488a916ee20dc66480f51692629418c94e115de47ec2f38367311a2c3c00a82a1039607e44ec8947079e332c53c88a6955b20dc1a382c715596296782882f1bc615942969884b11b135424b8537310b4bb4453586380920c24453970b829e426e308909b0c2d526e1b391faa8d7430c5a78b8115ea0c8c5d88bad17022d3c57a940ba37a4cd66b78e5699934cd4b2388ab19914cd699a8cc8a3db1b14b8584d69caf0c8c72b50ff878e133429784969d830c6418e8af099934124456984521fe2dec6018bbd17da) (ReplayFast.packedGroup 6 0x21bc315888b279a0e545c6908d2cae28da16ac78b1f7a27146b286e105aa2e1c5488ab70c565aa216acc710f163ef476f94e105aa5f2458b8af72987179ca58c7532d910b5631589d1138a3ef42bc91e1234248dc16a548390de4b346035461b15a0112992c84d00be21bc5db92cda11a4866b2b98ad2685423627387ef1dd13f3e083901685ab0e9c3c593371aca625452a82d511c201523e7cfab2f9913e6454918b09f222a4426805f211a3064a9884e70fb63ba227cc8a92316213402f88a90f9e1a840a8815709f2306480b95309d4f20f416694b106291f3e454918b1152213402f908d179e30645f68c03177a2e4c5fc96192a621f3c5b0956914263f3c80b47cfa62e2b845508a8310060f7418c8ea70c3218a436d823d2432262c52d83df112a1edc3e790dd0eea00d40829803072a4c94210967f02c2257ca30521986324862753c31907ba3a9c96689ed14b61abcc3183df112a1f3c49089bb0a9e4c144e08c4f2cfe00048e952cd938a25bc4e891a11c46503c2d081cd1579423645484f990da13e27e7c1072b5513e64018c05177e2f445f78b9517f618aca708b0909f22d8c41e8353211a2eac23e845719063f3c96689c1138e06843a78ccb135e590425181c5002a0882846c74d211913e65df8bef074e18ac5728aa3150a2f4418c918331364e044f68a4f30c6222c95c84f90f2a23b432e8921039a0f64a07896d1b021e6416c44f99d4e1abc27c92310a3a14647ba5381977e2fbc315918315ca2a8c4e289632bf65a7416c51e7820e184430b850520a20e4411e84eaa15f21b45b04d5b9ab60a5433e90aea16b178450e501ba9062f426add8b70529017e02f8d5b182939060b483231cae39049dd4ffd859630b26adc05f2d79083636991e680bf5d7cb1c829500be406c5b58b2d16de0834c5a8b77270242d45be8ffd0f7e535c6ab81c5012240ac6ad89d2a7030d1c41e829522171a44349910a841b2dac5b78b65156629ac14a8653169262d45bb820d16fa1efc1ee889514b62744503902b0b42120c9c0420db16a2ddc5a48b6516d60a5432988370d221a4c022826929862c3c1068b712f625d545b7420d96d62dbc5598a6b151e2decbd895c7138a2744a0f85a30b42018410654c3906e2d945b78b7716d6530cbd89755aeaa3c7c53c8aeea98720dc5bb8b6b16d22dc473c8b671ad2179c5bd94c315dd62d6c5a8b7ab09720f4bcfc3511b8d406e02f979f3176406c46157919d1a3aa472b501b852a1a4c34888373176194c80d8873168a01141a3984aa03721cc5e78bed15c22a845c98b45008a30445b08269317e2c9cbc897211752274c4eb89d108fa152c4d7897513da3dd425286b51cae1f0400c8161203562fe1508fef064225c44b9896f129a3254484898b19ba26dc710901aaf232fb45e78c110ea635a42f38b071c3e5e445fc58bb91524872b41ce8b14063aea02fc05f2d3159fe6278cef1c465a0a02fd67f00be19f4857967f00be62de33e921c8007117404a800280bf58e402f975f915a42bc456921c8aff37fc584405facfe017c2bf8b7aa43325bc4e88e2305e60bd4baf85a08aff59fc02f857f2431480e2f3801f0ea643dc35081550296417a2bfd67f316e62ec02f86530d221a4c901857f179d212e3dc8e6a8aff2e4c41b884b0afe0d4c885d84b008915fe41b857e9d132d348858b128aff0e5c1698bed15062b846088e8915422d848fd831917525c842bf89cf13a636044d782db0aea5b92425c83705a662fc1a98bf910965b1c43558bf872e20dc1698bed18223a245fc96b11cf25b1c8348ba8a40759fc02f98b7240662eac5ec32f15d9480e5f68b9315062b845e78c111542480c58358bb80be2ef2712c7b90efe3892c5bd67f00be62dc5bd58b98da61e7cb2258b7acfe017c454921880bf62d44398b6b2c5642c45b497b116de194c5b29317074e62dc3698b772eaa4b445778a0916921d1c2f388370d221a4c022826923f6227418b8367161e273415081cb0aca27641ed805f22fa1df48f1405f96ee2c3c5b283a7230601cc5598a6b151e293c02f89c512c61f045309192b16f2acc5478f6516e25d145278fbd138a4684c4a450d8a1a1592c5ac8a9216162ceb9481032565316630c96e90af246841208c58b16323b447888c9126e01cc16d82df065a06b2c57cdd909ad5d06464892b133605ac27a854b08b95cee88292b523bf317c8a491dea56b1e3c95a567f852a2de44398295182948c600392309af70c846bd55c78f1659faa6dc2d129b5554e00f973aa9ab0dd4a6a5511815e554a026c845009950be41c9510a5d70cb49754ce9867650ba376c56f19d11bae37686eaa69b014c9a6402f85a200ba8d8c803236139ce4238e72a88f0efca2351d385ea028c05095c68017002c8e953ad865e4eb28b0d84322c119968868664aa6b0c74a9a5231a21a48c2b43c5732d0d45ae91e916a936f37d44db54dbabb6536a631cc6300754f762b693dcae771774ba055539086554aa88c6d92a21083e382820e93b30c644ec547b864251ea8f6c6c323d94f5e53593d6a0bb0b1c82e565185a25942b1ac0472e754d36002934cab771b64b1a559b908a566aa79c23d29e555260979548a82347ecadd51338eda44ca017c23d005d4c5e31694108bdf19fc2f750138da64c5a7bcc6911ef10fee1fd9012b01f)))) (q (q (ReplayFast.packedGroup 6 0x3b2475c01d11d61172001ca11127208a4426805f000627145a28b39271218ac2bc8a671516281c4d686dd2eea37545858f2d15d6381c5038a091e153cb60b4806d1e5a42ee23e90ba9e5b23244cd9109315215247968a2c9bab281c4e28b4516725dd43158579106e3754a4d8e0794ee2cc26eac1eb14ce2a2c5038aeb02d201b48058b2b14ee247448a809b119255640644003909a017c11489392f922fb45708a8312de1b74c5d8b27065a000c6ea8b612ec6072c7034dd5940e28249714003940e2a84541891d138a2c1cae7974b00f205a475a86292eea375400158bb906e281c48e98b729364b8ac5bcbed106e2c1c03c832f1d6a398404882cd080e0d4418757c99422213402f822912725f2463858af90de2c82c4ac6d52a2d5f264e2862b2342274491b93891a9a1b74b9d97c8b0971b7488458239626282458657c9940e5dd453b9108aeeb1204384500b86a2384c7a24a2f9abe2d72508ca2f2316213402f8c71127228bc4e282291a8a402cbba89d112de2842bbac9c52712111ca81938b291f1d04106500b927228bc114948b201541fe3149108a0172714608974b19eb1d04a474a2fa13e08a483f8939145e2a5467a89c51a9a281c4e2862b234222a456d8b232ec62d74504900aaec7281c4b781cb1c461c3ca0783d91579592e0828392945f28bc49c55ff820e3a9a83fd07f231641fc11489392bfe31bc4e28d4513a225bcbb18a1195c23064b0c964b0b422824241848114222d82bb1c749138a4e242239607041a4e2ab54c7492936179c00f88291186135c40e86faabff24e483f822912c657fc5f68afb074e37baaffd48b0e922714608974b291f111c1069606a91753844368b08a0ff24e4114909f106e281c517949b1152402eb098708945f2a545178cf591522fa254ac8a9182128bea70895591522c0a49cc229109a017c5da8b811666402c49c898b13da289c5278a5b12aa1ee43e087bf176e2efc36988372d522ef49e68bb10c5e18c41d38a95145e2c5419682a129163f12517d49b145d2a565d88a95157e29c45cb91ad1cc652dc0b08a318cc21ad2517ca95157e29c457a9517065e05a482a8b4f084e0f6ca5b495597022ec48058955162a0a84745880f235a28bc5048b4f2d52620c5df4a2f97622e0458a82a1101e15247458b330dba2bd467a8a2f07460e941d3907f177d25565d8895514622efa91ad383268528c6b548837176228bc57a880b293646b2517c16916660cbc54a8a71106e2ef4b5493cd10de516cab6880d101618c45db83cf053243d4c569383291d24e6114900b1666252c4b1896f135a274449c884d00be2ed43df8bbf2d522ef43e087c32bfe2e0458a82a1065a0e9c5d88bb52ec628c45cb8e63144a28bcbba8d4911c24f343548426946302ec58a832d152a2afc24c8a09169e28c4711923503f15d8e5c08b1505420cb41d38a9514e22bd467a8989131a35247ae93cd1126204435385a314c2026487a55ff909a017c3a48bb50f7e2efc41b87b9176e62b43698803170257fc1b3949b172e46b423e84a50942005422391592aa157fe41b87b715ea0cbca8b8b4f2bfe4c3464255ff95ea2d3c87687072bfd255632f8954927308a4426805f176a402c49c96c8962f384c58b507f957e29c447a8a150f3a1d8483f56c99006230a49ccb8120162ccc41b8bbd2d525b2449c57558c6218bca5b56c99762198432e83a7140e258c54a8abf14e25b2457a9755162a0cb41508e8b1eda2894354975f9a924f32baad49b2ec55b26b6483a7065e05a47b68893296d3db64068f6d084d545eb8283512a2d3bde2a4862f0d5e3bdc9e64939ad522e045de83a7140e2ec453b8b9712722c547458a2f11c21c2c67a8a0914615aa65de877d0f025d5249cca07176229dc5de96a91272059c31886b113d635249e6886f0efa5d565db86d3315a306c99256a9940e274455f8a7128b6288c621870b0b46337424081c501223264b544939874e24e4b9dc7912d931524317880b204e4f3249cc1eb172e20dc48e8abf14e21b7462f88f511ce24e400e96c9169e0b342038a0906a22bd4187832f02d2608ab64c963035a00ca805cbb9177a22a480556a9962e2d3ab3fc1650d6156ae52d8a2713da56ac35a50ff8ea6007c1b385e7315e43faad5c895083a203aa68c8c911c936866a289fd1b4122064408c36a907534462f53ad872a0f3c51b528988fa3cda924cd7d1a265cea740ceb52492168a58bc83d059a3a02569d2891dbd28461ee831923a525569db8895169e0f3cc25451f87b643d20f7c16930c643d403b81ef0af113e604d8fbd123a274450386e127763a349e4870b08a201b456944dd8532203216ac013001e004446e4229909a017c1148b4510da2d1c8e298ad211a09ce92e91ba845313e446184f9109a017c1ba85f505aa2f3c5f68c03177a2e4c5418aa115c22fe46088e1d259a302c8508b170f7228445139151101a202c14f82990a8609cc33093171eea23d4016848112aa26e426e82290ecd09ce2a187b9186e43d44a9899300f64c5c8f088cb0a3e27043b38ccb04e6316a992c04524bb102c7e74b17940e258c48e89c51f7a12645fc8c0318222fb45708a83181658bc4e18eed088e2c9c9d684730ea62c1cb63925c85ab213402f82d5259a5c0a16ac4f9264a213402f883729061e2c16a8a4f24fa) (ReplayFast.packedGroup 6 0x166114802700a2000c49c80590632293c513898b04f60e9c31593cd10de01548c1877d05aa13043558ebb140a360448b44c196262c843a383de84f71b745418b2715c22a8454a8319144e262c74582a11c42203c260827b13921c6213dc5490542072c1d183a511ea43d450a83d90f3a1d9413d47198a86152418c82a11c42626c20f83d91242299c87a44c18c5a1ab4a738ab721e90166114802700a2000c513898b1272213402f84c129c21c64355895500b228244548b5c8d5718ac1d3973b28b61aaa38cd82315d11aae91e82d5065a0a84c4d9183101e109c00380730d5623b47ba8481119113065938ba916c22a243a38b07152a0a8474589e50efa0e54180818f0daa1bf2013d18b0452014449c8003149e289c4f6884d00be009c24c847d098230645948a6d074e18ac9e6832d039621bcc31877d0e1e626c6068a050da63ddc68988eb0cba51e43a0871894db30645b1862b279a20f4166886f0efa303453986f109ce1834517d569202d009e49c80510006296c5278229109a017c013893b310618ac9e68bab10de1df43a38c0d07bf1b4c475402794b60f7c51780270cbe21b444a953118222d8458383cf0da61e7c9c392f11d02011404895fe87bf4b8c4368a88804f296c51389ed1316009c1ef8c1916522c241f0c3a722590f7e513923d14b627b44c5865f10da0f841ef93cf2b564c5c5418b2715422c1c2a194b721ea0e8c4f24027a5c621b491e86dd0176608c971832d1d160a8432f887507c20f7c9e7880f262e150c16a803f124228543ce802714cf29846e68e0680a324e40018a2713da01445558a8b14ce29b45988ac3213e2d142a5862b10161adcc318eb90f22059c32e8a6295872cc42608b4694db01445338a8b1272000c52789ed131608a4426805f14da20dc84f949b168a2bac31591c502d21b4c35b95171656245455b81ef0f264ada55bc3d905321092536c051231523ae1d386fd11d61bea532d0af16c523ae22381a1271234640194051845224e40018a5b144e213402f805111d629b4532847d1a8a478453b8a0b1aee26c448498b7158648ec91b8df529c219743308a6312a929b62608a2fa9163062475c47d109a017c1b388eb106e22a4767847d1a8a47845178a77140a282c5068d81136224244ba8ac3247648dc6fa8e230cba298cad28c110af20e9c48b4a2fa3c2351423e8a77141626c44848ac3247648dc6fa85a50cba19840488a2f14c7152c53148eb91d6299662289c091d747842608ae5154611f424c88eb16c60c6453b8a05141628346c089b1121225d491d8df51c46197438c880312760e9c3159183122f1e64019471995ca2a8c5428c13296e1c62475c4990e92213402f883d059a55c4539960680a324e4114874903d6000c52d8a4f144e27b4426805f00a210bc47589c11396332c6778969122e4b8c5d5949b105224ec1d3862b279a358c0194917a46e197c1f085a1221a0f7c44a848307ba2992475c84d00be08a449c800313da289c5278a5b00a210bc1b38a6d25c6197c1f083df112a0f3c475910d1eea0b544e98483192a23f4385899f038a245c2bb857b0c3201a45488dd516992a4641e82cd06192a265b08a091751245e001865f1eea12044368a2704521b7422398a915123042475c42f25c6197c1ef83e101761b7491b88eb141626c4508902b0b42120c24088f311fa245c4cf80a500e646842bd862908b929b6c418bab18324e2422396a891d748dc0f588eb25c6197c1f085a1221a0f7c2418a65807e512438548ebaeea48dc36e88eb1275298ea5b880e92773064b0c93b691d7351431593cd2712468427e9108885f1d2441b949b17521d0c9e6886f0efa2e8c0b5c6d31fd501460f5816b14c601e4197816900a227044e58ccb19de248cbba923714ca3ad4065809529a20072028ca6302d20cbc03c81eb0dba01444e989d7192a248cbba955880a3522c6a281eb0dba298c03c832f02d237fc70d8629088e2a2449d8a0b1aee032c028801d11d6239c9fe91490d4e52f4217493b82d20cbc03c81eb0dba5dd4475845d0196268448d893b1b0229b2544d48f2bd529b61978def1d7a0e8c0d64a639612197c9db8f2c82d71b7453189cf13a6275c6898c95124662dca708a8902d5298e53689c11396332c49189692eea402cc5b83a70c56618c3858cdd1bde298c5528aed18760c649794a6d8e9229b45058d77316e53843159389279a21bc223877d1f522c02536c8a9246e1b74bba900b02d60cbca7081691c363044c5b8ae116c2400cc5489190136266c627928482d75dd46a28955160e5cec315938923424422001c9390452213402f89c512de27445038003170e2adc5488a6d165e1b74bba816b172a197c8158df50b422dfc2398b1716223c645788a0916960c6c05181cb01420bcc1f48abc9e3337fc70d809520fd2c5e5bf8b1715e2179c92f84472f2d2c5e048809b162e2d2a0b5d775170e2cbc55b8a9114da2e4cbcb862b1bfe46845789763162222a45c788c91256266c0b5847d1bea1c3c32e8f1882d74684bba91e10dba612cc548549145a27c40b55763906e526c53b8b7eaab337fc70d80cb0c5223aa971cbab14122d8a796d89515d93c2e4268c7100bd381e47288ed0036068c0fd4a1189b6282455740039422200c00188c29bab0d9ca4d801f2406179c41586112b7e)) (q (ReplayFast.packedGroup 6 0x27f42bc466daa0e2a24533888b00d2293c1748fbd1e450b565448da112aa21bc16a8b8d16022b5c5908b5b07520eac78f96832b8e197433087c31f7a19b461b4a899726302c5b086ab164d2556315895516c107be44090a12a0e299cbb3857514da07bc4458a5511c221bc5c6953310d107be60587b903dd299e4408a6714db2e1c6558b552d062c6a533ca1512aa15e44e089c51996293c4458c0b2cde2c9a4aad36d0c561ee45c99683164d147e27c87dd000e213402f800311861eb441b82c9068e101c7a28d57239206540c681991bd249e4b188393287e3ebc34884e10c06034c9bc886b0a5a619a27cc8c3106e000c426805f06ba147cb0e84f9080e371a28fc7dd1d4913e6426805f18e2213402f80030fba001c461883721420e54a83851f2df622041ae883712aa1d4c6b485e709f21edc3dc8b8d18162c04a998b5b11160c8c78f8a550ca623849b288a689f307bc4458a4f14a23ef45038f5d1aca1c2c792880c83df0b546d08b9315c22d84583832302d23db427c8299053e27b40f786b692ab37b4aa28a628a3f4ffcad2936d0f72437c3a18d690bce368416a8c710c5618b45c98ae116c22c1c19181691eda13e414c829f1316289c210851f10151f76426805f000625543edc2c90db608f43ee95c50fb601140838391278a50f249dc86d12751f763ee823b2b8924ee5c9893b16c12556426805f259a230a48bd6c717f1244e90a8c1889831ed4be68ca8800f130445480068f9b1ea481240078daa001a355c7b90d550166357886f2255001e489884d00be000c2608059059209ec0dc89550e8e534ca16877d122e29b418b835f12723b140038be919562d5457d948101361f32003c00714c6300a49cc0371271001e3158395287a299c44584ef000e293c5288a5314aa26b44e88a071eba27c447084db246e599c86995e530c605a404d80772006109c2d294b72c2529b60dc82c91bca0b94034839514cf31c44408a630c5637cc4454a6398222ea40ff8c0a942b2d84508c86f16b5255637e86ff0a2245c449cc0350f61244e36a8003109a017c26084071aae02441a38f45038a0164164827b2e0a1bb40c692791492282434894d326f250b43db877d12261f3248bcbb5177258fc5de47cd97ca1f345c3491391021f345c78b8d11d707fc5bf488197fa21bc60147cd8e16282c5038909144e1694b09847d1d162c4a02cc83700b11e7636982c9037261f23b2c62b1e3d1c6601a81c11981130626096068d5759bc5018e8a8983000c36988c30e821e7ca2b422986be08a213dc74906ba5252114c2c9287a50fc17381c1010200ea02bc70102fe1bf2001c84d00be000c02b81a3906e2f3c02c90f280af406c001c84d00be000c029883718060164a2e4053ac363012001c84d00be31c4426805f0006014c5c98057106e22a402c8b8f0f722e3202bc86d1729014e426805f0452000c3db893904f622340d18053213e0e9c26086ab00ae197433088a915b62a7c46b8a2110de1f4a355c27104f209dc4ec4057874e18ac18c9183111a1aac4b1896f13a200cc711923710de015c45489eb15b61e62355c88d13da618c43786ab00ad130626086910d26011445498ad28a51aae4548a9e898322a49bc8b5c80af4434357851d00ab50dc3e94053906e213402f87b70dba1ee42608053167e62b402a869123510156c5688a7081601448dd40538f821f0c31587b7074e0c64c4d9183000e1aac4e2896f13a21c6402b805300aa483c35b4719a46e388c9c483a70c560c648c18073000e626c47e899f0e32194c45383cf23261e4c900937327991c663158f4b27fa117427e8ef68d570e9c3e1898b13da293c02a93cd100e20143c98791083e1abc62f82d5236513063dc884d00be1edc2608b3f07be2caa260c62b098227144d68d4529c246843558a1115491aae26089d1246e1f043e186ab0b4616943308abc8d570e9c7e9816130c604fc4f589f51a922384a4993cc89831f043e187b713da293cc3193cd100a1e4c3c886b70d5e0b5402981670ca630dc9bc8a6918bd068e54a8aa115c22d1444687b706ea17d43dc87c30f82302c1ef8b61034625bc71188808347302c1ef8b6115422b8444683750bea27b40d19863110110be1d190f48347262c41b8b4509822c1c18c8aa115c22a0c314862d0e3210bc59382a10396388461b914914c2068c6cd8964885f293c4f681eb085e152c35547198ca6198435488a7296e3dfa355c47d1bea1ad44e98161135e470c47e44c1813638349868e8087bf101c509427b9272213402f822900065b2413d886d168e304c3a084c107be293c4e28cf527110f7e31593cd0efa0f7ca8144c195ca2a8c3158a6d149e294c4e289d113e24e24a7091a1233e618c2238b09291e4b8c606847d0f9a3f4c2d2427b8452000c3db97d118321d04b3b82738da602963cf91e28007213402f8003172621b45ca88372e7a0166013908d2cad01462738ee8804f62b491a40039e16213402f8229004e01440018a2700b22c2c84f8b451d1647143be86d3315a306c1394059804e01440018a2713da262c49c8059014a0c6413d83a70c560154c4d98632306001c16a8f7714ee19745028d131b0251e40198a630f31029623e827b0c56618c16a8a7729c228145058d13121235149c491a10b4a1124052843b122509ee59393631529) (q (ReplayFast.packedGroup 6 0xc1f3808f09f23f3c1e78c45a7ee34544368ad9979e300c5d48b07164e2b045b044f98da61d24ad0408f8092000c2f2817909f2212c0128ad922be054c1af80e92a92023a56cc0030bca05e40838159171220cc94d96e92f562afe36785013031212e1b3905889f3012402387ff020e1b4c1c485630d9e18fcb7492b3046a5004c5043e7820e0b34202839325360e34b74823d032a6064a6b80370799000e001856f107623743468295115a0f9c2e795d10b7211cc24488a91e0a245c0228409315a2aec3db8adf05a22e249fa8efd21420e5427c80b11db622043848a051a921bbc445886f26d91bbe5448c1089f3173c41d88cb1be63d14010886522d90f9e46e88ad1152000c46e868d052a20ec2b784f9122e358c85383e705923c6441a80b113b6463c29b861703262aec1bf808b05d50f9e00188dd0d1a0a5427c89171ac660cc7d5804b058220ec84f908d214e36846229507214218641ba8fcb1efe47142e980b113b611cc29b8abb079e212c00783e715b22ed21f3c6ef07ce3dcc55f8ad516293dce7b994e13019429e84f800311ba1a3414a883b1ac64234a8384f9188a15bc85088632ba22b0c7bf81d306be429c30b837f24a93dfe346856f2ba216e4239809124aa0f3c425cea51102212c8e28f7f22c651b48c84f7f974a2dfc5d1831928e1212e5f68c111752212c6054da18d1a20ec2b78ecf1586008c05889db231e14dc30b8abb070e219c41a81990445358e00188dd0d1a0a5448b84f93066427c0228409315a2aec85087b705125b7c9f986510a0a3dfc2398709140e289c657981b10de41d45de4917991e102c7e7830889f3000c46e868d052a427c2b782cd26f213e43db90ff122e59c48869169211a4284a838da110de358a8b4c68d26f22b7c2498f4510ce5742886c04923cd43fe00188dd0d1a0a54203883b2f3d427e00188dd0d1a427c14a50d58ade2e22869c037006a1ed2857ca7d153a2b5c630509f8ade20ec5c4507f968a2d84583831d1d7941d65fc8c1128de2ea2829c83b0b9e41a2465c83b015a0d4c465813ca0630ac40ed8222a05746f45be4cff8c5661d40b48cfea04b2decba98b9291bb2374824500b8e9e3b3a7d7d869072138de6018b4517262c9c71b8b6097131b5476449178ade20ec1648835122e0d1c0c98fae95a32dfc5788b1117122b445974fcb977a2fe45d4845712f1237646e96069f5302bc0224f7f8ade5a5c30b4f77937e153a7b9caf31602526457e4dd58ade16d42dc84891ba92b0e2b785b50b72074c5614f2d90da2c1a792c4d509a614242b24f23abae2dda78cc35f1a593c2e5be9185177e41d45f74edb8ea63b3e1b38d2c9d032e0457a8323169d39e63a4835d149138368b48b669c0f2f8c5f48b9d1c162f9a6f9c35120d137a64378be69bab49ac84d4dc397ce54cc89586b49b432e0486a8b8e988b31145a74d199a322ff26cdcc05172a2fec6098b29181a46c4ac2955b168e0684b1e4d63967e301c5698b208d1f1a2c34780449a470b342018eda9a332ffc58f877f1d1533d618c8321161532a65958b5b16962d74ac28b0c988b2d6c5ab8b5916aa2d744258b4c962f2e3c86a8b8895b70c6417a4ac3a4d6185a555c26103852a9611e88a50de21dd454884e7051e1ffa54fc26303852a2e2b785b503a6183a536c2830445299e13283cc94bb099426049fd815a370a4aac261198d245e166913b06a604f4345956891bb1f7400148cb80860c423eec83b20a513e62e9883b0ade44ec056868b092616ea0d1c6d31a1219b430a4003800622b480d8003116e000c45681a30006213402f82c9076e41cc02984f907e2063c1c544f989f2000c0d1900d18de0d64426805f05920edc173806920e606843ee862b0af2271c64395f11aca4e2a3eec003034613e48068359109a017c16483b705ce41cc5fc8c192c322d84be88e1d11961f740c78b270716072c1e793c09197022c5838c3f1d1a0f3c4e898888347000c4569607000622b40d147c799de40c20d1c4f9000631bc80681a30c56213402f83750f8e21b45a38c0517f65a845428aa315ca304c7e58b630f160d8c3ee8b0900f20c749608dff1196460c32e8661138e11641d783ad313e31823eec7530bce1f723e3cc6f0c5620f41f882cd069a364c548914101220714277886d168e30145fd8a8515462b94609878b11ba12043e38b291dbe27fc6438d2314a247848d0888b075a315a3e3c3f11b8d068e27c900d18de000c426805f06ea300c5a28bf915063064b0c8ae115423044be88e7917521f1c8578955160e0d940d18917164d255674689cf13ae36044919534922f1d4c80689170fbb480c43590ff10563c123e3cc19107a0fc41a68d93152202440e280311ee6365227cc003116e000c4569607000622b427c466d820a4aca27cc84d00be000c16884f88a3f0d948fd44f98da608f41c494f7306a0e4408292b3280200ea1c4c7a52ff907be30b81050ca1068e18d81cb21561c2c7bb8f750136028c5028a0b141a32542418d1313e2254452e91e1279e1f1c4908e07053a23b2001c84d00be000c0d181ee85ab0e245e441efa036000e00187dd000f22a4b0340038fba3a9427c87dd000e213402f80030a3e2204b7d90a114da5beca8390a1059219b418b835f05aa07ba336d50712aa2a24336839505ca0b9c0d080691aca) (ReplayFast.packedGroup 6 0x528c7e780390c7a156427295292f365f7c32980450a2245b426687b708e621b46028f7517a10bfeb0385e1179e30646b48a651056528c7e780390c7a54a4bcd86530d9a600466d8b06811f000c017808f05fe2afc1c2860706ea2a4255fc2ff011e0f3c00186a50bea27264e489df90da277a303c2ff011e0f3c3038abf10da30146098b9516c62d1c59483a70542072c4ec4abf980630645b08e37164e5f44558d5e112e1181e303960693bf2efc5e88b9516c62d1c58483a71559181e2fa80030d4a023c1e782ff005e0e144e486d313be59143d392b32dd2041451786110ca62a941ca886d0c0d2a961688fae945f011c02581b30855277e1c486d30bea000c352808f079e0bfc017838513921054024867f020e1ffc4ef87a72dd2600c1ca886d1efd277e33f94012dd2437a4e4cbcf150630645708b9316c22d145838a2f0ff20e941d1896d1a26573c4ef974a870b178400f836722be105402586cc85ff023c001802f0bc246445528ab105fe0e146cd42ff880a100c02282cd107a3b4427389c9105e0bfc378823d153e067a558c003005e2a942f091910042023c2018405107a1d1c85a82ff2c0e0b3495486d3008a139c11e819f0df21bc2552c02f000617848c8808f080610145048353008a2724b034385a1420e1443688a4939320f476884e7105e3ba455287b70efa22944368c13172a2fec5a38ad3165122965fc8c1117262d145698b26811f0dd404788a5152222940478003005e2afc532900d09321a942fa81eb139254c404788a5157e000c01785f50d4a12648068a6503d63a9c4e4cbd1150a2b946098b9517f630645a38b09122a1e2c1d392a513923a1455884590c6a25944b38c871eba35dc95a94a127793a9e55f88a5307229944368a2e957f2afc023804b114a023c1ba802f00062a44366c5e10ea6007c1b38f6f0d9a515255fcabf2c0d28be5c983dd145d2afe7e7804509ce28dc80b910d0de12a46b518912914b000c01788a52c0e011c02582cd107a08ec1c98f731da122962f09191059a20f445283e7008a19ec2a980b31d4e0c540829829211e06340ca83cd0d9e0664b3694da914b0b3441e8353061a0f9c8478a910332041453388a52c0d023e0178747236246f455f8003005e1d1c04791c303d246ea8e1c3e7107a17845c480b31d4e5cfcc1486030c12154c367408f811e000a8ded1bd2386581a7cacb831f2a2d2a8e1c2d125de284a8dec02f00061d1c04786d51fd606cc49c91bd0dfe423c2318d21007546f649c8a66811f3f3c022867b011d464641e8df2957f000c017874723222afc8d8c6d505a208dc1c583932362041453386fc957f28240f487470bc22afc022867b2376023e273808f0c7e13e4b7451bb8daa46f48e191cf08c61be48dd51cfa9fa1bfa8e1d4fd0df946f68de86ff0df624e42fd51bd88c60b448d886fd237734843d851b1831e592c2fd4abf8cfe041c7e78179157e46a6b5596e8a32328243a380030bc2007c1b39191008e02e4b135191aaa206cc84793df044900be00188b5005d463eb048bf29c6750f41bf94271c6545c61648f0907160414bf2516d905a20a48b4c23b2041458e18a93b1072544360828a66a1ff098c8b850df820e60648e786109a3f2ef45fc8ba9168a2c9c68f8b06a14f0af4129825d071520060248fcf1001427e11b97c70c213f2e41594330c213dfe5df8bd116c63f2c5a34a2f979e2ef45a28aad160d181e5df8bd116c62d1c5588b0883471e7c36992f0805f000c6ad80031172000c0d186bb005d13e6369823525661de20d1c02f0ca6068c00185f50d4a403427c886d180a2f445d58c1317f637d4a338f968347581c303883d105a20ac4148003005e19fc32983890346182c80b83cf082a0a1cb228faf25660e54a1e95c9025228bc5df8bd116c62d1c7bf8fcb955a2c227bfc83d0bca2174622c0b901d528bec008a5b13a25e9a303d607000600bc33f86d3145e3b4430486071dd24d1c80b4a2f800600bc33d97050c1228ba017c003117200ba336cd630df6141c01d408f8de219b4309402f8006023c622883d1efe581c416882b105200bc31e96e9046a3f2c9a3841528023b6c89990909f9720b441498352866509c3028778805f183cbcd9529008a00bc66382612fe93dfe0478c45105220ac416883d2c0e000c7bf84152c8a1e9cbec4f7f871260d4a519017020a4acc2fd91f6988b023c0018c451efe581c2fa86a5201a13e4768882f106608f47e59347082a1deca79860d1f5d3f2e80b8a130c1a1edc378877d1f953dfe7bf960695230b341c981951d4e537c5484f7f8bea000c3528c45201a13e4768882f047a3dfcab484e70de21dec3be87b71f9721b46028bd11756437c5fd4f7f8006405c51b81050c1a1bc453394d7068e075c37687592661311662296069ee720ccb8d973f06a64ec2622c003188a18fcb7492b32bc62e22622cb89188a041430692b30de131160018b8910660e24369808f0c26139c2b18a2f202e0f3cae08415047659147d7819f256606cc09486cf0bca3112047c003020e023c414882b105a184431e96e92866581c76dd401046a509c1c84d638dfe098c37d408f811e581a55fc107157e5f5a047c08f0092011c3ff8d631b43041c308823d106653cc1c84d63ad2a3b4268ac1490092592491786ce89f35c04601408fac0e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c5c0c589c71eba606c745886f164d08661d888a90762000c489821910721b640f295431e8a21943914913915a0ec210cc3b1000620e410c868d0d22244c39d898e94bb2e4c5938ba92e4a2fb24c7c045092236d2489c3b104321a44001883903c512f61af8a1a87cf0d7454841e38db20b4402296570fea078a10cca5d0762000c41c83eb07ce1cf4397873b004a1b64168804504321fcc65c88a710c621947aa90a10f5a15bc05c8913159a2b4c0778ff5031a063c8ce839108e60e5425e9703131d12f60018cb9097a3a92569d877030d12f60018cb907621fcc16886d91fea06840c6818f036a46741c8929908e614a429783950a2a263c30c84bd186a222a566c02515a5244e012810506fe061c077808b05ce2b321f5c40925b10f9e00186d9076220e402287f30a06181c453804f031a0faca1d83e687d72974022800310721b641d887f30e42013c23988a70a0606540c681d91972181c16883eb1a2a184c1c88619072a347c1af82e900d2541c85096fb12262e0458a91ad177a4cdc8138fc492274284b7d818b138e271464389af149e244c4458e0b1751347e850898f1116293c4d6886f1225263e5c98b27131e2ea268ac10506fe3b121f5c045000620e436c83b10fe61c8424780b90a0607640278025032a181c1688a5d1a2a356c08283eb1a3e061c9af4d5b8c2641441c84d1f820a0fac0c380e89a2b17ac7d94ad3ac4e2b3668f886f231d297645583b180061b641d84713a84e209a1d8c3b1116e070c52e83b10386000cb0387130ade22e465c86a08e27581c0e18003159a2b4c397871319720112569c8390c125bf43504acd800620e433d8acd0e5e1c4c0224acd8cf61d0c6d043b18386000c41c83b10e6a18246f08a5d00891ff65c983dd16c1182629a85390e410ec60e1800310720ec416895db208e1824566804702ae405c3fe81e325922b4a489c913176d2b3641c8045046e0e4c3a1828f0e7612444714a5d820e055c80b96068e274ee43f6823b0ef6182c52e8aa48763070c00188390e260ec40258049106618240f294b28387000caf381c293bf2cec4e4cbc516ae1fe457e46cd97a22d1c5b187f9161115feb3696e88387000c6cd81c2895315fc5df41c3838622d425445ef846a1e8c3ba44bda90e3a12254d607000620e4254873b2e0e15bc2488d5b0006070c25497070ade1cec3978edb2ad208f4168810707ea0e44a7987170bde067c71983bd30e112a600181c31db608f416888391d5215bc3a1840507ea041c1c883951e6e12a425e8e332ffa50f225ec00310721d0c0a48153079e1a942fa85ef0bc221ac18b86cd097a2b348b944bd98222c9c5a28bf9172632b425e46cda0be27222f7c14902a60f3c001875f004a17bc2f28d152e9a03a22f7c9df1a3d12a600188391db61d0c0a4856f0d9a17bc2f086f10dfa1bec300818d0d9e12a43934f37847a0b4441c8edb0e86041c1c881490ade3ba4390872329e61804248818d1bae178425486ce9d530b44aed8002959b21b46098b9516522fec3c58acc8387000c36c81c32c0d38de8288fe3153f00dc82741c385a2070c00187351c6e0f3c41c87db0fae452c11e90dd19721c8c2398775020a1d0cab481c503b21df43cf839107ea2a7c1ca856f1d522efc5f78b95168e2d8c60c8bfb19ea18ac9c098469d5321b45e7961916c22d145c985a11d52503a0e1c1c30006366e65c9606996314cc2978e7283873dfc71b86632c0e000c85a873b0e5e1cf41688e37107208f454f856f1b36041c1c894f30e2e067c13081c31c66609a54fc2d100063cdc658804524de2a7c9dc50b59c6e000c41c874307ea230a7cccb9522622ca2658c0031e6e479a3a1c7dd008632c4391418baa0e15e42bd84570e8502d605a818b02b1244e5f38c0712262fca79bc2c9196538de0018e371e6d3dfe36c80029e6f3cdcb034f73acba406279bc0031db73f3c6d04ea7877228da568c6d915a138de71b96069d0b45bc5d14e378fd6284a6d0ccdb1425366e2488d5baec2336e3f6804483c71c8c0f1819526412b4e41c919d2ec206546804ad190723b2255fcad1170d2a4643584b70445244e79b8ba28fbb1c9c56f87208ebf12444c246cd8da212447df8cbe8c0f14cc29787208a071c8c29b8726811f184c7f185031f31000e04788ab0005180e48a98bc87cf185c1c38c9e871301141a88d2285ff14bc266429585a25fdc1c5839304ba1d7a047d607000600bc33c87dd052900be0018d5b000622e400188b5011e00bc17f960700060e241f386030f6a00d487f46038c7a1394beb93471dd10f9e36d83e687131b4c1c483e70f4e5ba494c823b0eda5f5c20a43e7a80208f4c1342ff805e0bfc0479171287a581c4898a652ffa1df44368c0518262e5459496830f6e284a017c08f000600bc2f083e70c0e55a42a99607000619ec1a382c92eca139c37686f1047a38cc172839105ce06343018cd1019a1b3a303c83d000600bc2f0834710d60b24186830f22e250f431e8559031a3fd417480cd25b619ecb8d42ff811e0b24001802f0bc21d4c6b4919106ba20a4415827b05fe581c16486070d9a0a3c140828b050e08743bd81bb09ca1ed2366c415009219fc08387ff1b423b6c8264607ac8a500420a96e9070b19fca9442ff811e000c01785e12322581c00185e11ad220a43a982ff1056) (ReplayFast.packedGroup 6 0xdfcb0e4afd9b863c4c876486196aa2d347418b5081272d545a68b2b16ae2c342a5878b2516024a359d8ad18f90f9e10488370ada3b4445483e7214622ac85086b315fe2c7c5f28bc717422d640b482a1002e026c7318cf901911ace85083e70d661ee46ad46b396022d6c5e48ba3162e2c821f3cbff16062d745e58d1f1749082645488ad106e082407a83e70bbe3bdc43583672de65b2c3598d752efa03448db846530c91ace1f3820901ea20dc2ef886b06ce22ac45688a91dee5bccb65986515fa1acc5c58b8f170e2e0c5a58b1116fe11f42a588eb1f6e111c250948913511ace1f3820901ea20dc2ef886b06ce22a44568ef711565bccb65986515fa49f41d386b316d62dcc5bb8b4916ce2c3c23e82a1039627641e788a70f6e4dd2359c3e7041203d441b85df10d60d9c45688a91dee5bcc43996ca87cf082407a88a9115622b441b856d0d6617146ba95212efa21ac048926b27f611cc6ea83170c221864664886116f6300c6088b9317da2d8458383d102d20bd44b8896f192a262c386950d1c3210940e28b27168a0a4c1f34cc98da64ce2430cf6324fa20dc2e2886b062e35d404888611e6e291c5278e851f7a01a42cb84471e4d291e7b38db490c320dc435831706d20b2c41a876f114e0f3c6b7887314d62a3c5b98b4916e22c3c17a896f2b8d1ace10480f5115222ac45688370ada1acc5bd8c0318222e4c5f68b61160e2f3c1e881690646395c04d8cc912e625bc70f8d7713162fe40648d7b002a2c9c4308fb28d6722b47b186b315fa22ac523927c95fb176c10480f50ada292e36a9338948f22ac454820901ea20dc35985db10d60c5c57e8a471e6e292c01c8d0b079e229c7129383092e159479284cd002a111c4398b6b16922bbc5b8809b02d21b8487180c89c4b15b41848fb12e6655ea525c56d1aaa5314c494a478bb6082407a88a9115622b441b856d00423b6cc468eff0c1e19042b292ed27051ace4568f6311565f4c011820901ea22a445688370ada38943598a47114e38cc18486d3106a3d3c30b8d550ed2292a719c209106e22b407a80231c4a1acc52388a72c564e0cbb54a478ada4bb4523814f1aaa06f4b8586d30f4e1bf2523d2ed0ada10440218a470502219c10f81bd1aaa5314b2146b39c6622ac4548be9041203d445688370ada428c73d96f30d660da4369886b106a3dfc3f887ef008a3d3c3088d550b12358a7a7c6d302064acc7a74f7f915222b441b88a7079e5f72719c8370ada217a359cbe91cf6428c95787b91c660e6c3594e25915622a45f48023041222b441b8afd1efe389445387b710e62dac5b98e2716cd3ece41b88a706ba3ecc34e83089f67229c07a8a6d0a663ec2536c04515be29b2712cafd01ea15b41e788611c4a053c30886191b6a3aa652a88e10f760e9c82a98789c4b0f3c52383171a1721cc5b58b4915de2cb45f1c09b02d23452430c0f50ada0d74523814f10c23552523d2ed0822010c6854209915222ac45688370d1a1a4434988a1113a2f8c7548ef70bbe2d146018c1117da2f3c02296cb06ce212ca58886b17f22ea42a5847d1c4a302c52397090c86531495d82a904125152154c22f05520a42754cef70bbe49f475494b130ca1d1c79e4ea98bbe15b4b158ea90da61ae42ca808325665caa754c5df0ca615b4523887316d62dcc5bb8b6708fa3aa277bc5df0ada5134042835f28ca177c1af8c2b02fe21aa754cf490c325b5a741cb5d2c4207fc5ad4be3915a30d42b68837115a22ac45486530d1a2274b158be30da61ae48f58e8316f630445f68b61160e2f3c5d481691cae152c99986b49d0722acbe988ab11521a345f4856d106e22b4329889d2c562f8c36986b923d63aa25f1cbe3186b60845b24be397c62dec5b08b072f222f3a5f1c56d17d22bf493e8fb30bb621cc5358a8f15662dac5b98b4915de2dc4191816917c62cb41d38ef7186a36d430c85951d1a01a47414c35949e29547428c351f7a2744470807500d638b437093fd18ad2f8e04d85db1ad22c3c0e590aa95fb2fa47b2878b17c62bf45e28f2316ad3ece93e8ea990e62dac5b98b4916ce3aa45774f7f97d239ec4398e3291d72e3c5c6878111d53cf62b685db23d6119432084970aca133279bc5db1ad12fa65818b5d17d22f2c5bb8f23a66a3cf276dd0d70ddf42843778c029cf72bfc58f8bc716e62d6499a8e7a9adf2c0c5ae8be916ee3c8c6b78f3c9d5305a423e854b21da3a2678986b4986b293c52a896311c230d43dd4cc996f62e4c5f68b61160e2d146648bce9d0b293c52a896311c251f43dd4da1a44236843bb4e3396d62d245878b67162e2bba6dac873279a2cb26d0d22100fe1dea6cdc35d309d356e6ad90f291d72e3c4758b8c9ab7366c6f48e271606356c6034d9b974a2d34b418b129ab707fc5ae8d1f962e2c8a501ca0326c5345617a8d6f2ad930d61d382d8841f083c59e48eb97162e1c4758b828d671acc3c08c3515fe2c7c5f28b8b054205a47b64c358d664a54b878a271ff63a245bf4b1788fa072c193809b18723932566c7ed28412a463f580fe9227077c1a88ca320111d7e3f6877a84330bcc5ae418b800620e41d8821900921a4c2058107115a229cb9388ab11521edc36c82d12bb60e341c9856f1c6e063c0ca83bf29ae02d425e835f0ebe1244174872700d21cbc75290a12df6)) (q (ReplayFast.packedGroup 6 0x3aa696c8e8587fe231a741c83f1f4a229a73dcd1f2c5538ce51e89f13146435cbb78a8315422fb45e78b930d621abcc3181670a8a448a712cd8121ae59845fc4e1f90e62d945b88b0f25d62cb24c7c83f131d380e7638ba89bd31dfc7a04dc3909e28cc6278a351afa370c222c4452389370e5418ae115422fb45b08bcf17522fe45c98b45164e503c65686e526aa388c0e3845518c1366e6bc886f16c22fe45a28cad27a9361636c8eac995320fc6544d6f87720aac21f4d5ba98a19042ff822d2fcd347e41f856d1f05111643784449a330fac9bc8407059a1fcc6c2804499f320fc67c4d0b8ada2e2267cc6d90c0d078e308810703c532be083909a978f024c4634b5d8ac2209a3c2cc0917ee1e1460a4ad197f259acba74713874e334a1c7d4c50c8217fc11682ad0ac21c4c1c74a4783ba563a104cc0917ce3b1c5d14093906e024c104873b0ada2f1c36b87e91c0631ea425d27d1d52291a182cbed16c22f3c5938b7b16ba2c1a049c209115a20dc2b6884b11561a342e28d752a42123c4548ad116461b5c3f48c7b2e4e0b2c1e78313060a010c3a1972b024e02c497a872f10ca32743be802501e21864034809318222e4c655cb6119ea180a049d6791ec6024c67a8a4b1ef92c8e9fd84eb213600dc90b484b841222b42b6884b178e2c8c65587e9106e2c7c24895ba9957082441b8ca98d22263e349898e98ab292c59c4be982ce10825e5c2c911460ef412a8390978f2b44b154ba597da2d845e78b2716f62c1c1e88b5da66a543258fc7f331092ba66088be9171d2b461048a6f8ada2b42531c40b020e02d2525c3a7174928760939454909708242b6820e8d5715b4abd420f859e576a104c8ad106e15b44548209041e1a3489d85c51aea02bc35596e72a3e4f6ca8880451f3e3e8455d94d7051242843db8e2523d255ec18088a50c32111c1ca95071116293c7de95f88d57083c34685c504125df420392548c072e4c5938bf916f62d1415081a7072e549225dc4971e49083e41b88ab1152082410786030ada3e8425d46038bb628743a384652a46017479e44bb841215b425d83532c5620dc2039705059a06740cc9162897722a43d68209041e176c41b856d10d605fc2c884bb114258ac1668786897703d4b8281991e89083e10488370ada3e84455820f17da22a46088ba90a96300c5e7847d115a2e4c1048c0b2dba298c25d87b9140e4284223917f144e1aac00a936326c22c9c149874906a21bbc11281bf1095083e10488370ada3e8410786032c55245e1968ae89097212c0de822504be1c0a425c56d243d180e2b686028d57082441b856d0bbe0d4c4358603221603d2301c8371711083e45688ab115223ac10488370ada42843d686030bbe3bdc1a9886b041e1d640bf85910c324f345278a51140e3d7435580f526f23d143db81c50e166072355c8a11b8d180e45688ab115223ac10488370c06083c35583510dde58ac9bc8407059a0c24059830e8ddf1a4434988a1008a076c856830a8d570e9c850950710de2c04590832f1fcd180e10488370ada0b1c41a819907cf0d1c163883719a249ec1864209915222ac45688370ada08241f38b9317da2c8c301868d0b8a548423986ab1baa52c45c486ee8d5730446018c0b0f722ea4561854b1dda281c513880b26c642844258b268c0708241f38b23115222ac45688370ada1aac2ed8a4b0bb62f3c6088c0318161ee45b08b9315c22a0c8508bf90dde3cdca588b450c0655ec58384472c5e29bc4fb89ff0902120c6658c4f1aee1c2c7118e6100d630ea355c8ab07ce2fb44548c03179e298c35590a087cf082445488ad106e15b41f3859d0d1a1714a90891708e62c8c58f8dd52dce2e2477b94b1008a4284a838409046e0b4455d838b0f6e0e5454f84eb0c1e18644458a4f14a2281c7ae87091a3248b258fc20907ce1a344548b230b8a22b441b856d15862a2c77b8619171215b4b8991b700d22c7a591c8370ada3b4258fd0a12e7a28448e28b1d874e4f3418c91f494971d1c52543e78ada20dc1048b8907cd2c0e5ff8fc5163d2b562ef884a8d5715b441b8b8904110f9e10488ad106e15b41f38ed12e790f9e1f38209115222ac45688370ada3b442ed837521421aac77b94b12a0e51745818b1d10de2a7456b8b2115aa2cfa58eccf517ea2d04b348b2296072d745ab8ca90f722d6a355c56d0f5a176c355957b02fe21ac18b90a12af6111c50897030dc227fc6438d7714a221bc5808bc92a662cfc9dd93cd10c301a430c85948d5742842b682c91e6e20d4a29945d214628444308bf30d562c72430c5db315e072cb418cab0f7229f454e8b011792026c17b896d12de35f4ae3861924a50f9e10488a9115622b441b856d07ce3b4447543e7841222a445588ad106e15b41f38ed110c1049e0c3812702561652430d45d1dee083ca298861063232bc1d387ad2142177c2b68b0306ce21ac0bf85910b2e18640348ba5a3ea4f32581d0a118aa541c7f38b1303fe2c821f3c209106e15b476883e728b92bf62a589eb144a46ac35a86b71cc61984baa43e791524284455883710c20f9c48a820f28a632bcaa2886f16022f240b4847d03fe389c04d8afd0f6e4c3468a43e7915622a443083e70412514c6f495451152428487981ff1602366c45488ab106e11f40ff8e270f6e2bf43298d55114e) (ReplayFast.packedGroup 6 0x78c5e381710616101c3ad943d05921d74429964d062e50923aeca3b192a2aaca2e886f17922e8ca5a8b5b08fa2fd43ae8ff89557300c5e78ba917262d8423e83251c9a3fe4593875d838a0adcb9881bb043e0d6c011475b83c6024c0b88803111a03841e6c6d51ac5038660e8853147626bc070430b83c6024c0b88059071e0c2c1649792871f0b349bc929b0fce1f94ac0430b983a214c51d89af1006223418588291ac60386070838f28ba136cb9e8c1d10a628ec64a9837146633bc627886f17922cfc5ad8e2319ba241c02a438f98062a0c5708bcf1752302c5b0937f17f10c2e45387b701c328ec64a8d1d2ee501fe02c81e30ada183c30881d301c201fc4208a8b0b7e171c0a6926b2aae4de4b15407fac56078c04980e102e215b402c86110c1e041418588b100fd0c2e2b6922124a21ebc071c6d5036e1bf203fc56d00b2183c308810503c6024c07081710616024c070856d2bb20164307807f0c22041c08281e302e255549bc838f079e0e1c022851709c200ec1208dc3056e06bc44d856d2656164441a910f0332038c10f438f812615b402c860f0c22041c08281e302e2229c414882d2656164488780e501c601142708527007608c468f838b155658c2070c0590ada183c308807f178e58ac1fb8105020e0b4402284e118b901fe0f1856d00b2183c0e986110096011c03f83ff01c2210454585bf0b8e2aec9358adf051258ac0d4c2cd1ffe0c02070d62b0ada0164307804b20ce024caec807f07fe22c430881e3020a08dc0d486d526561644336910f0eba039407082af087e329497793be85bf21bcc0d41a980b201fc458856d0c1e012c83380932bb2078c4278a3b192a58ecb6e89af09b63d7451a8d811a924284308810507fe1064134804726561644034910f01ca03846b7803b09de2e9c1ca888b18e221bcad782df0c6229f45d18c0717e60cd40d488cf1cc501fe0f1856d00b2183c0e98611178e1f9c03f8841151616fc2e38abb081a49aa03fcbc703c6024c0b8856d00b2183c02590670c225764b1587e7009610240828237114e20b41c58a67079a2a7c1568b5c80b3024caea8059116201640f1809302e219f403f94c504821864346865318fa09a41c78e33109d17c604282ec871f19f434887e708120e3a185c6d50cd901feb15809300fe5752158c843062901fe44c8059116215b41858b89088e01640f1809302e21a3434986910ca615b43ad82c9106a31f4235807f03321f9c2048509104e0ac42f8971b2e3a0c522f8c84f147626bc26d8a3319de325451a8d7d0be221bc5fa90e88eb71a4c3488c0f08d50c2e2b68b89061517c66018a83179e2ea46058b6108fa401c53b92050eb50c2e33e868d012615b4aec805903c605c434986910ca64cac2c885f12af2020c07280e30616357c607803b181e1584bed84451a3f0adc1128263104d303e54f8ba6980321bc5facbfd17922e8cbbd8b20974f0b4402282370f97595c1c5430b98062a0c5708bcf1752302c5c98045168a213c23e900708120cc45198c431ff233bc3e581c5240a0c2c64c8b60934b0d6ca4a4059ac560164103c56d11322e2202cc0590126078c3469699109e081c51d8c9510e65b7246cc39730bd016604981e30d1a19f432988d90c32303c4278c71147628f464a89f100b25b7246cc8990126078c346867d11b2111c5fa48eba7d2213a46cc1e311b231f44188093180219f4868868d0ada5764995859100d217c4abc80e501060c3c85087ad174e36dc4278a351476360464a96dd2c760c7c16e87132b5e06844758395070226941c64c0f9812303c5fb877f174d3006348965697eb42845d3884f146a28ec6be8c9525ae1b845f88bf5173e41ec5f94ba7974e2f346048beb181e07fc6004ca9909e28d451d8d7d192a1b845f88bf518b62fca64eca330f72310a0f1c83f1952078c68f8c9d0e5a5d6a64ecca903c6347c2b6868d193a1fa4b89985d1cf53a564b091649d072fb45bd8b9323ba2d1273dcfa52e4d347e65481e3193a1a3468f8e7b0c763d3a73dd7270dae20fc2b68c410c223e940a78ead0e85347e0f18ca90d1a5c9c64e883f0ada5c4c7b3863b2e2a34bc2e081532ce532763f486d70d1a0fac78e8c8f0089078e0f1962b164720fc68541e3ac56078c65487df0d1a20fc2b683eb1a32323c022848f0e2b16fc98885b483c758ac6548b230e2a1a342b68c9d0fe61b640f194c51a3e102c74a4d1f8fe620fc65d87dc83c720fc0f14c9d8d1a20fc0498fd896471a3441f856d2e2a34bcb8c814d091e32ec591965715751c56b1580930e2a32a43468ea92142190441f856d1fb21edc3f995d5008a102c083884f118e185c51a8a3b2f1e13645078f5d044e1d9cc0d471599521a3441f856d0c1e18449108d1f1cf61c54bd68c9c9cf71a347414ca98ada39ec654863b0cfa34bc6209727029e124402183ca995339ec3f486d7107e3df46548f830c86404c7a78acf1efd3e0e73d8d1f19525c9c3f486d7107e15b46208fa51eff124475687209efb39ec3f486d71a3e20fc2b68ca92e4e5c4c7b38f7909220f2c39080431036053c3ba82331aa93d9eb938fa51e9f1fa4b9386d7012653149618ea92ca93d063f486d709220f2c142881b0ee93cf6368860720ce1bec49c866c9e4f30445938e8b17253b6e5e78b931cae2d82756c6f302fd))) (q (q (ReplayFast.packedGroup 6 0x3940f1849508ea15b4601804515062b845508bed17522f3c60881350a9611f44278a3b147a26bc64a845513e25b9425287b70f821f0c223875511fa2484aec8b6111d21864a6290130d6e09045fc85471c9a23b40b28018873f03940e98059012604741648039077a3f5cc1a40e588ea074c02c81e316ba03d407288412e46171c22587b70fde0114b1c884f146a28ec6c08f5d192a0e7cbda80590f6e078c0e980f510e611ea2b4c56d0c22443c995447b96de2ddc2a5880b0efa15a47b2439f826a2d145418ae115422fb45d48c1116f62c1c2a58337073e202c3be847b17f215a636986fd03223c1a23dc54b297a4d844ce91510e1209b4476847b1241112e0728b5d178e11d402c856d157610040228c412d4e354a072cb5d01ca1edc225884f14761154bda884f1476325443987b72f01115664a96248897078c5ae963881cb2d7424a8093178e078c0e9847500b21d54b1c80450802112cbda8873109e28ec4d784db1eba28d46a4841916de29ac5b58b77165a2d2423e854b063e128422380e50c32531480982412e8a3f347b28b71075e07ac731989f08aa233a225d639109e011451d89af09b628cc6778c95168a2a0c5f68ba9179e3044b728b6108fa111c18f80e50c32404c7638bf90cba112c3868c991e6503962b6860f0c2256bc995859109ca4fe408183950e520224072972904be10fa24ac05903c615b46208641092a15a4b754b5d83a6016408e8bc707ee3a9a23ac47500b21fc40498e85157511d602c98ad3146074c02c87f1178e0ffc0f18475109e28ec4d78c95315a2d74b3c80590fe20ffcc568bc5298a0aac117829110e607146cb8b6a978b0164c56804703a63d5c2238b9fafa6152c250847d1b512d760238bcf2dca11f42238f57298a0aac1178fc705211d8e27d84a088eb078c23a805883a7024c0e9805918fa1d76c5696988cef2dbc5b58b7708fa152c76384a10c32111caec4475b15a58e20e9c47500b2194c346867703a61accbda44758d1a194c02c867703a61acc23a467783c6300c02c86b328b1164e51a8d7d098f1b8473f44759c8a36a20e9cba91c8a2f3a070c253104d01fe1a2830e80b301640f1856d00fe18ec30781d301c22104b8c40e180fe22cc04980e12ba90dce5f88b9f14ee2f12070d62b00fe078c45780e12f860dccaa281e300b201fc45780e12f860b24049856d0c76183c23a8bfd17922c044278a3319de164c1de8f35098e36da2c9c1e317fa01fcbe1884f146633bc5808bc900b234bc0828107012615b431d860f24a200ec99584e12cae01145d382e31e6a36dc42191c8898f210c9bc93f5098d11d60f1807f115e0384be1886f06e72e4cb6e8b07192a28ec4c840e18ada024c02c807f0c7634bc307810706e6307407081e31b6e164c5fe8a7d15ae2f245d18c07167e2e346e483a7146a28ec5198cd31b0232546278cef00d2388c92185d9160229dc04d949f0f8211d4c02459390de03821b9c843059a4de420385332e662b7c186947f062a0dcc06885d90b25038603f81e3115e599203fc0932baa58ac33b807f0c825314164943d01c20fdc65040e181c219dc164807f0c8250f442094c500b2078c0498bc7071e342c23595911586162c45182e703760dc233bc0e1108201fca6282410c3201640f186770eba5c8c2e390d70ec52aae15a8d668ec7300c5418ae115422fb45d48c0b168a2dec5838df7066e28d451d8a3d1b023d7464a89f1073e1d8c4f1c8b118211d8e2a587b91d8e47649b08eed18b61adc62f826d08f604ec61b475d8cee0384420856d07ee22c455d87b70eba1edc5c482de8ebb2fb45d48c0b1822152c6f48b8917f119deb15807f01c22104a62861900b22f1c1c786771a1630744298a33189e28ec64a89af146a35240f1809302e2210402c856d28ba21bc5d18bf3167e2e345ad8445279a3e4415b877d0dbe1d8c0d0875c8ec71edc55d8827079e14f4a07870709411d76384870b08e607143ae467780b201fca6281e301c22f1c1c780930c32300c5f68c0b17262d141988855146a28ec5198d81129a32546278b61155619dc0d08bf9006606f437b8b2708364b7a1c7c407071d19de5c98b4506622ea40f18c0310aa28f44f88a33189e28ec64a8a351b0235f45508ae115061674120888d0bea2d8455581a100661b9473b83a508aa317c47689e30ec61c2423d913f250a050433b4aab96c2078c5a28b93012605c4420856d15560f3c37b940f30fe0adc0e280911e565e2a555cb6103c6300c42080930ada2aec3db88190e121c2c75d8473038a2c9c3aec5bf0b6a5e2c06e821c86170adc0dd822481c358ac049807f0c8253140f180e107ee0ee4458830b0592439461f838b276209546ce8f29109e28ec64a9665180236da185c09303c601fca6280e111620fdc1dc861906161d6e118830085bf42844278a3b1eba0b7a185c4191b6e0c2c36a81b72ca10c2e850884f146a28ec5198a3d1a92325467789f12dba58eca2e888b306e31c443783af17922e8c603912b1e66337423e8e2f313e1adc0518aa881c301fc32094c50c86024c18585890b1e0384164943d188e2f2c45182e70816101cadf81bb030e0094b7c40e180fe024ca62805903c622345e3880302e21d6c20380e08eb7078c049817110060164446838f01c30384ada80e28617024c03f8641298a) (ReplayFast.packedGroup 6 0x24c39484e1174e0edc463447b859235aa1c0c09307021d6c23d95d48eb715b442182cd193d11ee0f9838116460164232875b298a2d5c02c838108ca15b43e5859700d207cc3ad847b11d61df4b1092ad063e1b5438081a11a4d23ae0f987cb07020164232875b08f6531430c88eb105a51dc373874b11de57a2475c56d17120e023e5c1f307022c8c02c84650eb6531432180930bba2d5c4d188eb0efa20a44168701031e09843e54b5780960164232856d0daa358c0db823105a21d2cb1849a380b217740f9838108ca1d6c049847b16465314321861911d620b4373884f11df28d46a4888b072a2e9a475cfd906121fec71a86d5030a358c463874b06de35ba23dcb23298a0164232856d1816304460187b9079a2c9c989847a879b1d2c1e6438181260e04aea475b8ada184408284548dcf102c083929a87031b9c85094c5012615b41c084470eb623ac234475b90860b3441a8199118e08c40d44469981630445fc8b452cb62d821c0c6e70c8253140498381118e53dc3ad4381870211a437390a1298a090430c8059093215b42b989a32af60dd42e1884f11de28d451d8a331e62352464a8c4f19de5d5ca2e93cd306e21bc56b8c0716b655dcbbb814320f9268e8508c0b18222a0c5708aa117da2fe45a28b0718062d843dc97571bee26749499415147628cc51e81cd0a86152464a8cef1aee5fbc220845b1336268c5e28921090a01ac9e144698dce4284a6282410c3207cc049883f1a323f643db846911df213c51a8a3b146628f46a48f5d189e35dc44591c5279a0ebcbab8c7110de5a2456b8c0717e62d6c4069151156a23ba234c1f301261b9c41f8fd90fe61edc1f590a10c8215b46058045109e102c0838a35178e185c507978f09b2089c3b3438183e632941c0809300b207cc37385dd08d24284a62861919be32bc29b852d16ad337e04986e72142531430c81f30ff632be7ec8829109e28d46a491c5279a21bc6038bf3171a56cc1fb81a12ca111a68508469003e32bc3aa87fb0a6e558a657cc111806302c3dc8b45214232bc5b0853d063e4a4a1c0c1f3194a016437386190c8619042ee804b0aca0e02657cb4516c232bc18f8cde870342843d6884f146a28ec6a48c95195e47149e6886f180e2fcc5c695b303420e02657d0a108d2300c74d97ee994b024c2b6883f1fb21fcc6578ca499532d149ea8b60994b0fac02246e78ada07cc30881050c1e01640498455088e4944833973304620b44025852f26f256ec7ec90a110521b9cba481c519511b9e85082d12bd258c451a81a11afa1b9ca834ca182d20c8c9dd41f383e658aa62ecea11725311e20496c4981f30445a083a116ed081e3988dd7031a4a8a0f9c20703e530060af90f483e7024c0f98c090126574a5f8c2c90f0d07ce3498691008a07cc5f8962a97eb20fc36c8dde979720fc5e54bf1812610246ad41f383e658aa27dc4fb09ea1aba5e5c73f03ba1b64391487d90fa2dea5abc4cd099e007c3ab49c996ae3d644e44bc59542232233bc7570042134210cc03708c211520f9c6930d2201143498691043207cc26dd43d174d07ce049868d0ada0164c3982c921421eb42048693006e11840c2932b215a01a46c2884f147628f47ae8d77118e30fc6ce83b70c160e2c28a827d0a7a10fc18b835509b6301c5e48bf316022d6c6058b212b66204404d81f289b721bc24acc1118062fe43dc8de884332f1c24a86910d26086224ac05908c200e401b97ec886b10d421c945488ab15b42c893eb26550866a7b8ba683c72d54576972f1695074e3dc8c5b101a091c93440e180764acc07140598126016422a969880b30384457805881cb17bc08e405981ca01640e980e103c615b410c80f5092a41343d380e2892b03842b681d3043234bc71492430bb20394a0d81e3092a58e44278a3319de21cc5b38b6b15de569c79a8b48892b2dec5e78b07109e28cc62788b31726395c23dd5a716c1086607080590c7615b4620921881cb15b402c80e10c7631040e9860f09ca158c69781e31b7a0394023813524ba41340a282410d9e22cc11986db0bb2213c51d8a33135e325462784db08f60b4c34e82cb036a210c44b819f2c6258e4a8d8775038a07ac3be84952d7639dc385870d306e06ac291893312421f0c13c8218892b2ea46cb8bce88f7074c070856d00b218ec620860f09ca158c69780e5028a1b3c2ec97130ad109ce6778f3481cb074c070856d0c76115433b40e180b203943ec81e3012605c413981d30ada11ec0248495114e20a45cf8643298a19044b0856101c21dd25cfc60f0c22139408189612e51125602c80e50fb2078c049817104e611ec0e9814f092911ee072847b00b2074c3ec985d0ada19deb898f56892b616c6aa447b80b2074c3ec811d211a17bc4149657114d11d60e0915688ab4b3402c4165a11a4c92072c0590ada03947b58164873f594c55d416581ca024c02c81d3073e078c07a8475092a05940228677026a115423d97b496bb026c19592651b2111ee2b6847b0da62d7422393dd0dfd2d76b3c884f147626bc5cf467780b215b42a3c8431f4111ee4278a3b135e136cb3c8873109e28ec64a89af1eba28d46be82d316de2a3c5b586771eca2dc45a4847d0cba398cc4f86e30e1a23f4123893724d111560f1839f28b20592225c6d31ac50596049805903a6)) (q (ReplayFast.packedGroup 6 0x1acc5e2805d030a011225dc20700221acc5e2805d00b211840c28bf5012615b4022925d16760e7c07a86db059600d411981b518ea0b94175819f2c62163410284ba978b017402c8461030a11942b68047315a1fc4b9582cb0f6a0994131960305d6163c3084b5d83620dc2263c8990d39004602e86b3030a0042261c1c52d1906162b6908d193d00460498059040e1acc5fa846100ba15b40c2925d01ea1b6c2a38b3b006a5a6426180890022170c7a3839f1e0e11cc25787b7032e2f2c5e295e8898715b402e8059040e06142a3925d0d662fd404985dd194a131a008c4611676090407a813508ca111c2b6884f146a28ec5198d7d1a9236047ae8c95189e33bcb1c836f0f6e1c2c0e2801119be2d74c3286191796130c2ca4bcb835e087c11082b506d92ceebc18d54898f03d423284470bba12ec00f96992bd228d46be8e7f0dca3f244398cac86df45943be84c6830b1acc02c805d0ada2f2c0c288410b8616e42a380b0830b2f2c0498059040e11943598461088e01742b692190db601142a395090fe22c8c46c877518ea20b401d81850efa097c131819f2d322cec7d1804306de10fa5e5c6b300ba024c5e58841008a1fc45914bcb80b2081c23089050076177404984650d662fd4223805d0ada486407a8bca9677213c51a8a331afa313c37089c993922cea5fac05908c2119402e856d107e3d3cb9386d70fd23104b318743248a5d82359c09300ba081c223805908ca1acc349869118fa1fc4b95877d2d32164c4274bcb8976007c36d80450a8e5a64ba195e90efa164a5abc6930d2220fc3f4976118fa12b45fa43819db62dea117d4272939081e117805d0ada3dac02c822f3026017410383811e9e1904a6280930ada2d5c07a8c9f0aca32bc3db8bcb099a162c68c4bcb88e62f2a68cc44b09a219dc0dd86db059608cc1748205033d342e3848c02995f531432184970db60b2c0da8233099a31d470b48eb8f6e2f2a117c05d040e0e047a794c516ae03d422583810ada017410388eb2af601642e18b57193e024c7a7822f298a090430c8045026a32bc3db8bcb0026151cb4c884f146a28ec5198d491b023d746278cef2c722d7666f97d32cf25d14439923d14d62cb45b58aef16922dc45ae83af27cd337e6088a8315c22fb45fc8b7b179e2c1c5a28b6116ba454419b989c995f024c1c08207045e2d5c2b6805d193e01147a786410aca03d4a6280590eaa125c33b86db046645940d7825f19be0714b4c884f1466313c6574cdf833e0874416836d0802229a657ccaf10e62dac5778b49311638aa657cbcf160e2d145b083371c5523ae103838100ba3d3c320856d16ae327c2b288ea994b210477a4c9f8092139c7d84bcbad322f1e4278bc594763254384963896af4b3402e422f80ba3d3c32094c50126012c3f885650eaa404c1174b239d0a229a117c05d0096011cc5688eb01ea08bc3f88059012615b4abd85c32e56125c131825f0cee4efc0ea83ff13470db410e48eb81ea01642b685dd0b2e133426b80cf1e36125a1c0c20700ba0164049856d1882183c30884e51dfe23acc3995dd23fa4cac01d806911de56047d297270db61a7416581b5046603d424b88432c62067c79484d1038a0814a1c98410f6e0e0447cd6392a362672477c047315a0422475c20707cb07cc02c420787ca081a23acc23183a2d0a1f2c05d077b31f43f886db0d71081e1de868d00ba01642b6820707ca61ccaee932b2e3e139477f90cd007611d4349869100ba01640498677008a08bc36d82cb2fc5236601b80350f6a5caa1f2cc7d11320f9223dc74b1ddd0f9602e87f1077a15b4995806900b216442ee80930d261a44346865308f61b4c41a8455280e5424b9595a7032e06443be86ff0e965a640888269109e603c51a8a3b146628f46c08f5d189e35dc675818307fe0a4414992672b5e0b74607824d102261d4bf983e50026004447c8a9687cb0f9443997d316d643d49dd813919090f965f68b7b179e43d41f28c8488f701743f880590d261a4423d4569881a55f223dc56d0b221774995910f08f61152103c20718f9060e60e81831c025214730447b806a1304b95420780ba1fa436b883f00b2024c2b6859118f6081c5e5819721250ef6349869128c20172161c54705860e065f58b7917222d7c5e68e4116090b0e4278a3d1aee28cc6778c1d1c02060c46c8f9483072ce45758b2b166a3284597405d80b215b402e863b0cfa1754697922b0c1e1eb4161906702fe01242a9852f0d9e1354459811f0306037c92142c380b25b3402e42678e621b446b142158a5e426a02ec05d2c55084e184814f114d08061b0904a83e715b4c43856880bb0e0402e8b2303e60b24a6283bd0dce2d5c5d341f383e601741c0805908ca2c8c2b6860f0c224cac100803916ae13aa100c7290a0e605a02ec38103e6016402e84610f5a0804a62858f2be5080602c8461287a0b24049856d0c1e49443e584eb0a6608c40da8fd90716099ca1f882907ee0804161405d87020b2402c98130f5a11eca6286410dce0b241de875b046206d4022838b04ce50fc45183f70586084c2c5821500b91d6e204986088f71eb404981f3070211ec02c9813059215b43078eff0eb600e41de968109d608c40da8fd90a5e50fc13388290cee080610097488f9708dc9ae475b8ada1844083860f2656) (q (ReplayFast.packedGroup 6 0x17600888b103aa0514a62864100ba163caf9962a80bb07cc02c81d53026051432094c50c860174049801103c215b4115884302121f7c3f28e6f102e08541f28496842b08c4266410990861904321801100b215b4453840f1cde190c2b68555302653147d88109042a0bfc118c1b509a2162c117d6e1004108ae04981f300b20754c09805d09d60e04b1441f380b20754c0981450c82531402e809300220784164838f0dce13ac26d87e5059250f426d855503e6228c117825b104d07ce034858b0456135a0a2c1d500ba01642b6860f0c2261cc0f990670092012c0a28e9304625cdc20893d9058e3e04b7642319d26419c0248093105a210c118837127b24ba2118d067009206c4b014145812615b40ea805930e6017430781f320ce5b9cb998461059249449bc943d036a0bac1728069028907ce2b6805d0c2200440f987e70fca5604b1541f3ac5601749bc81d505924cac034856d00b247f4aee98730c1e024c00881e103e61554270852f09a200eca1e822b80425cc40a2c317028907ce2b68611020e07cc204804483e715b43088107059201648fe98730c1e0044453883f008a1f2c89c943d0042156c49284d083ab0044458962b03e60174008856d03aa5ccc3f387e51dad075602c81f308c21194223809300ba4de412e86430b1e17fc35984c909d607541e785932ba907569bc809306da016423085ff298a119400881e12d56229c302882d107e075402285550a7608c42578d1f0d5507561b681d504561aaa359d37900b215b422a8409008a5b9c05c4455a6f22aec05c425d80ba4de41ba805903e611942238093002207842b6860f0c22419c2978cf9020e04142aa96e72b7e1154887825d079e164c5f58b43182a2f345c88b0516be308c5f14593983a593451a8a331afa313c4ef96d921d242f4abb425d8ada494411882d1002201641c5826504ba43c42ca44558bba132426a8069003e25e4aea8c1d10a228d46be8d812bf22b421f2c5c315b9081e10a861683e758ac02e801103e622c410341f38126004402c81e12b6a07cc38181b72989081e103805d002211541f28643298a0e3c27585930fca298c022459381260164008805d07ca53141c784550c82081c2ff836d298a190c0f0856d008a155435985932af51ace01084d109160b4411886ab8d565b045a18bf7182a1e14bf58fe716491aae6cd8395088a0e2c1e786f68b27155415b8d1f104e12dc53382590a76181463b4455840e01740498059002207842b685dd0b26190422a81070bfe185c10a88170999115602e801100b2024c0f082070bba164ca62838f0c8618642b684548bff041c2059433114d11562ee8187008a155426b84cd003e11cc24584552dce0dac0348c4488ab115460e8853146a36045688445168a300c6568b27199a2d822c9c56d0c1e1844083804505ff155417f4207840e58aa275c0591082170c6ea44c9830e17742754381ac9a28cc627987521ae0e02103c01107ca531415686430c32017445887e7012601640f0856d07d610249bc822d114e0a44414882d038a358c3ad8395284e17ec413853d040e0db435584c9044a366c5f58b43182a1e145c892c71609081e2ee859700d2081c22acb43182a1e145c88c231495081e60e8207003e134c239845487cb01741f244bf84b2209a1b7c01f043d078639b8170830b2d0c5bc8bf717222a1c592405d98fa016402e8461030a1a4c348868d0ca6004404987e70596136c749836f0c32190ca6282ad036a08ac117968b03c205fc41392bb215212fc9f1859286df1a44349805908c2136c74982cb0d1a0044049856d2b6261cc85688d927b2580c17381b111620dc202ec6930d2201140c280593026024c329801100ba18641b788b10b2758a4c3a90d718ba2fb21b7c40917e1017600888b1030a4cac02c98130d1a42b4049962b00d21024164805d10860c3c18a82e3050a0e2a02ed5d52c9a546c02e418598fa01640c284650126004434687e70d66190ca6285ff0b1e0ab411581e111de22c495d859306da0754712896d146a59345bc8bcd17220dbc5af41d5855a1d440ea81af043923be20496aa83c310340f082908d67004445881850d6658aa46cc843081a0784bdc46b3ab62024c00887e700b2119422386930d2210245d38105046e0e542fd829524de07840ea83752735164e2ee90a901d64f8c00f836a830b1a4c3488045030a58aa2c6c34f003e40c2275d55309770dac0754185988e061222acff911010dbe72b8b04843308740c78290840f57bc51a8d811af22b444378cad1951061634880590ada115410c932b024213ac30a4145abaa593402eca3d1aee2752008c05d0ada004433e863b0c1e13940498059245634bc62081452f865b34223818524ba1a742a3889711665ca43be96990b2659320c2c1850089051602e80110cfa34bc02c922b0ada18ec62081850baa081c2238045028a1b3c25f80110cfa15b402e863b24ba01642ea8d2f028a22cc1e286cf0a7a024c9159699029a413430784e527e2151c034910f183a03bc428836b146a28ec6be8d811eba0dbc3db87692f9e0a4c4078c0f2ea1081e00896cd00b1061602387f111b223ba008c09300b2081c3598bf50022118402e856d178a12ec3db818524ba2cec36d82cb0a8e08cc0da819f2c6207147948f9b11f25a620c2c2070022) (ReplayFast.packedGroup 6 0x302c6038bf308b2222c73b9575260231fa0f6c22b109e28d46898d45147632543dc8c5b10de07b45fc4569b15a0db22a3c661263d13862ce805d1d520facb1592d90516012c36b81f31b963d02264c325184112be330859f01421c342578c3a83db213c51d8f5d247a28d46898d7d292e1dfc723880d03da091c15188cf12b64784263c935035512be2288900877b213c5198cef246e28d46898d45189e28ec64a8be515962dbc25785a11d2233748e04399858e0c346878314871f198446b8c37134262a47a986a7297a45221bcc32510ae28ec5198c95189e5dd49b543058902120c64c85a284870e6420f824306f100ae4298a351a2600ac314919283cf1b44a82405d8d221a4c02e80448127213c5198cef0b46168405084830902028c61d884f1476325410a87c30e15017602e8093060a004400188370dae1fc4348868d03ce47349648722860b0c1400886530d1a1a44349826900ba62b43f88093000620dc36b88a9115a131c4398b6f151e2acc5bb8b6516d65ec41de84730b42273c4e88d131a9227b4c52838e877b2ddc88c87dd16e21cec8948b66860b01740498011000620dc1de88ad11521b5c3f898ad0d1a194c6088bcf17262dec5b08b2707a20c841508305099211cc2d089d712ea238417982f5223e10940e28091168a056c39184bd06be218ca9f44c9906e004400187f111c50ef636b873d1599024e02e98ad0d1a33f4329805d00221a3404998ad00be132402e98ad0d1a33f4263805d315a1a34008809300be0ef432997b7083209a4118862b10e62a3c5b98b49109e28d45198a3d1a2633bc4f885790b42168c74686b10906028cac9423195c2300c5418b610462213a049c05d0eba017434698ad19fa024c42744c780ba004427043bd8d1a0174c568cfd00221a341de805d315a017c42780110ca61a3402e98ad077a017c46384c706e113aebe98bec89c362b4bd04371af4233f461a880304d20dc4b1c83d70026120c240884f146a28cc51e8d13189e27c46a2976f09c10dc65b78a8f15662dcc5bd97b1169230a451a8a3d06e2344c4f8848308fa4e24c3186af11ae13ec7bb44e1a6d6136e4398b60871f35145b78b7716f65ec4a06938930c61abc27d90f5071e1e4c8be44c9909e131e5198cef0b46024446c44af80262f945aa848309024daa1f2c5ed0042420a1dec05d315a231cb4c805d077a11ccc56868d0ca60f5e1b8884e877b1b5c41f87f10d221a348a590d91e810ece00897a0812701745198cef107e1fc4329809284330c94179405d80ba22b4aea868d05aa01744588219002201741ff82690ca60db4b7d80bd88320ecc54e8be717fa4db44278a35146628f46898cef13e215e42d185a10d6202f424181372b250ece4278a35147628cc51e8c9519de27c42d185a12ede58ac0a2c0911a2635144378c0318b603dc0e2814481ef300c07b8b6086db004475242198d1a0b5410c95d48413301c9b6820880bb0db4454805c871f18aca06986312420ea4476405dac56575434682d500220db41c7849900ba05c44018653077a0f5c427840905923a941348a35147628cc51e8d7d1a2635244a68cef13e235142d085a3246e5dbc1f2886f17ce2e345f9936d281a60ac95c83b287cb02441348c0b1726300c5f68bf9281a120c723821516c2210c2b4830f062a2c9c18b8345038a4e8c3328b0687af1a4c34886d50f9a136a1dec36d071e1a3402e8171077a57bc4298317183a163437743bd8022194c1b688031d4a0e3c24c8269146a28cc51e8d1319de27c42d085a3246e5dbc63883bd0c564e2435786b109f614642a7813718910ef602e80110ca63a9451a8d131a8a28cc67785a1147a27c4bb785a30122313c1348b451726300c46c81d516c10e3eaea868d00ba194c1eb884e87032da4a358bbc86e328cc67785a119f9017641f836d00ba07846f0436d918e0bfe00882c3831658aa156d2871cc509761508b26846328cc67785a3042a168207bccdd01ee316a115c86f182108664278a3319de194c41f87f501250856051975c83ab388cbae41858fa2334a0a2c8431f85024e2d0847311c50176348868d131d01667038bb0802300444578059298a004402e87d90c863a5202cc56d00ba051400887d9173e3fc4008805d008e0164321986c80b30514008805d0fb245ec45898ad008e016444780930ada184471481d530e63d5c2ca818502461a7416592e916ba0baa0eac05d315a011c2b681450c2238a402c821503aa170c2ca421580ba62b4049969883ab01640ea8011028a01743ec917b116262b42328447008e0854b268a35146635f462789c91daa60b20f9c047009620fcb9386d70e85075602e98ad008e15b40a286111c5216620a2c011116215b40a284c700b906164b0803b055a43c20a2c05d002231f40a294c5030717f487c4145914200440a2805903e61194349869100ba1f6404981d5030660b4a8493bf0efa06120c1c69300b2004402e81f3042a06240a281d511421194346809303c21f642b6821916ae1b6c2a381828433004402e869330d90856482986c83e701741de81f283070db41e2884f146a28f46c08d77030601a4099860b0ef65d64142877d0432387cb5f41f380ba07cc0a2868d0ca6024c2b6859900d20b0a0f9c0590ada621a0eac81f305905160088a9b00b904260e283171339))))) (q (q (q (ReplayFast.packedGroup 6 0x5dd462d9041146a344c6a28547039a326461b85a3126a0e3c3bf94972492074a154d4b7083d0a0e91e8d45101a202c98294b680ff0b1c03f420983be563a03fc0a900fd003e009800f0b4a2a5a0f9c921119202849e441ef8cba16820d4c013001e3a4454b40bd8efe37a43fb880d04de43d202ac4531ea500ae02e80110056000c0c5883725b21fd414388a9017a15bc02a86d703e659143bd872f10c61f3c28387b50b72184401a9216817b0174008802b00064b64145804b00aa07cc96483ca80ab0044161802b80ba00ac02a8fe5017a0ffc45387f12ba902f602a8c1500ba00ac7f280bd08125af205ec8a70fce231a02ac0bd03521fc4015805519fa2aecc5c884f00ba015405e81a9005633f410488731466313c51a8d7d0fe22aec0f780f505020a2c1e788410ade22c48bd804b16c22fe45c996bf064a0bd404889db0b72124c25b84b1043e383ca9c42099466313c51a8d491afa01743f8917b11622aec1e783b303de0044b1c880314d62a3c5598b7b2f622d945a48b71064a60ac95c8a1704121df48ed926d1ced0826023982c83df1b5c0f9881b2c8906a602e80bd0fe201540158b23108233f206cc6d1254d02f602a962a80bf2dbc5aa83d1170d015601598ad081201543f38abb05a9015620498ad0056011c02582d510822aec56f8289118e06a4c5696fb18e201742048011005662b402a82d51082231c55d82830096011c56f87b70ade0fac02f884f146a28ec5198d131eba3254627923d017a1b5406c8c0b2cf62d6c8e2801126da017418f91a114fa21042b780110e121c2c23989db28c602441048ba305ea14840a1847681b3213c51d8c95108215bc4378eed2c2211cc82d89db0b6a02c406d836101b2086c21f81a1072a32a205ec84f14763254850870908e6518c16f907480bf2d3c05b93131629015602e83eb315a2202015c0110b3a1384015805f315a5752015c4e1002201742fa80bd01ea0154bd081ef0fce22c48bd9639005649f443988b10fce45ec5a48b65185228d46899389088e21bc1068b74805716741348ae115062a845f68b7b16c22e4c19283d110a628d45198a3f1a26255c6278cef11c20bd42a3930301422af41eb865d124223cc015892911da0196032824283df004402e84e1017a5e8402a80f52c7207bc3f8917b164620b44e682a90da609a44278a35147628cc6898d49129a32546278cef246e49f431593890af221cc223806919ba2acc5a486ff08961bec2a3803b0efa00fc4458983072a0fb418b831f25d22cb21f6c88b072a2d24134888d07362d941f683ff190a5bbc5778b0f02f60abc7c5439b834210646da81bf20f10aa636987f10dba09a46088ae115062a845f68b7b16c2213c51d8a331eba32546278cef0a8e162c5c9823107fe197461b839b06e20aa4bba8a77071d0dc6194831f06562c9c5a289a5160d0aa632e8b6115422a0c57086d304d217f42cf809b0e1a393458381c5164e0aa44d2803b168a32a408883708bfb3a4438382f68737068437f86fd088e1df47a986a71c6245221b8c39d22f107be05e962a80ab138402e80bd0b3a0044134888d0bea07bc1cd88030fce22c48bd962b0ec20dc4b1c80550b2749f4b5d8f63109e28d4689938908b2115c3158579146633bc91b86610cba351451e89f1189e28ec64a8d4910e64ae45598b4930a2235c192807113720de6257980880ab2b845418aa117da2dec5b08b930cba198402a8378873707bc270805d017a03d400882690bea213c51a8d131a923514b1c962b0ec21fc48bd8b2310563c1477e824b24fa18acba293012d7618ac4278a3319de48dc51e89f11476325451a8d491afa60ac66e839b2cf215a6c158d652aea093443993d687370e6c95c986315663182125c59d109e28cc6779237146a58e46898d45147632544d78a3d18222b845f68bf91c3a2d8494491050a8e337446b89b9046212bc74884730902134426685ed003e2c9c1948cd883df0ecc05ec4e10022012c02e98ad081215a405e87e702e2229c414882b049609442c786fb20ce143c0f7458f8f5e1ea40828fca84a3012c84f860f020a419c336424bb15a22c440182690022213c51a8a3b146628f46898d49192a33bc4f88881306e33741288ad717ce5efc9b68c0b17e62e3422b845930c64ae446b90af137e059c1254251916209442c6c86f17250946c56888110de213c5198cef1476325466e9837146a344c6a28d7d081201743f3804708aa45ec40198ad04d22b845f68b6117f2151c46b8c37124226fc0f68b45045645244cc9139164d08ae4278a351afa2fe47238ae11a26351451e89f11ea615e422b80692a8e153c35b815b02ce05a44768b0713322c9c1ad906e83db391c3fb91de828b213c51a8d131a8a4c044768251049a39da05ec01109c262b4204856903da1b7413488810b1631c40a28c07171a62b4605801126da213c51a8d1315ae28cc67792371a8a28ec64a8f5d1a921b7402e840904d2337411587b72eea29dc1c780bc845762b4134917b16b6151c625839529ee0edc44584ef167e1e4c8f090ae828b2204115884f146633bc51d8c9519ba1ee48208eed2eea05122c5c419118d05164278a3319de48dc51a8d131a8a28ec64a8f5d247a0e3c0a285a283db0dd413490a1109e28d46898d491a8a220463888c7083207b456b97bf26da) (ReplayFast.packedGroup 6 0x866aba97c483ab004401380010056017441f97270fd21b5c02283cf0802231cbd08cfd06e61c8c61a81c506fa0b4c0f6821903aa214a10cca33189e086426d41ed96de29ac5598b7b2f622d245b88c29064a28d45198a3f1be2344c62788e103d90df660e88531466313ca0c82f32de10dce36b87e90e6e206c248826b8eea06541e54185a3c206147084243ac060df2115cbb117022ccc8ee8af4842f2eccb93405f909e28cc627805f17c907560ec84c880bf2e1c02f83bd064a075207ec2f50142234c0f9892901fa090a05ec843080e48d2013c001211a009c205822a804f00040138829105620b405e87ef18363104a138217306902f605e8000845700ac0224027804e00020cec31f045502f6015934280a301440224001abaa58ac000819d017a017445883fd1086229c184826b1102213c02e88a7038a1edc6ae436d909e28ec64a870b110109ae16683fd10864ddc7a2419d833a58aa0e9c18d15cd067616a8011000202f4752819d03a622c4a2941d38022000405e8ea5033a0fdc63881d304d630fc08281b91ca509ae315884f146a28ec5198a3d1a26352464a8c4f19de27c44378d4d0af222048e2800f03de4df45ad807b00e6024c18f85473012167c38487c323121e4c1d6888a83a718ac40190a1109e38f451a8a3b146635f46898d4919de15e4437945d111607bc5ad8bf30232151cc4f8d6508b20934857419d95422fb46058c0303a6278a05ec0010056017445883732c5602f41b6805d000222c441f802b1fb21fcc0ce83b7059209aa0cec05d07ee22c40158011076a1b44638886f16b62cfc022831f020e214c0478a351f5662ac689819d27110ed6638886f180e2fccaba8b3e817b017400088b1005602f41b9c7550fe601141b9962a86f32ea47358bf886e720fc166807103ca3ffa05ec36d179e000405e83732c5507ce47888ed11a207cc050926486e70174458883f00563f641db82c90fe609ae0388044817b02f4b15424599a60b741ce934a8457214c51a8d1323c228f44f891772e8215da05ecbed16c200445a2831f10a628cc6778547146a344c8f08c4f14763d746be805d116220fc01583f71fb21edc3f98045020e1b6405e808f0c323eacc558577033b111c168819c811f184404786131fc620cc7568507033b330c1c940bd968a2d846088c0b15422a0c5708bf908d257dc56280bd014261fa000d5d5000258aa06cc40f00fd00060008843002200ac02e9379080e0b343db88c7102a1f7c3f28045020e01c41c98e37077e125c0c78195033a01fc6608f450bda3a9418b834310a6008451a8a3b2106344c64a97732d0e551c2bb845706e50006b15800105a901c6083840b0719000650a8ee501b25bec0b8836d016a01c4b7d888d064a214c51a8a33147a344c67789f1001e0004638862b2712151c9be886f17fa07bc1928df100d2214c51a8d131a8a28cc6278a3b192a285c59f82c3064a1b7461b88fd11ae05bc51087d32eea23440508a7705ee11740e584ef164206fc45140019816300c000822a83ab07341794001864a214c5198cef17da151c0f78ae1001e28d46898d45147e238451e8d7714763254507837500ba17d4bf08c3712a6264c1bc83cf000239842bc8dc12292110ca4886d505a209143b381d5168a5bbc4d28b26848b09ac122841e80030c944298a351a2628fc4709303146633bc0f7854714763254bf08c37121a35146279367190a0004bba81d500f90de63f288a70daa20ac2c786fb088e3d4c30c914904824942115c02b00ba0114083840b05a21b541c9838d011e063c0988cc080e302d40388a14816b5cf45c94071910217d41928853146633bc00780b5064a214c51a8d131a8a28fc4708a3d13e228cc6778c4f147632546a48cdd18e218ac9c48df110de2b5c5f98a17220a4ae422b923100e207b698183b480e30c944298a351a26352431592b9220a2b5c6f88a3319de151c6278a3b192a28f41ec91b3215e264c0388378816b0c944298a3319de003c51a8d131a8a28fc4708a3b192a35f444083752df601745708bed18162fe40f785471c8e5f8461b892103da05145a280b50fca08ac1e79303083e458412387891ced08ae02489bb18162b844538455105608ac30c91490c22183c120810521d502d6164802b00ba0114083840b071a0e4c84d83bf031e065441580b5114e1edc40c8ebb2ee60dbc59340d9ac560b5400888c706da20fc02e87df114e102c1e78ee50056213c0d48a35146628fc6898c4f11c2351406c8ad717ce4db46058b8d16b652d42bc8a1726062cfc1da8bf30e5a53d41f643b59a92344c88292b911aa244417a8c85014201f206cc58d0022213c5198c4f06da20fc02e87df114e102c1e7802b076a1cb4a7a80d910de0f5a1f6c6d100224cfa1ebc1c50da22d84a07933f16890ed641f805d0fbe229c2058375005631c4437884f146a344c6a28a3f11c228cc6778c4f1afa0f3c5708b6117f2011419285471c8e145c98183d71ea652343708dc1049e452446a8c3712f6369c20f82d707690f5e22b8ba90db2531a0e9c86f03a62d8216fc5a301225ee20eac853146633bc0f78547146a344c6a28a3f11c2313c51d8c951b0247842fe81d505e24d6c8bc41d59a2635140ea870c83df120c0f742c3839a0f6417941d3909e28ec7ae87b9247a28cc6778c9519ba)) (q (ReplayFast.packedGroup 6 0x2aec3db8f05083204d44278a35147628cc6be8d811eba325462796392f422f1c0098473280634dc33b84e50122053430886190ca20444098812f214a05ccbca8873247a2a0c5f68b6117f22d1418f926522ee11fa0b9c84f146a35f45b78b7716e22dec2b4964e81cf210400885f32e450296420856f0156017c24989da80b3019c007805d005600042b78841008a49740ea815313b611cc249805f2c72593451d8c951d0e0044000856f00ba00ac4208045001e07540a786110c2e1394328811124ba019c0a989db0926017ca8d83b32c9a58e424c861908e60e7c40180e7014a0162073c001108201742b7802b008a003c0ea815324ba019c4ed849300be5934c3a8a3f11c20f3c2b7869d10e63a0a052ca3d1aee5a2451a8d4930ea27c45b78a8f15662d945b88b7b19fe488c7fc92b90a4a09dcc284067801e017401580010ade2104022925d00225c9c3f486d7042e0f3c20081530292053c1cf91970b72185c30885f309ca1944097869d06fa039c0e2935080cb430c115405f81564bf202ccfa716e5003e007962a804f5bec850884f146a28ec6be8f5d00b2606c405886f2f31003e02e802b00020114083856f213500060139699004e00043b0801100ba17d400787ef02064e0c02f83fd118e0b3c9c38065193e20bc60d80a50efa33f403388732f622d946a58db480cf2ef45708a8315422fb45c98c0316f62fe40338b44814b139c3f780490ef62b3c0c796e30485019e4278a3319de28ec64a8a351b02344c6be8a3d06620e5c0c2406589ce1b5c65a90b30f65017e0138cfd00ba0004013800f00be1fbc08188b1270610c421680a501ea0f3c273801100ce0194369877b031e065410e8a4921fa214cb1c86ff146a28cc2238d13189e5f4c9c4904280cb00440008027001e017402f8419014a040c9c1842d086222c4033884f146a344c0b9887300c905ce008805a80cf017407a87ef02064e0c1e784e70a2e1d8400885f5177a300c5b096ef164e019c5fc86d30ef6063c0ca821c80cf2fb45b08c031822213c5198cef0a8e313c51d8c951eba28d46898d7d147e28f45bd8aa115062b8488281450462235c61b89b9095e3a4417d84810e0e019a081c82b193d029602e8001004e003c02f84e70fde0124008883f2e4e1b5c80888b1079e4b0c3bd962d085a10a4219818f032a03fc01d87230e564a8cac7819b301e11cc2f480250172604442980ef146a28ec5198d13135e313cac18f731b523214c3a405fa5da4e0c414882b1ef2231a007c011004e0004015805d00be003c4218217014a0ff445888a70f6e33f4bd080f52c72040cbe9862b10e601144278a351a2605cc5778dff165a373c1a086ec82e70d2c0548db882072fb45bd80451822213c51a8a3b1a2636040818b4523c23d7409a8aa115062b8436986dd02e618a41678ff3160e5d2c19b807919363af42238245073a0684840916a82e72d1464a97751eba2a8454186dd1ea6468490491090a9611f46d741039b9e0d0403f86ec814b017400081ed001f009c67e802b001e5bd40088001004e017c00781ef00ba00ac05297a12c7249f4439862b11621b4c05280f5083200445478ab3169201145bb884f026a28d451d8a331ea6344c64a8c4f088e507c034819d0f6e41f4453882d0df6273495996ef020605cc58781591d560244c3f8b2c833b18ac7a98447151e29ac36e9775033a2cb437f81bf303d07be02e802b0da6029407a80112f4258e436e8b61008a5e8c458824b105a0dc40f787b7139a0dca0f7cbed109e28cc67781ef189e28ec64a8b6115062b84bba821923a50dceb1c884f1466313c5b085fd0122026c583817731660562125c05d01ea58e45f6884f146633bc0f78c4f147632545b08a8315c21b4c36e88a70f6e5dd410c91d3063e0dc45a288330d390866608884f14763254bba8bed146633bc0f78f5d16c22dec5508a8315c20f8c53b838f04610296b7a9726801f000402f8011004e01742fa8cfd2f42029407a963904322fb45c98b7b16c20c94007421990e61b4c5b797b116ca2d241928c29146a28ec6898d49129a4e2422386fb041a1bfc3be839a814b000402f86d30fd2231c39680a480bf009c00080110056017402f8843042e08641fe88b1114e1edc4278a352c725e84689841901ea0194439884f147632540228bf91a1638743858473038a0fec1678ff307c901960328b6e84330174000805f03db210c9ed81d5a6a6229a02fc011004e00043b0802b111a17d40ea805f2f46009c67e81d5002200042fa888d00561d84013805f1162213c51a8d1307661064bdb806510e60044013884f146a344cb1c97b700ca28cc67781ef1a8a28ec64a8f5d1afa28fc51e81a900ba03d400087610bea2b846088b6117f2151c88281450462235c61b89b9095e3a4424080670f6e229c4158efd1e0a092a033c0670f1e0ddc37141458f865f52032cb7b2f6215e45b8884f146a35246be974516ee04642b4405f99fa58e4bd0805f186a5e840a2800f064a136a007c853146a28cc51f8d1312ae313c67788e11a8a136c00781ef0a8e0f447f6984326060bd40e68c370142249c032918880bf017c5aa414596de29ac5478ab316f65ec45a4804516e20c9461481351be228d45198a3d1ea6352467789f108b24ae40f7821903da0f6461b892118be0514a0693370b25) (q (ReplayFast.packedGroup 6 0x15bc000867d13b60b142da402bac56000433e805922f60a3414487b7081a210c01588b3115e011c16683011e8a0c541c98399072a0c5c04880f32c6a5754008805d21e6004481f826910a64cb451a8a33147e344c67788e11a8a577ca2e85a326ae21bc56b886902762af202ecbbd15c22f3c5418c03172630445a28b2710a628ec5198a3f1f4e325467788e126ae120c240870b0b462ae4ac64059abaa58ac16a8a150022000435288af116600ac752805d112e19f43db80590daa029460e8853146628d46898d45189e09a4033945d10de2b5c5c68b3f1c461c4c0398abd18850296b3d81b92ed9019e000867d0bea1a9445788b3002200ac02e87b7112e3a9402c86d504d222345708a831542300c5c99611109e3e9c5178a3b1466120cb3d8c95189e33bc5a2870b1c4652bc1824059835228544278a351a2635145198cef189e28ec64a8f5d1a9235f4850805900ce4fd41ca888b10de18d43198ad7180e2fcc5c694b517fa516cbba8cdd3122002a033c2c9183a21bc56b8bf3171a2cfc73b86e1074e5a746694059909e28d46898d45146633bc6278a3b192a35f45708c0b18062e4c6088bf9092a342c7058cdd064a391c07b805880bb0b54033805d014a2842033c409000219f4453882d105622bc03382850716063405a942704ca1ec4283860e816b20a402b406788120004459804b00ce08dc0dc8294814b01740088001115e22cc0158ea52142213c51a8a331a26313c6a2970304d239dc0d08067038a21bc56b94b517fa3fe410a82f680cf1024000867d114e20a4023804b2be9017600880010d4a22bc459802b1d4a102433e88a7105620a45708a8318162d846018b9318225844b32884f064a41043dc8a35147628cc7d38d7d192a313c677848301ee01743a582510c325ba4692844707990176605832515422b845fc84951c8e01662a69285137500ae000867d07d658aa000c01100ba00ac0008003031620dc02c97270fd21b5c1e788ad014a446405a82171f6a019c2b78f8f0b72174c61a80db00b621cc5b78d411659036e5de8bed1a562dea05ac0110006122c06d406780220004456818b186a000405288370022000c39780590fd244640c5805d2e4e02d424886d70e4605340c68dd7095621ac18b8447115a0f3c454806714f22ba45d28f89070215dc4e08c4f19fa21ccc3a8c851691019e00080a5106e0044001872f00b21fa40c5805d2e4e1b5c391802b029a06346eb8447032a1dd4959819718f6549c30088ad0822052495e81c5079e22a41e2813300d205c40338f890afa016a0b8c3cf18222d845938b4505423a3c4ec414d8022000400180590fd2029441b86d70e5e3c0a033c9c1189e21cc03340a5800220dc02e8011000601643f488ad0dae5c9c454818b0056059495e8fb5014a15bc30885b902e2218c39140a5802200040c5802b00ba000c02c9727106e1fa445688a902ca104495e83cf0dae053439d8723038a05c4b24861109ca20cc0ec8195031a1dd43be87b5006a0994762818b00065e5461a8cab1f1232ac4258a1b062e02945278db4814b258c4b78067014a3f020b8c7cf1cbd059636b9727042e103c27390112c5a2a420a6c011000220dc02e800300b21fa4456818b2e4e0f3c36b88a9005602d47da8411092205241e587210e7a218c4328197004a03bc0c683811fea59c455f97b70c56212a073d1d7149d037693b940e81b7004400186d10e5e20dc8928502816b20dc008818b000622b458f40a599ea0bca033cb49281e2cb202cc2ff00030004b4c802b02ca000460480012ba5009e5018eba801f283c3b3400180ba003c00080270ade327cb1580278022003c00088410ade00ac02e8027017a101c9bc92710fca14cc29b852d118e183c30b89db0b6a186408280ad0ca217cc28780592fe200ac05e80111d4a019c8e2886f21122c02033cb0721122d1202cd3790f6e0b3433b836d038a25fa013c00100b2003c846800f00920004420856f00ba0044052806707ee2aec3db87e528c6009a033c00100ba15bc42080a5001e0124008946300ce1edc3f2802680cf000402e856f108202942da89db001e012403380b101a6037406d8abb1fb20f3c0b882d1106a064c0cc822105d2111437b40a580ce00440078517000221042b7802b00ba223423985370a5e14a455d8fd90c1e185c1e783f7100605c47d58105070e0dfc32884ef0a26209c14982bd106a064c60f95ed10a628d451d8a3f110235f46c08c9511c202d47d398370e1a1094c21930904ee31c40b0803f186e287c3e9886f15062fe45a294cf18bd019e000856f001e123c3f995ba80b3210486a401385920b9a007c00100560114007925d00ce004c05789db08e6103c4758aba80270174000800f005615bc420804524ba019c00980a500b2100455d80f50766039ca018d370ed20534308885f0c32213c51a8d131b02623c4398b0720fe2d140d080791f0e1c0a073c00100ba00ac2b78841008a003c008925d00ce004c02c840115761edc05283b30da611cc7c7884f146a344c0738fa72e69039ebd8988e80b3003c00986d300ce017401580010ade2104022925d03aa0f3c0a9814f13b618442498f8f0c32017c1d9964d146a28fc68988e130ea3a0c6ff87ba8027000400780110ade017477e802b1082011492e806700b2100445880a501ce) (ReplayFast.packedGroup 6 0x5914039877d1bf62dc2033c0010cfa15bc61e9727079e1b5c3f4883f116600445b08b93177a2dec5d48325109e28d45198a3f1afa313c47094191caa07140488d7f0d86184495e96450efa37ec5fc958f00e62c9c88f8b4480bb003c00088b30022486433e9727079e1a9402e96f100220004352800f116622bc90c867d2e4e0f3c02e80671ec501c6399928e80cf36a419280010cfa5c9c1e786d70fd220fc3528853147628cc51f8f5d189e33bc470807105e6321405181c510e648dcc2183cb03ce3d948ed872308e612442d0873f294203cc587405d8dae1fa441f8b61179e2e4c5de8ae115422dec1928853146a28ec5198a3f1a263d746278cef11c2395ca0c8e552606071405183cb0e4611cc24885a10e7e2c9c079919f0a364a3202cceaf05d1003e00795d4805706f4660400f801e00ac02e80db2c5600044578c0700222edc03388410ade22cc33e8107008a036402c8b5b296a14dc297848910a22aecbe58ba3146a28cc1e786c31afa313c2dc8f9701222fccc3f885f167d03de42080010cfa4c1cb9140d9800219f40a6405d80ba58aa052c049000219f441f8b1f058e06e46588242811f01145968aef01b22d2202ec0011166003c33e805d011e036c5fe884f147632540528317296a3d1470a9378814b00445db8bc9000222bc603884f147e23845198cef189e28ec64a8a351b0222cc5c68ad714fa145c33e86a5111a17d405290a10f161e4c3c88883272622146f8936f022605c447888ed16b6267c4f0937901ee1edcbba845c822701a45c686a322ba044c5808b3f10d20d6c164944a814b2f244278a3b192a3d7402480010cfa02945ad8843080e4de416687b70e163a2c0e28b212e723d12052c011176e213c51f88e1146633bc6278a3b192a3d7451a8d491a262b5c54e8a7d0a2e4be40b986350c66221c0b880a5240217f41ed80a105e24fb20b9d2f915ae29f444583ab075205c4982844d1022106c8e9417195ae2a7453e88ed215e028c94240f79bea3ccc0a08672811f01743f980010cfa4de445988af0022003c06d8bb714fa2a7456b8c0716b62f245c694b5185228d468987f3000219f441f88a7079e28fc47093031466313c6a485170d4a1b64038809b0142023c3c88633089a37c49e69110811f30a451f88e1240228cc6278c5f125a023a06dc86f001d023ec2180710146026ca5b816d084901c69968d4f05f1017600088af005619f403887fb008a102c083805d114d01c6015800f008a000433e840b0db220fc45387b7020e22cc45780711b1e1c442bf9819011e2a7c850955d10de301c5c68ce9164101c600790f30022003c00088af116600ac022840b020e40fc33e86d9107e229c3db886f16b62e34a5a8c29146a28ec6be8d131a923d7403880f7011e1cc439986190d8e2e8c7dd84c502b2126cc034071800222cc5c688af180e2b5c53e90a117e633a4a2d9293260a01c430c96e9279a1b9c1648b3e80e3041c00088b30cfa6064308883300e20e5454f888b0dc60b4c31a955e80bb3f2c415863d0c21003e01580010cfa22bc459800f01b621040338213008a58ac000867d1082084c02e814da6f214cc29b96172f95017602e847300b1036e605887d1822302c60187b90022213c51d8c950e1607145c98f5d146633bc6278a351a262f3c5de8fa7090259945508a8315c2000433e86a50bea036c5b08843080e4de41668f450ff60c2418a852d073202cc5a2834f0bc6035c79386cf0f06316206dc70b0902120cbf0830526ce0f6c448400f801e58aa05ac83f000219f445383cf2b122dec0088209164e0cec4288a3f11c2447cac68b45072a0b1c65881b920ba090a007c02b001e02d40338107008a123c02c400f8002302c4598b93115e19f42039379059a1edc3f98045020e1b9c36c951507265ba45838227011e184c4c890a109b2003c51a40b5802200045de88af1822302c5508a8315c222cc5c9802b0d4a17d45b0832510a628d451d8d7d1b02283c7ae80db0f6e227c3f980450db2041c05a80f721421eb45fc962f2526111c29e814d168a0b247848393287a089cc1d84d90ecd05368ae863881ef000433e883f115e023c79e857f0c2d02d60088001177a22cc45780f7214202d479340f7800219f402281070db246a404740db802200045de8bcf11662e4c5b0832510a628fc4708a33189e28d46898d7d107e22bc6088c0b15422b84015867d0d4a229c1e7840b2606011428b82f505e6321405181c501e62c9ca65958f01b503ce15081c723a2109206dcba91c162fe205ac7330e7e42845fc8dfb17510296bba945b1016222c982863519ba4d9c1ed81f2805700acaea4067908215bc000867d0c22081c101402bac56019c206802b000219f48bd828d05121edc96c88af06023d141ca8317014a514c00088af002200ac033867d081a4b648bd87b705120c041ca828d1e8a0c5c42080a5060622cc4378bb7171a2c044288a3b1eba3e1459f954d2fe22c848508e8a814b000418188410ade19f40088bbd181630445838c0310a228d47d38d7d08e616d42e48ba91c162fe4bf88c9b1689019e033962a80e71b447c740678056000445980470cfa10241f58abb0f6e0164239806716b62e346818bfc80cf000445788b30cfa0fac023802b00b211cc437805d98162d846018b931822327461440599082)))) (q (q (ReplayFast.packedGroup 6 0x11cc5ef8f2f271240ec35b4245ad3e406c3349086805300040144231840606a40698361003e01240bb8da30102125c11842079166081a118c06902a6090c0aa87530e961d4404882150462133c29e8eff0a165eacbdb8245109e28d45198d1319de085c5d6938d175d085e10b8578848b2eec5ee8bcd271a3c4c80e423182a656fc0488447078e3764bd58245072a0edc118424585960e34bd08dc1045508562ac84cf1bb21b3a101c1a901a60d8400f8203009202ac0bb8a49090e3622101c0d306c2007c122821504960114244820284970abc0d88ae6848b034c1b0801f010a06c45248dc5008a080c2449082848754b4265803a84330edcbd440d381a6429410c800106c2089c2e885dd0bc6179c0488395076e22c4118c22f146a28cc6a48cef04622f3c5f6938d17bd08c67979744845f213c115cbdd10e2305210cc36101a617442f185e7012206c417683b70431089e3a58a48843331bcb4f884f146633bc858803083a70d8415d875103a62b8a10bcf2f0c362f7a10ac361003e368c26a84d302f61424a96959d007508261b0801f0412084e0e98222841310dc8524207ad3e3a4480d4203817207be0d881d7044107b621c92e883530d8400f819d8e7e46320cbc6d10e621bea0c2c0870596240c01b943d2d0905ce5c48b7c82e31d1c2ed947682cb021c1af85df297e03c20a6c3210396329c75d4113938e344c4d789eb094e4d3435b410381fa4ca400140fd86a20d8c9d383b1230a2e541ae8b4716c62efc1b38b0916fa0e5c5568bd1168e2d8c5ca8b09177e20ec1d88b7d072e37bc4af8c4f1faa02446bf8f0a81ef2efc5e88dd3107650ac43585b129a503d6352859d17c219a430f8f1e81e72d1c3668b0912de262c82a40db8ee61dd4b478cc281b3066c3bd40bd9e8e1a5434b80450fe22a9a05ac7ef0fd2124a052c6d114fd023e09c813705e9019e3748811229e091c467405d8002581a008cbbf302a2fea007cc291a0e4eda000c0011156003c008805d211a5a6202ec011182a5af490c800e8023003c00088af00ba4234bca800f00ba423400088b300ce3d8c007805d00ce21cc00840738aa64252008c00f00ba4234000867d115e22cc033807301ea213c51a8a3f1afa36044708011165a0cc40474011802242345b480011166012c024867d0fde040c9c184112e22139c45780bd1eca03fc5b886e3105e3e5c0d0860f0c2e2d9c71491ed2d9e08ba047c00f0022000402e80671166012c84680490cfa1fbc081938308220f3c2738b2d074e0b6416d956d2b1a107cb2781a100d2056c5878293069e089410e801f060e549cab9956a80e7012c8468049000219f43f78103270610441e786d702ca082496196e9109e029451f88e110e62c3c76c8b2c80cf0004459804b211a012433e81032706104427388af1726019c03980f70d865f2a039d08d000219f445788b300960124081938308222e4c03380f500e600044598b9300964234024867d0fde040c9c184112e22139c4578331168a02f404740738022000445788b300964234024867d02064e0c2088b9300ce300c4278a3f11c228ec64a8a351b022f3c07a8b7b177a0f3c0398b45016a02f684680010fde0b3c27380490da6306c9618ce70df25ba412140b5800219f4846971109ce1fbc02488af011f03fc4178fb080e70e5c6f782d9223e533458381a1164e0a4c1a78225043a007c0e28d971751019e84687ef0096000433e80b502c9017600088af001e01740339795001e0174039800100ce22cc0478c3480e7000433e80db017a3ea4039408f800219f4007805d00ce004404788730022000433e8067011e036c05e8c03179e01144278a3b146628fc64a8cef11c20004ac487b7081e2a8457088430e1603641e98299039253345938b450686371a06cc0012b121edc207813510861a9444685f519ba1c2ca5781c505bd023e06d80bd10860bbc5b48b7b16d62dcc02280d92b121edc0798331067a023a079c84f147632547ae8a3f11c228cc6778a351a26011409a8ab3151e29ac9818cdd05061e4444282a881b71fc48bd40d9909e28cc6778a3b192a2acc547888d079e229c3db87f1008a04d466e870b04ea10f205ed727081a085a033d8ad0179017600088af001e486402e979524325fcc00088b3243230d42fa8011000222cc90c806700e6024406c88730022000445992190bea019c039809101b2016c1928b7310a228cc62783250ade000433e93fb01220bd417b83cf038a072c55d8b0f0fe21dbc3b88045261602ac57794a72e920b2c59640d9864a392c5bd4073908200046bf89db0b92124a033c6a5111a019cb788f6310e60c944298a3319de313c51d8c950d4a22345358a8f15662dac5b98cdd00e60bcc17a91d3039a028c24094af0b4101ce5b9832510a628ec64a8b6b146633bc5598a6b151e3374352888d07b60f64a5785a32eba1682033cb6118062f3c5c98bbd15c22a0c5508b7b109e0f441928a35147628cc51f8d1312ae3d7464a8c4f19de2384981941905ea073405180a1157a1684a57919f29425dd407e84fd09fe349202ec00f000222bc90c9795001e486402e80672de20004459921900ce3d8c03388730022000433e856f187a019c02d83252e4e0f3c36b883f11662d9c6148a35146635f462782f5012235fc2e686c315de1844a5392bd165a) (ReplayFast.packedGroup 6 0x1b5c3eb85ee87c70f8c5e744af908637ca253c5c9091a16f224ac48d210509de13b8bbe890f0b1ca4a4485873615da1d8c3b100022e6c4388ba882ab21142d981550fb90ec65d58b3116fe15cc3528af31c1a0ec45cd861b0cb24b420a4c35f058e3bcc09e814915a511fe84c8bde88ef06fc37c802109ad11c641697f888d320f46d244558e3a213a229c83d06a24162222c8b117b5110e563800115c9078e32f865516c600045a941c9969a1c145768b550a962c3485181c9087a455430c861b088e50ac5a741c995da2d3400b81eb16aa2d642a58aaf14d22a344d989af135a248c4a888e113de28ec5138e9716be110c4568b4b0542428c0b48e9d244a4d8c408843d03c6539c0e491b50f82539408d8c60888721dc5b1423f847e42ea21ec2a10a96005c0b486b713da27bc4a589ad1eba3a74252870726c110de7568e7c886b15ac41d85df02ca3bdcac8944d0a1e1932218c5d7248510a64f689d11d19104601a864c87af0f5c4548411183221e41da8b7a88230f5c454840d90da0ed4c0543e387c62c1a1ebc8a907ae4e9a1f1cb9307c62d821cfc39f17de2e545b18c1917a22c245be90a328150fee2b68cb287f322a49d343eda1ce30621f2cbc3179e187c5e043e39e7630621ebc56d0596576a1e9c86d17c10f36165856b2bb50ef682483b583164e9a1d9c3910716053c9a3439fa30a431cb96439da13a2f021cdcba908ae2fe21cccb5307ba2e12003c1b922a61e7c003438f972618945c040bf817e032a1c3c74f1a210e0696e82c486ff0124058437d9da2581a1bbc1db12fd0dce94d8e9f07190dc6a1e84612b210db62e2856b06da1654b5b859686db17142b582d52af50d864368b92860f2e545a3947d18310c0e1cb91671c310af615e82c485ff466ca9042fbae6200ea16fcb6f16ce3ae45bb42d5811200dc23542c58b8a15ac41d92591ae90af605882af80920554249952084a315acabd422f972a486c60c82510bbe2fec7de878b045e4f942c882958ada4e52117cc1917f60a541288499140e3ef41178d6503420aa44398b7d274e5314a818ed10db6348441d81c52c810aa62b693a6852b258c5fd836716520d945ca81a706a62d8c144c033074e3062117c2510bbe2fec914932918262ca41178c188257177c07880ed0b3604ac969425184a236ec60b42858f1a52ea128c9c5177e1264008825117de15dc13bc62b1831094645a849900222fec7de96ae8497274479a4245815a589a121c8b7172908fe4d48cef275508c62cb84d7105e15ac40b9417255108be0d3878b250508ae2b985df253e374a10ac50b105e47aa104c6212cfd080e40587090a86152c220848483a73cbc5ef8bed0c362ef20ddc6812a7506764388c10822f1b5c069c73d122502de78a8d5680b7007c1b081d92885014e1b0801f033a034c1b0805300d241bc0ad81170bba179c2e885e300b600a4a1197b70456213c51e89f1016e2ef45e78bdf0c36354205bcf2f0d6219a44388d3f212d016e02980690411014e0dd81170bba179c2e885e300b6074c806969f18de213c0298a35147628cc6898c9514ae33bc2bc8e050c561aa460c97d1006219c46ca405b822e17742f185e700025edc02d8c15177a213c69c821680b75edc101884f146a344c10b80b700b5080e4388bdc8377045c10184b508e606c42f385d10bba178c1b0801f044207140dd80012d3e213c7fb80528407007c08b85d10bba178c2f382030426080c14982bb03760004806969f18de213c0298a35147637046898f5d088e15e42688e050c5614f4be8880e84270d8400f8212840700a40ddd7b7045e213c51a82311a26085c880411781a60d8400f820102ee080c10a80d32a7606ec00f836101a603b40428069022e374411f800111ba00a412182b50076154426b84470511090e0dd80d3003e37441b080ed010a000446e8029042506ee08b801f0e7e122c26a8551007606ec15a8ae6847f034c1008177003e08fc8c884352c3908fe069820102b6007c1b080ed010a01a46e8824b2f6e08bc4278a35146608c46898cef042e2eb45d7859f275108be5dd8bdd179a31cc10b8655259d0856069820102b6007c1b080ed010a01a46e88653042a43dc39f875300525edc1178231946a28f468989f1042e1ac47978bbc842b034c1008177003e0d8410142078d36000435040d381a60d8416584292a1506a634a8f46822f0d84040817b1b45034e10380ab01a60d8400f81a9059606c408b80450912133c2a8952d05c906a61b081a9019a3ff2101c0450362045a0d4c2070cde080c3a583c72b9a11c43a981a9015a02ac3a880d306c2007c6d18081048600e416581b1022e011411888bd0d020852118c8410d2a518caa7853b24e620bc11f87b7033e130caea420784061d4c1b0823101520b1c128827700d202040668245050a081c22388b3051340346e0969e850b154c2ac804507f2090a103c01f01a6080c12287530122133c2398206848b08c40d482030ea600a40488361048a210c1fe8dc684ef08c416382510352080c3a9802901a602441b0801f1b46056c0c0824a84a3034c1b080852982165c755850f30e508c6118848702ee02e2118c2310171092ebdb824b175a2eec5d78c4d2719092ebdb824b17ba2f3463986551e1e4e32125d4fb109e28f44f88a3319de28d46898e91271a)) (q (ReplayFast.packedGroup 6 0x17b2265c31b0995113e21d844f18bd132e76f8cf11901131641787750a661de2201c7eb203d0486090883b0592012c11d838b051e3b441dcc82f0ade053e3ba877b0a0e13a2090c2c902420b94173818f07720e42090c12105920d1c11e883b07160e44364814f24d6011434a87ef10ce16e42de882f0a5e1dea1dcc83b011615ac34e412190760b2483983b706b2063c173838b070a0e441f883f3008a0484045926b021615ac2e285bb0cee1312171cd651b1a4b8214dc3a7267908be2d085a50caa42720b9c82f287a0b8c2ca81158a1e165a07bc403269d03862ef835f010a03b2033cbbf0bbe22e445b836517de304c2d8886b1a5a142c5e88bbf0bbe2eac602847d0832152c5728a85105620f45b18173144e03dc7fd86190c6218bc08a8c0d0b2251342ca8447168e020c25089ab135235f466580e117f61e2c0a2806681c3164423380e082e720ac2ef8c0508fa152c4d689d1140e12849d4907b088e2f846068c2b0b222d1ca62829b045d0456352861921ce164475686e917f503de5df836501762eac6028a4f144e27b420c854b10062a8c7fd8c0d01ee05cc5e892f71d721adc5f086530cc219740ad811517f61b4c4398b7d023a0ee426587a7280104563c5888b1c4e0454c534173907615ac76890b081ef30145d58a271ff630345df836510061c0c2ce81731a5a1edc3ac93a701ee534c8094703804a30145d58a271ff630342ef836513da152c4018bd125ee3ae435b8be10ca6056c0788f0101065a14439811d0072614cb509455256640f402383f5100105ce5d5854b10763064405878b17f61c0c5df856b10e605ca381c5730def000c9ca46efa6c62e522bfc2a11f8a1df42bf46ed8c362f82374cc0508fa111c25089ab135235f4677983127522f82373c8ab274d1b2e59b887116891b261c8838b029e1052362cb83170e2e3c5bf8f4b17151b0e7768bd886f737fc68989eb25a20dea359cb4115d62ce45978f7b16611aae32180028d5316442ca8461221e53dc1c646a180064e9a34dc1e930f9199611e8c768a07067c1c581c50a051826aa8804714d91586417847b88ca11ea2a8c1af0aa25d22099d3b10166051c0994155adfe1a04ae581552dfd157e9e9954a8abb1bf437d81c108ce00ea2abc0870c8e1652052c2cb014914b636887310c121f7202dc6d70a0e4c7402d452784c61ed2280c8ad274d12ce0009647000242c2255cbaf10e22ef2254c82d05c90e161fa838a806b00dc01a83c3010256dc3da42bb85960bec28885131a2e141c1aa8385076e07640d886d905d23e6c0cf82bb0f5a1dac254882b0e461cfc011931485771ce415d821c895331ecb8f93a6870b0b2c1aa950a85f70d54877952d05f5077645993a680b71da4390401183ba2fbc3498b63182e3064460805b0efa1e7c4b087a3070a20ac4168845002212a451a8853065659f40298b0889531ce415d85011832344c6a4887117c212ac5df82770af2222c03490b1072a3aac0828391168e063c57384a889572f4439c82bb0a021a4c5b194c5120a2c24195809b10a628cc62784b30a4e165425582f7038a14b2293c087025a1b3443983cf146e2df2259d5dd0d9a21cc1e7855680232fec60b884f146a35f4689887117c20044a6286e1088e1b2a1c2c7390709004600895fa80b71ce415d850103ba1a4c5b187d70dae305c41384b30e4211cc294856100b6465c5848bd10656026c99644b383ba12cc0e282bb0fae1ce4413869316c61b5c60b88450ee62f4429391bf00b62c24195809b196d155e8a08b7c89670aec3eb8739104e140436b852d0a5215843ba84b3031e087a280c7d70dae1e8441385010ee5077639c87d70d4207743d0855d104d077639c81dd070b076433641dd8d262d8c60b88bb172a0c9460c87390fae1b5c41581dd0d8a1afc364881d0aae157c3b98853146a344c1c28b9f2e550e165f093e1041a16445df80112955077641586a118321ce43eb88270f461a6c4398b7d03ba0e149d341dd9832305c35087d70e72209c45d8b950d262d8c192882b108a1e8c4298a3510e62df434d8d810dae1aa402281dd0a5a08ec3af931d18c612445a38665074e4192354c7a310561a6cbcd93a68d43207c60c87d70dae3a64858469badd24e9a349c84703be1ce43364691834e0c6c75e8d0d1c111a365e884a918f25d1a33ecbbf0c4a2f8233bcd5309ce1a2c2b7860f024a1fac36b901113e62b3cbe6467389164362338c4f71f8919b636b925a833b06745ed466586de268a32cc253057d04f61a2813c8c7317548d34617901620342a08da72b724cbc61b460ba98a61ca143c001050e59143bd87a5263918065708b071876025c1ed82f48bff5314c4b45f3929a26bc74e8d8b0945062668686e0821f043c0c481328bdb012c20a459395fe2ffc5f28e711741163e2bc8bae8b1b43dc792458b8c3644a22bfcefb240e45522becf5f1e6515a612f82c08aa3094c10f453b8c36451a296c7392795148632a8f1e8a3720e439a914a8a1705c4515450992de262c2124503879e503a27fc08302fa03a2217ce21156e10bc21344e187ba0bd444a80910ca6340c23985bc89b711f49918d9889b321ac3a788c2899315ac76844c58a6a122456144c38ad65bf225bc8b706d112d62ef801f29620d9c4158a1d00923dbc412906d15c512c69d39607298a) (q (ReplayFast.packedGroup 6 0x43cf87a71aaa070c3d294f7117d0fa695981050f4a50f4332404f808a1fac02741bb8b9206ea0a4c3e9120e2252056c0ad06a600940a49626903f000446141478106190c2ca40e186be177c0128f0101c2051c05c84358ad610d240ec0852d9d2066910881882ff4fbc0bf4819a7de1dca40bc31b1dc120060e5831b247d0dc6164837125611fee1968a611b9a4e8a3fbc56d2e09061e3fb8c1081db0c3c07780ed22be020c0c347f7a6f600040ce443586be174ca2684350d8e3c023c1c73b19e622ac3c147f390720d4c05687f3106635823f9c5d322ea30bc3f985d3185e123c8ba8157059e232a1e1c3c3087d1fce2d989968fcf15b4a6285910b2a56c423087288fcb021496a47e18bb61ba23efc35d0ada3bdc2ef8085289a20b4b3a918105d10e1e41d85c5070d07fe850886d03fd1f460d7822483ff30340ff8c128f9f171441d886b0f9b0d8c46143e387c62fb23dac7b515da2cac1978b4a83c72d540f18b508f77177c1b393288f670d4499447ad972a2fbc88b8b288eff20e4a1a46f586ba30b20ffcbab03fe3012365c05d03b110a621486b4855b0a843bf82ad1385076686581d918151a465138f5d12de2334348428b851607a2348c9c713de15e435b8069268116be11e8833105e067c37a84c4848b16bc419883b06a609144fe80248c131a4430446b390e22e4a348c56f0dcd09162e9856b06a60912304c56f18d90f761ee95248b5f01942d6c56f274d16a63a487ca8ad32fbc5df8be10a762c22069c833105e034a28acf2d16110c261848af1122e2baa184c30906660cbc5884309965e0ce45854065905e15bc2b588ad00ca22a4455889f03a60c244f68a4f0d660dec84c8515047a1dd43be93cd0acf21c45c243099156074c4e286cb058221c457c8dff175d0b065838dff1779076643d8bde80cb0194456856b0ade20bc41d81d90582012434a80b1114e553c45488ab0a6e16f443183090a2b074c4f690cb06f730445c98b0717da3dec5d443098f52074c4e2830921962e4c5838b45177a12143dd8bec86131ecc5f342c183b20194456856b0ade20cc417883b09260dec45388a911560b042de80b124d60c2480b909917262c1c5b08b4517da2ef4b5a8b7a86f32e045788b2f24ea2e12160c7b7115622a4011886710c614543fd83790c1206340ca82250ad20b043bc803909d10de60e981e906f22e045788b2f16222afc1998cbf0342451a1bcc1d321460de42b381a1033e08f484c456790e21f3a2a8cb4116162bac59c843d1661145643188671156074c3db88a90046011c3f88a6d21962e4c851837889db2ee45c08b1515ea2e5c740843c86f722a4341856b115a15bc34b8653113a074c1dc90cb18222c1c5a28bed06f62ef21dcd509077107660ec86970d2a16bcb9f41d9915a15ac2b78833105e20ec45388a911561edc0e981d9061a4e7c18b886506a20de4865846d8fde5daa1bccc1117262c1c5a28bed177a59c45d480790f990766454856b115a01942b788ab0f52074c41d88a703ae07643f790cb18222e4c5838b4517da2c9c5d4832f08790766419883b09262b7c05794f10b790196419883b0fa249c410f92d9008a01940f2939e80cb20ec03288ab115a15ac2b7882f06d2076439785b1197e16a47df421f8b5a1a5cbbf41d98d2221c4b3840658fa222ac2b5856f0c9222a49388567115a008c419882f0e7a568c4c281d91226154423685a90b5a4bd499492d92e4e1edc65d8317058213b43d6821f0a2a06840c7803b00ca04041c9406580ca435c6088c0b06f22fb23e8c82f113e1f743e881d925e91f769ed848f1ce51f4644f87d1115615bc2b588a1115a0da42d896712132595c205848f016216f23e8c82f1076218c2d487208f9f2be45eb8baf17362cdc5a98ce116311ece3d98bb68ddb1bb45df47cd82d2152c7bd8d8713da27bc48e8daf093a032a3ddc1692afe01e41978bdb173615ec3dc854b088e1bec3be880b144e247450380cb093a3bb23d4cb8b15fe2f5c5ff8bb517ca2e843d4861b0f751f2e36a95a08f7736b47bd47b5922a3b0459747b396022f64abf8b3e8f532bfc5eb8be52afe2cf2032cb8116662da41cb8d8300c91e86856830e8f3729dc5eb4789a83a16ea348cb5317aa2e6c58c8b3715f21a445d74785aa322dd443f8bd88f0720ec2e7873b091a230c44e886b0b7a55bcaa180ab06d11d9e000886d16510afe166843f057e094c1c542bf859a0afc13e838a8ebf237c7bd475d8d623004357425f8da20d740df8071044a097c0df92e486ff1634792837f0b7907265ac8b5303922d2a3adc57110bd1c9e0ab82068d0f1a1c39347558ae22e223a8c539040d1d0e1af90708e731b4c3cf91208e4f1a24022469383be1ce416786930e860c5c1a886d9059e211c18a8091182e1c9c39184730fc202bc9968bd08d271a4c0ef88470e721b643938723200a3b8a3a1c1df0e72402436c8ca284871b6488d42218176547c01188b517de306445b8b950ae61d3c41e835110d6374ca8f8bab048605a41d38351107a1d0c93182250442301414981c508fa109cb61870c8e870e9c0d08a39131641541e78dc684870cdc1978243182d1cde2ed8cc88e3b19a475c42959832217414a8ed08e2308f436986fb098a4f843784703946e048c80b46e990d61d3446146778f821e6c40545ed8092) (ReplayFast.packedGroup 6 0x2f3c2a5847d013647c2059c19d10e249f45eb8b9b073a5e345e040a7852a5a12046c7490ac21cda024c25d00924e9a032c7fd18310126032804904ba08a43cf810e80cb0194024825d115602cc11492b302221e7c3be80e7011a22b42ce874703a604040c3812b18da061c3a380a7167a2e2c88e93cd204e2c0a053c0bb0ace066c5278a5114a629544e2896312de26b47ae89f111c22a4c05c8cf519d6029c97c8b311626298415091fe814f4df42a58e651cc63f1435786b70f8210745858b19162a196c053412b804a2d146018bbd16c22c9c5f68ba917260c6c095410183a60c243d4810118222c9c5f68ba9172610f458341018f520c240e984ed026604040c3413396722bec5c3807918a9040618483b10a96159c2a893cd29c229447ae90ce811b039c05988ab045209743cf877d115a1d1c04640e780ca012405988ab0da60b4407381010265066e9e69060826762b434d4101906e0974959879f0df21d5408087ef09123ba477f84cc820362b402296570201039e369883705a220d43cf82290092019443588ad06d2061c18b825d115602cc0e9877d0eaa32fc30481a1095604cc59b8bdf16a62e1407393cc82671acc012887118062d845938ba90257072c150854b0d22398a05ccb0d222a2d32032c04904ba22ac059883704521e7c36980b90256174c0328835115a0b44184884b06f221a40e4412b817202cc455822904ba1e7c3be88ad011b061c0e9808d024904a63db930c824b300c5ef8bed179e3d345d4410f915a164a05cc8ad0166173c2f3804904ba22ac41b82290f3e06743aa830903a61dac1bc886920310236a71818703a61b1463681d310e22c6459b8b9b05424f348138e628093097405980490ae2569a024c8ad016622ac114825d25661e943cf812b048a282402484070e05012604688330c921df41e2810f00924e7c27495270f6e02e484c811f97da2e4c0b48b0681730c2484c8c11168a2c9c5c98b7b05420e5c7b640b38da602e405982cf1e0d02ce05c88ab04ba4acc3cf811f0166177c09985810336218c4558837045209743d2879f0da622b437f94fb031e0494094419ba9f6078c0944133817204ae41b8fa0816702e441b8fa10f3e22ac05c88ad023e20dc114825d25661b4c41980b30de616142c3886b06a653ec09481e30256101c822412b878a04cc095840f021d04ae41988a7062a549c29893e0816702e4456811f004a22ac95980b301060d4c09540b3906602e43cf88ab023e0974959819b106653ec09481e305be02cc3a1840721311d0e41b88651b710b7e41b840f114e21943d041e38fe21fbc9ed804521320406080901683371e7c4558837045209743d286d3115a1bfca7d818d031e04a409287f10fde227c02283152b864262092c77b09d214c44539379079e049484b861f2fa504a66088c0317be2c9c5f68ba9047e2c1a092c12513ea238484c87c8824b0dec4398b6d16de195416f411f94121d1c2ed846500424aa205cc8ab106e08a412e92b30f4a1e7c36988ad01721d1c28585db08ca1cdc1b486ff0ad6020c0c7859b284e04943328743099a4c7424b85370ef502e612e87a50da602e4783856b0b8a02f40cd931d016a1dea05cc79f2566097411488ab115a078c012811f1102164cadf80b902a6405a08fc79f2566097411488ad0252047c3328593ade64264b6541e38efa53ec43d859303c6225c5bf41e383c621ec44888c10caa2f9458d8b1715f5230658c8bd715822be243dcad91725164e7dc889110fa274c4e88f5d13da225c2c9847d213231c443d8f48912f2e2c5788b11162e2d2a448cb9d17362bcc5a68b7f0c3e1482440c0830bbe03a243ed4312ef2168c6fa809b15e508a616582288d8b2e145c386550d8921a6434909916f6300c5f68b07204a0f44b7b4869961e2c9ca6a8b18909730445bb94d517b513b65da84ed176109ee36981b90f3a284cb2f81e8845308a43d2943d146e08a442586d304f60a2c3ce422984522194c08422990961b4c2d58837106a09ec12e92b30f3e29241ac822903723ce443494fe90f7187c2a58fc516311d6e0dc819e88ef22ac2d542298b5622ac52483590da609ec114884b0b5620dc12e87a50f3e1d0c23b92ed10f6173c2ed875a90f700847b784d71e0e111c0e9876b0aee2ef45d794d516d11dae4e08c4f2c72426481244778f3e1e942d58837109629241ac87430da609ec1148021106a11dc43390f710ce22747b78697077111de369827b0452212c2d58837114e219c3f8876b08ee58323a1c5650a564bb4aa7422990961b4c13d825d0f4e4acc3d2879f045256a43a18869872a4264b58484b868e6044524484790ce1b3a412c2c90da608f40dc8a372cbe1b222d5c25d274d0fa6ade8bb484ef09dc5f743dd8c5637fa027cacd009d097625981c3a56604141f481c3031616acc408431280e19920e1c1c307d24acc08280010da6209433f867b008a08ec3b6876905a22a9481080f7072a010c12e8c17168e2d8cafa81a127a909760e188250cfe19ec9598105008a1db4168823b0da61da481080430f4a2a94a7b839501ee0fa43cf886d18222d145b08b93184657d40d081b304ba0f72412c0010f3e22f23b6d0172aca3ba22d5c1c3256604143d3856d298a185495f876d05a20e4c1c895c914e6055c6ac85ab040d070e95981050cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x422cafe840101b23f820cec6d31e0e15ac12e87a501b202f2099cbed0ad630540998a5908ca2ea44be8e6482672fb42e1809f1752490451d40998ad61e7c60892b30da61edcbe888411e0e0264329908b2bfa100438a80d984ba1e94369931d01b102665f6856b182a026452c84651c0502665f685c3013e2ea4a348a3c806b1e7c0928c15012610642ce8c11180609745ef8ae115424acc08887a50efa2ef40998bed109e074c51a8a3b147a344c7ae8c9513e24e9c4208035079e026484586530d6204e443f907c81333d4c20c8ae115422a0c405880d0a8609bc0ce86b102722aa487a8099053a2c9a0cec80d04de202c2a1865b11fa269c10140358f3e304460a884f147a27c45198c4f14763d7451a8d13177a2fb412e81d317be2a8454192b302221e943be803502b605ec3588b070ca6196c04c8b27033a203414e916a806b09745ef8c1517da1e7c6088aa115064acc08887a50efa00d48448099168a2c9c0e4880d053a0a5c8b5865b0eb90726420879f04ba2f7c36987b7033a1a5c34a83b910fe59ec5bd419d9082305484595fd2dde2d8201ac57900d210646088aa102221df4583803517523ae42a58e650a4a196cc5386b6806b17448a28b61006a2d14c3f80912dde08045934035806a5bbc593413384ba077207dc355078502668448579168a01a4b6d40958c4613d47a9409382562f3c0928c1501262c1c12e8bdf0f3e304460192b30efa027c51a8a3b1466344c7ae8c4f10ee30646778667012a2d841958e8d013615f433585a5175207242398b0701362a84088809905ee2ef43838282812b1e7c6088c0304ba2f7c0928bcf2566024c04f88771832210c51d8f5d146a344c0958aa102221df433380950b463ccc2d286530cd62ea423988b3172602640998bbc8133191c31c84650ac21754593802120723f1204ac25d17be0254a6484071df102560928c15109e2f3c0498b07012a0264048825d17be300c333812b0d4a1e7c6088ae115424acc088877d146a28ec4bb8f5d192a21dc60c819d101620341228a770e12167c07d4245853207264598b9281f730dc46b8927137e03ea0ced08b11b21a1a07dc54d09e213dc2fc887f01f504ae092879f118e09740878bed0f3e04945e78093160e2f7c6088c0315c22a0c3be809f147628cc7ae8cef274e4ea49c68e8d013202545b0812b164e2af414b928082570ff442183491b8d027e4278c1481272f3c3cf8c11024a3054601825d013e043c0958ae11506024a095cb61013e04943cf812b118d066e5c98b271e4e0cec948412b824a305404f825d06962fb45e78bdf109e28cc67793a7271a210c1fe80911b71027e12e8bdf024a30543cf92b3013e09745ef8877025505f6041864708ca166a095c8b31831027e0be8bcf180604443be8b93013e020c32385d90b361bcc2328ba908fa04ac048857d062e0cc45248b448257020c2ec86470b36111c0be84ff01d6005418b8ce2813f2e4c35280bb179e30446018ae115422a0c36e8bbd109e28d451d8a33147e344c7ae8cef11c2199c43b8c1902562d840cd85a31bea5c842d080910bc612041228b271e4e3f143e193050a9a06744de813f026e027c0e44245803e30ca0f1c6231ea613cc2fc41c982de243462f845d053e3704212833100f906762d18c371fa605bc8d78dc10af2188c22e419b96c2199c6898aa10ca619ac099c2830f6e4de477c412b979e300c4278a3319de199c51f88e1189e28ec64a8f5d146a344c5de86a501762b845508a83064a04ac14187c311fa2484474892b02da04cc2fe8cef0cce02842cf870d05e217dc21084250492464a099c3251806213c5198cef147625345de80bb179e2b8454185a31bea5c842d080910036178c23983051d3a2c9c00f925f01d2111c7d6412b8cd64c7a092c25d274e04063be879f2566044412e8229009202cc07388ab03a614044618837033a12ac0808a75166e2f7c5eb8bd3170a2f0405c819b2936293c5288a53173627147ae89f102563d2a080cc6b10e22d140928b93021e0402095d37d0cc2195432e8a99173651e4a5b8e62821f2f7c5f68655179d0406a4d965881cf02cc02487490452097495981110f3e1b4c76784770202039c22985cf048a5c1484c410183a62a0c6088aa115c22d145ef8bbd17da2c1cabf89cb1a26248c47089eb274e22b45c9811f06f60cbc75a92d10d6e173c25781410cae15245b094b7085d039e12e80b308ee074c02487491d9e08a43be93a7115a040483087b501ce04ca080c25d016612aa073c87101732e14a708af8816701243a4825d0f4a1e7c369808d016602e476785c508a60b1407387cf070202c4342952081cf3c1c96e80bc8173012412e80b915aa20dc9d340b984ba1b9c12e8501009202e405986d32e0a0234114825d0f3e1df40ce84eb021e11fc32a810101ce628a080c9ed13a24264b9040b980920234114825d256604443cf877d01721ed40ce8c6d021e040453a8ac7166e2f7c5eb8a9916a62e6c1ce8b8515f2152c1d3816904964b1468a898b13da18bc1ed8427235652da087cbcf166a0f945cc8af71706152c96341018caa21f44e889ed01ce22445d440e78caa152c97b86b50c3e047a05cc25d0a0102ce024808d0e9209743cf86d3105615ac56a81b30dfe111c2c084530b5622ac0ce80b318062d845d48bed160e) (ReplayFast.packedGroup 6 0xa0432286470112076a140c0d701a250ac16a923883b711ac2cb415583b655341408fd081af0f3428140d18b9620ec068835f1e32035c2b5944d2b22021436386bb0c8a5044922952081af0bf40c586e681a3035c068873d0a05034645590490d4a182406880d70eb21b64b7e40d78d4a182445588b91d9e4cc482480d71832485476695ea81af22ac352860901a24cc40c38ecf209221b41ba960b1d9a5a42068c6a50c12172c41d88ab086e21ac28186d102aa123c27893a70b9620ec33c8d7f01ae034442392432dd2376c6b145039076172c45593a70cf22a2c31d8002886f22ac2818437274d140e455872f0d4113fe168810b072513ee3e193c689e72e4c5b08c03164e2ac47f744f19bc6158a276c681252d13ae1a292b086db0e1c805836c89c314d4297860e896b540c258c00103b1126e0009502825f0bec755812f0ca10ae615c803a892b511c1a083f11b264ebc61f44779056325a22fc7c1100a520c90544558e6600a2226c0791a35034e069820e887b0d1c524441d9ef60ec44f7440f8ac24ce21fec3db02ba10921e1c347058e20e41e143e586723a721e1c1e5061a50246684117859e045a1d8c339002e1b444a685f3224e2a021d1c48d0ade19e4b7f40ad8ba602b21c7c61b1e990de63a38d9e8697143436a8d9e842b135c26985290a1a159410a8d9e8693187c32a8f0f27550c162ef886a86072dec122c24520910bc680794ea85bf1efc27042bb99de151a14ec52504e2248214dc4570f1e0a7c2c18a251cc50a5e7e281632a250a1e2e7883b1ad20084761873b091a11a41bf84950d7e15ac8a6427baeca1b2a137d09916f5092631a864e848b000484c4217a5661572101c2bb251d080624d8576817f02fc2bc41e397da152c60841c9b06e315a0cec8b70969066e2b9821682df223449d415f800234220a3c56d0bfd03d643680f4827b0c6418141338c561152092c32f0535040e258904881f7000408140f7859e27f206cc2cb0eb5030e2b68146817b0b2c37a40b58ada182a017c001005d027e00094b881330b3407b4095858e04f2049c7e91d6101ce19c92e080c70ce421e4055871e2e1201ac4890ba216f2016d2b3024a305401a8b93017a300c0498099016a09745ef8bbd0f3e16746088ae115421df44278a35147628f46898f5d13e200b4311844d012a01547a985791f8a20444058ba9088e2c9c14c87b72fa21f043df874b013e030c46386a500c601cc06c813511ae279c33a40d98da601141dc82871e8d01ce2a984890999018e4278a3d13e2188c7a980c3079e111c02a8ba91466313c51a89771506078c43f806316f6323c9bc840916c2011417980730c01030e329868309f62fb204fd7d11082030a016c79f1822049460a8c0301322ef401a884f14763d7404980b504ba1df49d38841005a203404f83cf01875144845409f8f3e30440928c15180628ec7ae877d006a204429e880d0f821f0c3db8a3f11c228cc62792b3172602f40498099016a2b845508a830222109420f80c316c2027c5a283a3149a2b6a04fc7b7006a09745ef8ef91426027c13d40c38f3e30549598b93017a10940ad88c70d061b3c9bc8b7b299a2d1416381b92dc502f619d833d064a0cc45938b0716c22d1404094d8805b1e7c959811104ba30545c98c11109e28ec51993a71082313c4d78bdf15c22a8454182a1053e23c4474802d0f822024a5b80c30ca6196c84580bd17d9030e3cf8c1110122e4c1508841109e28f44f88a33189e28ec4d7825d17be030c5f68683211602f61e78683026a1edc43f8b7b26f210245b08045064a0bd41798091012e1c1c0dd8019094a2ea2016ca8315c24acc0888b930f3e304414f802d137e0a84593877d04ba30544278a3b1eba4e9c4208a3d13e232545ef8aa10da6202c05e94b710fe3e9c3858b7b08e6071406c80c317da1a0c2da8833036661f206cc65b0bee153424d8f528187186cc2240bd909e28ec7ae880b0a323e9a05ac25d274e1e7ca02879f182230545de884f147a27c451d8f5d172609745ef8ae115422a0c95981110efa2ea402a80bd016a194c3418bed03a63ae205ec7b70fe21fbc405880d008a150409a94b6816b305412e8bdf0f3e30445d480551082213c51f88e1147a35dc51d8f5d17262b845508a83256604443d2877d114e231c1e785cd160e0cf405a819b252620342a0829f296e057421080bd168a01e4a749770817b2a0c5708c5f1466313c51d8f5d15421df416981bf2a3a27e430b8b60816b2e4c60a8b07067a1e7c1e78a3f11c2304405e815d084a108415080b4817b1e7c60887c10f862c1c1e78a3f11c228ec4a68b9315c22a8454192b3022230dca5b8c5f083e4d6454080b5813e2c9a02ac62300a9027e1ca8a33189e2e4c12e8bdf0f4e1e943698ef9080e2d8416881b30cca08f4394850305d62d1204cc0350f3e049404980990b82231a04cc0930ad600d4092825d25661e943cf86d314b2119445f8f07017a02d406c403584ba077404980350ad615cc3cf81251822300c12e8bdf15c22a8454192b302221df436986dd17da04cc3db97d10f861f0404c8f070c3a06742e385c3160e027c5d48a35147628f42a58d811eba26bc4f888110526072432986950d6a5e8c0ad815f186e05bc62f845f053a091c12480c3164e0b6407d8b4483931e7cbe888410f6e)) (q (ReplayFast.packedGroup 6 0x29c369879f0e7230140d0818f039611f409281f080cf02240548b6305c203845a38b290636177c06c8bef17562f4460986cb0a96019c5ca82a106ca30140e5847d069a2fec369804907021c0402b84470cd2393a1c0cb29172a0a840d0818f03ea1dd44a587b7144e1bba1a6c1cb069a47cc790436580ce1b2c0548b6305c203845a385df014e1b742e343118dae140a033c0a905c2038460c968506ea019cb508a6f2741019e05482e10ae6038460986cb1832022406c968506ea019c1b28bab0bbe2fbc5e885b1180a0e0481b406790722164033960a824b1dd481a8964815302a417040ed8dee3062054c353107a009404485df0a6a04940b2831110361b2cb4282cd01da02a436d982d09890c4604488c3024b1b2c18886d7274215b40924311916e304c41e853501122fbc5d580d917a230143ac8311070315b48f983ed1e950c4636586d3024b5c14b4240d981b2174c1888bbf0ad604943f98d4324ae45d2092c12518310d360e5831b034e205c8c34125ad0a04941888bbf0ad621bc7668c0c824b009406c8311177e10d45a38b2916c615ac2e98bab180a48740928bfb2c16061c0d38817116e25245028b95100242e41d3849d30d504961888125177d0c462b982e1881a306206cc0d9077909161508bef183209dc031875f180a1e2c5fd820f8e5e107206ccb2917562c2400b808917de20ec5728a85154617142b580d9041e5c5ca9080910ca609145ca816906720b3c48d891f123a35f46c089af13da094460c8311226a1ac4602861907da18c4a158fe9088e01a49c8834d0e8211a45a383a705c2527c9a2434d888e30641fd90c086231cd48a586ca84a32fbc6d58c12848b15ac41d834d116e351c3658c19048a1b5cb829048848b1b2c3ac86d32e0a0912107c0d90ad62ca45d58b09002e02245f7883b08e60944223820f058a024425189b312460b3c5ca834d116e351c3658c190eb240dc12242cf82d20ce4064420f81b215ac10742518ad6171441d8251183221bc34e8c0c81b30364092c56b10761b2c81b968481b315ac2e2883b024a03645948b0916c60c9c5d5801701120b3c188942b0c824e9a188c4730ad617145f78bab161220ec223850f09463fa44d989af00d2248c4f780c7019602440b485b9172a194c45b8eb918250b3e2b5861928563fa491083810d961b5cb7e971f07d9036611c80d90c3237f211cc56b0b8a20ec092c7892a4103665948b0916c60c9c2b585c51756005c0448bef107611cc06c8c130a9612944d989af124627bc235859700d2031c048944f0b71036606c84b70b8a20ec6a3924504a1036660c8b2916122d8c1938089116e0f5c602902b287a0484a2f4089811222d46094089824a2eac59486cb01122fec36988b9172a036442d85cb0bae17944338863177e2c2435083b1138e60f45a3911b1c36111c8ac40d98d9602245fd85ab0472036445c88030d9602245fd86d3024a41240c582d1047a1bc43ba84e92d1e14cc54f83cd198e1ffa11cc8030d9602245fd88b901b21b4c05380490472063cb4281910de21dd429987ff051e331c9509016814f2fec05385b084731b2c0448bfb0da6015c3808467047208f4274423981122fec40186cb0da61c0423386fd10ca216439780571172314416784e904720654186831102a6104a06cc8b9172a200c365808917f61b4c0928bab165217040dc82cb0dfa1c04397885910ca37941728069072a04b42f98587010a40dc2af8b0918a208cc00b833901b2071474e894f129a35dc4c68f99079e472c6ab45f38da61c048fb968f0de2587a2e0c6cb011216ac5fd44c5ae0a0b3411e84e9098a17021dacbd1162e2d8a044cc19024a200c3c58088832f111c36e8bab047636843db87ed217e3012044c6dd0d962eac85893a7031615b431d979b1cfa0224223922117a21b84beb89f7008a332c11d8da10f6e1fb453b8c04824b17840928197117222d414a86cb168e412416493a7000615b42ab8e7d2eca118401d94a3046a0a2c36d81b5033d0de611e8c750cc90a565948b95065a304c5fd8c190f1659a20cbc1250d961b4c02483790d41049609286cb0dae30640cb90b1274e0b3416a4197832e22d45b188b90b8d065e36586d7168e5a4c18182c905aa4e9a092c8b90d961b5c2f0873b183204945a38469032e1e944398303287a20920cbc73b28ad049645c8b950d961b5c39d8c19052a28242d58b09032e0de437e8447177e0684092947312cd0a5660c8245116a1b2c2f08b631172171c2d882950769171e5ca8c1318322ca45fd81a70f1637ac0f844e98eea1de429984e88b832a7c2e045c3a1c21ffa2e0d5690715147e0b8850b0a3e230a285c50b11860d8c01082fc8b2715445164585888e0f322c0c3952259159e5f08563915a2e12023c04b008e081c1f5455d81360c8c94288ec8aa30ce400b81690a9635dc4d889f1019645547bd80691ca113c6390872308e60714278453586a60c12298cbd10cd210a2294cbd12daa2d8a281c2d105a913c62528ce51d39123e16486d51e0d05961af85df02ca1f9221bd7d118050fee2b6883d1f410f36397911286970d2c7d786110c2a14c4022434b820e322a138c80b1022091c13888ce85fb11943a385db09ae134c294834a85ab0fec0c54281a02e284c65c810719b503463c786e2811315ac06885cb01ae) (q (ReplayFast.packedGroup 6 0xd041a694c5117a142c003874906c6008c555434d80022d1c0088b090682000405488bc8683066430c80010c760d0445c8c16868300047598bbe8023000400880070da20ccc45e80012dd230644378c0d04ba06dc02b433380025a1414a805c80231b44000873300225314321863b0f7606f466088bc864f06f418dc25d00ad004618d80010e662efc19380112c0d0c9e0008c171832186445e8f5310de5ba4223844b18190c6e00082e086231d24014419983320b5600082a984ba581a0ccc00105522d1c16a86d500ae06f4a628c1905c6305c22a81990df50b8e000818b30150b560038b29066a305a154c1b9062e000415482e51062015c12e96908553509c10ec6d500ad0666756884d062e000416983352f4a2ca41548bbf298a190c31d81bd056a22f410e819919810aa622386191ea50a9e3968028852f041c6444295a70e068c022828787ea3f3a13dc833120509b68f0920c84c3174426784d7091a00a2122c2c72c4508c60d08bd121620edc1648db105d60c5c1aa834100d22ca45b1852901363962116c3af0c62222a10bc3f32eb213948a042079a2647820fbd1d5040e183a0c2c84f19f620420b9c7310051049631d81070cfe379a06cc261025a00ea054c18b2091012e369804a81132f643128bb680971bf437d8463031e13a2003c089000e012c054851f05c102a660c804b000e10343a38465041a1b2a025c00716522fec0258b4701520b842ed80d9172a04943a68c1902e620f429a80210d965a143a6883d0a6a2d1c5ca8c19074e176c19681a7030a111c7ef86e4830b0b3411884d7221e15541b980998132559a0b9c3a717f6301459481a716c607c4c358965088e253464a88012172005423984d2824b03640258295168d036660c804b05c222dc3658c13015221c45f0887307f6582a054cc19081a1b2c15488390dae3b24b424067a43a3b44181404b800e012c054806706b23064522840c815312f41eb828680cf001c02584bd0786012c3658089000e12f406c82cb0dae0b541cf404b8596019c5ca8c05000e022459480a916c60c84025812502e640ac60c41738d4202240038067009604942e7883b0dd21b2c2b5883b024205ccb3d41258b9e20ec1af86e88097001c02593a701c30d7c00180b5010a33b4958404b97a2019c5ca8b2901522d8c1908c0503962fec003808917de2a145518021161205a404d80d90006176c2b68c19073e0384609804b0a7a156c2aa943d024a0f3c17c89731aee27c465088610d6d0496c1a838b071a1f9c116958080971d34001856d0bb64aac7b784d508c2012c2f684e10a6e50f485386c9097e5312070c09b0642072c150878b26360b8cb418a23130e06943e1829681b32c245e88b63172a2fbc07a8c188153019c0038089107a0d1c60c87e10819019e033883b0d9660bc9d3406780ce306485890e50819019e5e8835917f63014594800701122c240338b63064e026c0e580a90bb6036445b882b105a304c60c93950f164c6c4fb8d650dc2068422382e50b221904a9640d981122ca46028b0900ce2d8c19381cb01521b2c60c8c53272902a65e8809b000619a48554067a74e0384001400796522eac06c8067161202a45a38007024a30141da81851352332cb2081c519a24e64a6b418581522d1c5948bab011203640338007161204946028bef17a242ec90d412585c2029e36586d710724e842b6967b2091001e0548b4700ce2c240448bef175603645e88b29172a05a460c80a7000e30141a483b517c220f4001856d2d71001e41c80070da21cbc60986cb048a061410b40a7811230645ca80a9168e019c5848bab17de2ca45fd82e1024a0f5c60994ef0f1647cc0534125811203640548b4705c22ca460c806716122e545f7816917562f446028349076a2f84070c56d04f502a617086cb183202a43698b2900ce2c241998bab002e03645e8808917de04943be80e1135226cc677895103ee30149d583b52d0a1fdc5f041f790721cbc88d86fd038a52b2070c067161202245f78bab01b22f4459480e11826152c85d81f722a903865948bab00ce2c2400b80d901c22f42092c0a916522eac0338b09002e022406c8bd1024a26c413680e181c2523c22384a284db2fbc609854b274242ec8aa825d03ef1614602412581521b4c5d5808917de28b44b3812518264e84732825d0f6e3bc402b412581521b4c594806716120ccc06c8bab0f3e1ce4a4781a1031e119c66798b50eea13a43eb856d180a5c141da40a99652019c58483331756005c06c8bd101122b945428aa317f6069c60c80a9100604944ff894f12ce4e5c0fd81f7273a3b7c13687950f2e23c447a895d054e0e9c93088d0824b24245d580d917a22ca4044806716122fec05480e1024a19a42d0412597562ca40338b0901b22f440448bfb015215b40928c0507f60ed2092cb29034e019c58483331756005c06c88390dae1cd441a866d038a07dc4a38c4f0a520b34b4240e188e611f428d8c04815330645f78c1310e64e8418180a9136242ec1888c0481531e2c0d389ff0dc5029e5d58bef16522e542c987ac80cf036459480a916c60b842ef80e1168e019c60c80a7034e22dc5ca83a703e2259464a93a730d615b42238591020630140e59640814f1b2c170806717f622dc5ca80a916c603845a38b2901b230642ef8bd11756) (ReplayFast.packedGroup 6 0x446a060c25d274102a600183bd000e0d8c39e85db0bbe008c82b4003815222dc0548419077a15cc6e985db1756301423e85df16122fbc00381eb150a2b9460986cb0a9630640608b6300062d1c73c8bfb0f164e8401580f30ca6615c7a489cf13a618bc3188d7d1eba09c46b240f38ada183c16584e505f503061de86cb07f64e82054c007077a177c58480a9168e000c11086cb0b8a15cc6e985db175630145f78b9502d20fec5f78be10cd24eac78982508153230c1de85db0bbe3064003835d00461d3c0f783bd0bb6177c5f785731ba62eac5848b9502d230141a48be116c61b2c79187db16f9000e6028b0916c615cc2e285db0456374c5d5827313d2261c4af8919135202a40018289172902a623e8b6316120c745f782d3000e07ac5428aa315ca02a45ca8169194238ec71691ab05ae03cc21383d907b600fc61b895d18be0a942a287631ef502a623e8b09063a2fbc16988b7182602a42a584a11832111c16d839507422df4060802b0ada4cac887812f85a20d2a060cbef17c20fb497b400396c6000c2b985db1ba603045d5400396c62c2418e80030ad103062ce8c0516120c7424c847d0bd609cc4af89a905ba22dc054c06917de304c2a584a1094a111c060853100564caa04cc8bb1825015e369805680f7213c51a8d13234209b47a94067800200ac45e800103d6304cb74863b183200040088bfb0f162efc120802b182e18645428aa30bea110c42795b3146a35f46898d490b0660ac2bc888b2d3a0464aaf402b800200445fd8619000e00ac5b1807b182602642b694c50c7630645f7878b01521f7c2ef83670f762d1c602812f1f7a26b450386e11aca111c0d0859700d22c745ca82b500ce2f4408b9641175607142a5847d2b31019e00086cb013215b441d8066825f00040088bfb00f6304c003809901521eec3ef8b4718321e2c31d94c5048215b436586190bea110c4f68a27149e4f34c058b95056a04bc7698bd0825f2e546028bef1826001c0f586191546045c5d5854b035d045e3a982128153000403d8c1300222fec04c8c190f1618ec5f794c50482190400386cb00562d8c0f58619150a2a8c2fa8443161202a460288c308320d8c15a811717a2026c0c18bab0bb61d4c4358829105a04bc5a3831d033227b45138a4f1116602c1168395046a45040d78391079e152430286cd18be42444b8895b0f6e627c151880c835f1abc40588110cc21f0c14e959683333ef44b790771ac9060e2a58f0d08fa1f0c3e08f490cc224844ac82a31cc6289c4e88e2e822f0004003802b00f6026431d80a911860d8c41d85c520a62b0c11c868b092502a6000807b013218ec4618001000e1b2c36b80990ada20e441a873d298a0d8c15a8a45004654da03dc07b01330004054407ba98a01ec36587d730b501ee000863b17de531460c802b16c6001c03d88b7172a040c18b836706ba2c245a3816901322f448248001298a0b4408b83cf0626105468a80910d96060c6ba4117a98a1e1c94d926b1ae902662b6807b0002001c01594c50c76040c1b388b7172a30645f78b0910ba02645b141038002001c2ed88b7172a2fbc15b8c190e9e2d8c435906310522f440ce8b0901360c8c791816916fa06bc6908225038a005472182f680f700040088c050056001ca6282b70c8215b460c874f16c62eac1b68bd100f620a442e80e3168e040c2ef88b7172a0c64437980b181a17bc3db8a7703b628140348d81060d040e5e88b0900460c7404d8223038a30e4b2040e38e9e1f7c011830a80f70004015863b000e00441b68bd117de53142b68c1916c622dc5ca807b06ce2c2404ccf2306fa2df203dc001000e0adc3a7830500461f42015c001000e0d4441e802b0e9e1a4c00194c50a6a547c584802304420c2c5a3402b8d9600ac0008007022e000a015c0010d96190431d88c330a64122008c00100223064015807b000e114c36586d304ba1bec2c482e280f7000460c801100f622f4858950303464e1c02284051f9d01ee000904900020044b0382cd0c7e5ba427c82350c0a139c04c83928057000460c801100f61cbc39688bd2dd218fc43782d53016303416684f9046a40449dc8605008a10141c940118002004403d802b183101ee00080290622001a015c00100561b4ca2f402b8056004403d80e300061b2c19394c481c700040de88bc80f7000400388bd2dd20b54071402b800200440cc802b182e01ec5a387192dd20cca015c001000e00ac001407b800201ec4398b7d052a126a03dc00105a6200c00881990c3217d42218b95074e01ec5df8003182e0aa45f796e90f560b8203dc00116c6190c0158cc1000e06849ea8c16802300040cc85f5088600441018c1700f62fbc462880306820aa40818bbe85532d1c60c8b951546214c51a8d812f8a0c1a03dc0010022080c2fa844315462a1430c86dd03322e5460b96e90482306431d8bbf05522d1c03d8bab02e60e9c16a82e19a4a111c514407b874e215451a87131a26360403d94791ea61124c5842038da200040038203037b5ba40de831b0d95080e00080070da21d2440f83bd00575314321802a80231b4400080110682001c3a4820305c10d060008c1705521b440cc8c19117a1cb438c8333a98a214c51a8d1305aa1bec22395fa85531b4400096e903820aa402b4011866600040088b09168e)))) (q (q (ReplayFast.packedGroup 6 0x8ec835420387e641ac13e843e83fb06f45b041df859654ba0d7c1af0652077c5a98329000229920f7c0011f39077e0d7832910e22d820edc86d000d06f64388b53000250a20d9c5590c7a1b3a0d7c053164e014c3b388711631068e1ab8e688307060c5504199836220720cbc48d0e7e30c461e41858aa2253a0c1c183030903de424834f01ed062663a823d249d06164368aa2830700044388a9882ff16845e041738606426443f8bde82d721c43848bd682974c74848413d8e7a1fa436b88391e0504de5f68bdf17262d845838521179d04beac5959a824f18cc881411181ea0014909801c801b03d4002800d18c103d607a924b0885040e18c8d1481fb1df40c240fb8ac2469a07ac87115c103ce0d88f9a81db212407b40e38ad6177c89e8ef30296049a063ce67031a535a061c8ab015321b400140a7834256ca046c2c72889019e9b486b080a30fd46804007a162540c9d38051000e0b440544007a162540c0038051274e0a1c0018c170efa09745fd82d10db608f4033884f1cee28ec0d08c95033e07140468c750f6e2b7c3f5870b180902360e28a370cca010c3068cb91dd2397460240678006305c12e8bfb12c2029c51b83f107e62d8c02284e72f3632e47748c0500ce1edc04640a7847a1b6c3be942718ea5e6c56f94f92be902369898b2880f709742608235072101469d3810507761992003c007177e48749d39503216210640018c1715462b945f788bd04ee200c028808d014e2fec4278a351a2615e406182cd05922d8c03d8b4681874e9c054c6f109ca1b6ca7b803b042e0a5c81740a7a70e068c378804505a213941fa9140811b1064a8193a7243a001c5df8bef000622f413b8051182e3d4c223808d0da60a9c37d408d800e09dc5df8003182e2fbc4278a351a2615e4034950321624e9c01b985316c60eec45e880315462b945fd807b168e0b24b5994a280f7213c51a8d7d0f321b8c44293d480a3000c60b8a8515462b943be825d12c22fec0888e771ea604cc22c824d00f64c62003d3a72a0642c4001856d00a2001c45e89610c8604141dd812e800f000c60b884f21624e9c092856d2a0618ecbcd804507e608ec13486a5011a2ca40038bab0006305c028825d17f61df42b98419150a2a8c5728a35147628f46be8d491b023d746bb86e30dc2396c0d0844701322d1c0548b09014e304ca958961020a5e3a054c63b0ada17642c840a790e20cdc44993b313ba317c138888b0a82127c16b8c37018e04dc065409986aa36c2046c003182e4e9ca8190b100a209745fd877d0ada2ad45a390e5076e0b24584833f10ae39dc51a8a33147a06846be8c4f1aee0bac3708231010e111c4b088bd0c766092003d0b12a064e9c028877d0006305c0038b2900562fec55a8b4721ca2c2419f8851146a35f437084472d9a57744b088bc80a31b6c16882170de2139427394f7052e0112015c6d304ba05cc6cf4007a74e540c0038bfb0e961b4c12e8d9e800f4e9ca8190b10006001c45e888f29ee00ac1fa83f32b5a0142015c88f05a260d2003d3a70ada540c8588003182e18ec092802b2f3601141f98007011a214451a8d7d0dc2111cb66408d8006305c18b8d2316c659f419597c31611001e4168007228100ae3c58098800f17544158d728007000c01585e1011a001c60c80fb27290236003802b1832029c60986cb011a2fec3c5800311722e54054951f16c60c6416985e1274e490c73e8069088e062418340a9800e00ac00185e1168e0d746b4882b077a155c054984f209102a69e9803b08c211da015c3bd00561b9c00140a7916a000a015c02b17f60b5400381b3043900ae0018e7d0ada18ec2eb86dd0d964884bcd970923aa5f2c0228bd1032e1df43784003800e000c053802b0f9a4ca2015c0a90d96001c0158bfb0e9202cc0b540c1a16e3ba2015d3a7014e304c60c878b180a03045e880a900062fbc003802b0ada164422386e113ee27fc6278d7713623d6c5d5846101da030c071803b056a230a076c0070152547c5b180030b2211843a9859500d22f445f78b0919422e541b1886b105a0bec3668873079e1aa45be40e38ea60d9c061801f0fa200ea060c0a9014e000c00387cf0ad61d243a993a7005605fc2c840a981da001c054836700064ca2054cbef000e000c07d86ed018219a407687b30d1a02a2060c0c11076000c00380fd10d50306003873d01d902a60018007168e1dfc35040a7877a581c9d38007000622dc5ca8bef005615b42ca8069014e2df4b8484e501522c240b480e3168e021c060803a81c7001c110813d16c503063a7877f06ba11a408180e2815322dc3ef80c3078a2584816803a814f000c015856d000e22dc0538b0906ce030c26c8961105220b49c292f1008a08f408396630725029e01583fb16c6000c2b6859500d222dc5ca8c1917de0c8c768883b17a2328448d8d8128fa1f6c5a3400397de001c1de85730bbe374c5848003014e2e540548b470182088460c8b631e4603d45378b7c8183029c46140a9800e000c39e83bd0bb6177c011835d2319029e00183bd0152029c5a340a981520a4c0018839000e1cf460c83bd116e304c2ed8bab0bbe2c242b98dd30b8a2fbc0608bfb04861e2c73181c503be289c5b1896f01360c7417b40c18152000c1de86cb0dae001c41c873d0bb6171406086fd03fa) (ReplayFast.packedGroup 6 0x20dcbd48002806f017436580b52b5a20ec41c802f106e20b4a6297b309ca1dc401b803b2b92412205ac6cb00ba20ec41c802f1052017c05a80c10ee64fbc0a340c190521b2c02e80b521b620ec41c802f1056488442d8a58816b20b441588290f4627cc3ba91b904a63d54413405f907620e4017882d105620a407285ef0d72436c0828615069604b401b405d906e20ec41c901b18de01740ff961480bb20e441b8c6f1076406c0019855005e013c02f805d0bbe145479d83610103412403ec83b107220dc415807d00721394060952880fb20dc41d8839105a20ac414914107e60fd402280ff09ce5e7202fc8370006197c41d8839005e20f441686190c82017c43c8303300245041e7889510da10da02fca5f13e23ae40c3405d907620e40178837105620a42c8881924425e72027c83d16c220dc054403790564cac2ca85db244100d631d802e805300a424680010d2a562c3fa80352e1a053c0ec403580021b5c0ec4029802600a401a8f17091a5c9c1e5842d1a5100d6258802880631cfc36b804e805321142d6959e802700c445980130062174401483a3274d00a61ab8013006206042e8866f109a00dc33c802903660b2ca96803500fa16dc17380cf09a647b41e397ca806f077401840358596068a018c031006a0edc0b9403586ae34140c9818f059600d400994a90596017c01b8031016900d602f80370062004c337805306ae20bc415883305ca0b9c0dc818f010200d40bb805d021612241c8804520920ffc45387f10f0900d60c6818f007200dc0668035080202ac1c2810d02b100d642680d111621d5c01a97a301de10fa01ac5d1091200d4067908281a31234aa193d0819b063c01b80b48103063c4198081016b02d41c29048816b042c1c8904881031a5434b889d0772076202fc35700be20cc17281b52b51017e01880130ba20d5c05a805f019a020406881770d3e43dc06a80df25d216ea068c0cd002617441ab80d101d6076c2dd40d1810203340098031016a017c33785d106ae02ac34f852b029102060668013006202d402f866f0ba206bc1ab82cb00ba16f405582e705ca56a404080cf0342095413181c104b64ebc269843f0722111c1e38851082e5a6c51a96911afa1b94b0240cd802600c405a805f0ba20d5c426848901e2077c0bd803b019a5e1c2dc40cd819a03420efc84d06ae41240ef80ab008a0fcc21f82b31179077e07585b903b7020473684a881e30d5c34f85b302ee055c075843f01020ae445e405f8ba219bc1ab805f0d2a076c0bd803b1162159406880df01e2135a0edd58b07fe1a542e8866f06ae10fc45882ab0aca00ec04080eb0b66052626680f1949211ba02fc8410ba219bc02983571e8e017c2dc8489008a292445883ff08de159426b80d5087e0aac077d30f114d02d600981fd035e014c1ab884d016a05ec01d80f101de22c40ed40ef908205ec01d805306ae2134ac583ff116222744288a33189e03bc24684ad0eae0b2c0a440ef85560d5c2e880ef0b76095404890850521076e165805d091a12b43ab8149a34a54f2078c031274d03be17684a9019a16ea05ac0130ba20d5c42680b5091212e407780f101560204022803b055606d421f96ad07fe206c45e40b58062004c2e881fd035e014c1ab88511466313c05a82cb0b7a024417295a904b63e3421f40b586ae21349d388412b160ffc21f80b5113a0aac13f956110be1d5a05ac823087d00c6426803103c207ba018c0130ba2000401880b52a5a01f433783570596292423784cd209215bc14b82030d1e01142aa8f0480fb000400982cb20920a5c03e40b58062213400088bd0072004c2b785d106ae21340f0855b09660edc1648297040601f434784cd0a1e4942018c84d0002004c0d7805306ae05ec0bb81ef006202d4239848d0596052406f88511476325485c81db0ab60984288982d10f251020edd52d2f0a00ea0a4c2cb06ae10e417340b583c200c42b785d106ae02d42ad84d501aa037c0f685ba816b05ec33783572a5a194401d80b501a306d417640b58ade174406f80cd09a616ec4148719078e5c7a02ec5d1059616f406682e6806305dc03e805d0d1e01142aa803080bb0edc02e407d876e1224022805d87e608dc83540318ade1744b7f85bd0052035426a4013835e00c402e805306ae22cc4588853147a27c400081d300fa004c13783b705920fdc1c580b5087e056c3588c6c816b09f432c40138002043ca71800103a602d46f8806906060edc00940b5975e19545d8407d86ea05ca02ec00106ae177404282cb05d2077ca9684610b2e166c41794270a0a47940ec4031a74e00c405a83c103bd00c69d3805d03fa06bc02983570176076c10c9023030603d424c841910a628f44f88a3319de313c52b8a351a2635f416982132ed235144368c672f52586459380310c5218b415d81490142085c03e857b27fa08744908aa9133626ec47686b508ba0694068854e843b0b2414b8517200601140ad8202842f060c07a890b121e248449791a284275ea46f882c919ed076e0038c1880bb4e9c824818100ba178c0ed81af2f8606cca968213008a154c367861906ae085c0348df12019085e16482ed01d6063cadf8390842754b482482c9052d076e02e83570302178c0d9952d0406412202ec67b0cfe01140ed805d183221e45bd83b707e6)) (q (ReplayFast.packedGroup 6 0xc4558bd301722cdc02481fd15f2126401188a917b6152c20c81c10da21cbc12f8b19002e0ce41d884f1123e227c16780a50122355c1ce404989324e3c00188a917b622ac5e981c103a616a458c804915f2018c1078bd6809302e459b84990b522f7c4378bd90da6016c397804901c65a3c7b840e3a71e000c45480b9166e12642d48bdb16322f7c4558bd310de2f6402d872f00922f5c36981c12eb21dcc3db889f0fde011403f802716a5016e9c7800311522f6c05c8b3709322f7c45581d317a621bc5ec86d3175e3c645e0805b0df6111cb4785770126271c5eb89af1eb5016e36981c10452016c3f4950f1ed102e69c7800311562f4c5ef84190382038c5d780b901d2526c2d440e9a71e000c20c80e30d961b4c0b982d31152070458c81f701d22e6c02580490f061d52074d38f00062f7c20c88ab17a6038c5d780b902e6070407485d30ea903a69c7800317be0e9c0718baf1156074c58c832d17a6460c03488a917b60a842a581bb02b6126401281f7083202e436586d3038221ac1a98b5301d202440948033034232fa094c96512be259c7ae8c4f13e24d8c17a81291d7107de196938f000622a45ed82a117be10644558bd301c62ebc05c81d3074e07043a3886310ca2e6c2a581bb02b6504403491828377484435b40e3a71e000c36580b301c606ea059c6d30e9204f40598fea83772be436586d3271e000c4548bdb11562f4c5ef8b1900420f8417e898b131a2e6c4a589ad1eba152c2bf40e38d961b4c9c7800302e60b4c4548bdb11562f4c20c81c115aa2c64071872f0e8e2f5c05981bb17362d4c01387b71d31038e36981c11da21c4411e80b300b607dc3f4814e815b28242e98453004a038c05641bb8da6012426241259d1237d2080cb19079e4e9c0b981d907ee102c20484070da601143f788a1016a2f7409e81011d3102d65c28803008a2d4c4268325118e21443528b53064a4e9c0ec87ef0a2e1d845ef8173163228d45198d13189e0bd41798091038a563c5eb81251a7606ec2558b9b28f202d423985bf0b5e1f2a05aca33189e2f5c51f88e124020bd451d8c9514ea05ac0e6804f006e06bc4da809d09be02d422488fe839b28fc47091db100e4c22092cb53064a0bcc0e682f5271e29d45e08125014612040ac8f60845707c459b422791364e9a112c5710d39088e03e8941039d088697f846705f508761a38de484330abc16242179fd201a4c2482c483fb0d7c0fe42138d0e229a102c56b2da5080e01c841083ff1df463290a083fb02146f240a58ad602920fbc7eb0ef507ce454800283df02141ad81bf1c9107b61a1822681d703ac074820506d5078660b899d180900be2b6802f1da1077e3e184dc83b707140e4c23d30f5070641b802f274d0456416882b289a43940428115198906d61d28be8830749a437240f581ea060c22f41b381ea060c2ae41af830603d427d41a381ea0a120cec0f50306113a0c9c0f503064d120bdc0f5030637720bbc183085d05c607a871a82df03d4aaf415f830603d40f94159830603d4a57414983060a0a0a3c0f503062bf2092c0f523a5047607a81c8822f060c07a94b6821b060cae340ff81ea060cb4e40f1830603d490540ef81ea4c62005c0f50306002a072c18301ea2b22070c0f503064a1206fc0f51579035607a89dc81a3060c55440cf830643d2066c183087503060c188d0816b060c4644081830603d461b407d830603d447e407b81ea060c490405f830603d446b405d830603d4479403f830603d401f405781ea2352028c0f511e1013e07a8c5e806f03d44764035830603d483e402f805e20dc8628002805f013c01b88b5107220ec01a882b2f3600bc73e8431106e000c416882910f20c0c09280450476572402885110076099403d983522660a3c8484051907220ec01a882b2f3600bc0928045047622d42188837105a20a40af8cc70eea139406c85c2809f00dc45a8839107600d4415979b005e39f42188837105a20a412e846700ae063c06c87750ffe331c8244037907620e401b8051106e013c001883d105a038402e4051809e20dc4618839107a20ec41b802f006e013c02887530006067402e4051809e20e441b8003107a583c41d8839005e0144a6286cb106e487418182350d56013c41e882d105225842f792f1076607a42fd8d2080bb21b41f14051809e20e441b8003107a583c415883b107200bc01b85db0b2a013c3658171106e20b490e830300be56b4083966306e5013e41d8839005e00dc3658171106e4874181804f116e01f2027c6cb107620e401780370bb601740288171106e020490e830329ee20b414b983507e6011427383cf009e000c41494c50c96462c3be886d18062fe42658b268103014441d8839005e00dc2ed805d0d96013c41b8003105a20a4993901b18de197c04094c5056a045c28a8879060653dc14b9835079e0fcc3fc804512de4b0c52d92fa810320dc41c883b005e00dc0b886cb116e020202ec82b0c8235c2028c837006e1b2c824883b107200bc45b817120e624fc03e40378d9620ec41c802f006e20ac12e882900a253149c281f709ca00ec41b9049023a0414393901680a300dc12e81b700ad00de02e86cb006e1e8cb68805d0d9602d4ad687b7106e000c41d883d107220b43b880c100a221b46018bcf175205bc75b8a768183) (q (ReplayFast.packedGroup 6 0x2f4c1508e63173602dc35688871d161edc0b986cb084602e61e78a12814b02940b980a917b601245ea878b001a2c647de928b0dc62cdc0d082c906be309a052c0a917b6003458c8b85054201245ea93a711562f4c5d781d3017202945cd40b98f16398c22b8583144902969d388ab03a602dc4e280a4816f05cc5c280a917b601245ea878b274e22ac5e9800d163229d452793cd11162cdc1ca82c906be12f41728bd7031e04341808b52814b4e9c45581d302e602a45ed804917aa1e2c0068b191f7a4a2c3718b3703420b241af82e900d2163a03ac6db0311008e16483950dc6068417586db010e0de4a808a36803321cc5ef400d801a01d406381d2801b02dc065800d15f202943a78bdb00922f543dd8bd706ce051403a861917be1e2c00c8e271cca2f0451389fb285500660068af9014a1d3c5ed804917aa07045ef878b00ea18c431788ad170a0d9c0a2854b0f762f5ca61861903d629d43db86cb0f861f0401180c3178211f405c866100f6045c4728e630032236a061d42b0db6206205cc54b08fa1ad469a84a502c2006402dc8e900f9008e0248bd50f1629d44f689ef1f7a27447ae86e11cc6111c08b942b2ff62f02006c0b7001a2cdc05d81c11e6e008c02d80b917be0f4c0eb83e6817301245ea835d028a070403a8619070e50ac5ef8bdb088e152c3c5886d0dc2055400189ff2b1626c417f405b8382003459b8f370176016c05c82bd178102e60248bd5001a2cdc1ae814500b62f5c5a980b700ea29d45ef862f0c620f4c45688a9170a2f6c0b4824b0a961e2c4f68a272356398c518811680b72f7c07193a6801b00345eb80d301722f0405b805b16a63cec061400d816e02e45e0807500922f540e083f917b603a400188ad17be2e1431786310f1600341a8814510e6389c18187b71e8a101c45381c50ca63c82006c3a7065e05a45e080bb14ea2d4c1ce810307b20f6c006898b144e109c14f8117019e1f04923400d9f7a24744e892b5019234c400640e9816e136c5cd81452a3e0d8c5a98f3b170902e603a861928563fa45ef844700d202e40248bd50f1621b43708003140222b44b48b85065e51f2061c129000502de3738bd280eb01d4054c8a9019502960e08367060901d65ef807501862f4a03ac0b7175e02a459b807517ae1cf40528a5313e22f6c0e086a501d22e141b188ad028a351c38e40e98d4a03a403acbdb00922f543c580a9166e02dc5d781c1109a29d44368003115622b45e98b85074e4f345278a5114aa35247de8963140e3d7447092b50dc2077c223813117363f740a294b12a3e0c5c57c8b5328fa498482a8075033a0f6c33b808082632f6c0248bd510da000c4558bd30f1629d47fd8e6502622f643db8bc1285602f410197cd0a0a3b720a2c1c1109a2e6c7ee906882631e2c0a38e5b14ee05840b380d7809e06ba05ec56b0b8a50ac52c864c815302dc5d7804917aa07041ae8f37173602a41c3856b01ae351c5ef8bdb17a621b400188ad170a02f47bd8af902ca564404296a50422143c326813105d902f64f689eb1f7a35246b29337213206841ca984c81530fe40638bc117be02f45c288ad015102f65ed80bd01d32f5c20c88c301c704f486440bd838202dc5d78f3717362f4c2a5804917aa29d423e84db000622b45ef8b850f163d247868661035e038c57c80850179038e3c581690ebe051c14f8d7d1a92396c99b83ab009d02e605c8bda816f03a45ef80c717a602dc57c804917aa07043c5946d29862e6a063c8ab019502de5ef80c7166e01245ea81c101c62e6c6b485e10b9e2f4c5e080a9115a22a45c28bdb02b62f5c0a287651d7e21cc5a989ed0606101c4e880b6828b1e2c0b48a750cc205144f68a27149e1adc0ef933725720eac06741458cc21e2c05d8a751f7a27144e88a070dc615e40d0806900da5b845a9822f028a037a0adc0a9025304f436540e381c603a61fc8bda81c701245ea84570b0627ac3738bd3274e3dec2b140cb81522f7a063cbdf00f215e44e28a4f014a02e643681f2814b01245ea8bdb0f1621b49e685668093012402dc501170901260e0884d271e000c45588a901722cdc0248b9b0e8e29e4052802100b63f74232821480b74e3c00188a9014a070405c8b3700922e6c53c80210e8e22ac063886701c6111c02d80ca81c729d49c7800317be22ac5e988a917b6070405c8b3700922e6c53c8af9014a2c640e98baf018e0d1c5a9857706720a840b489cb1a2623844f5912d02c60ff455b86b70752033a065cd630df6135c0658de30f61032e37d84d709a61e948f740c7a71e000c4558bd301722cdc0248b9b175e074c3a3805b0d96031c689819b0aee05cc034844705921bec17383bf2565031e0248b9b0e8e418c5e0938f000622ac5e981c101722cdc53c8af903a6029458c833911522f6c150816917be29d44c489eb225a058ca8686b730c60e541d483cf019e2adc0638b52814b070405c8b3700922e6c53c835d1e6e60f202dc6d30d95012605c8b371cf24e3c00188a917b6016c5eb88ab17a602e459b804903fa2be40b48b19002e0ce405280e316a61bac1028bc1217626cc49180cb00d20872071c339002e0a8458b81cb178207e42b58184814b02e459b804903fa2be458c8017271e000c4548bdb00b62f5c5ef843d16a62c5c0e58bc128f6123c181405ba71e) (ReplayFast.packedGroup 6 0x24244a888e1144e26dc6bd8e2100e5024e0008059179e22ac08780150ea62c9c3a68c11115a2e4c150803916c21cec601874717f22fb43db87f10fde3aec0228a0b141a281c09a890912a2238451389b71af601ce40788e507b2150c03d405990ca00543a98b270e9a30444568b93054200e45b0873b18061d1c5fc88ab17da0004039803301520b241b8809303a62ef43db8ebb2d06053450286df0342344c02c40a996c22e4c19081cb06064b2ca0c409380020b2436d823d14263ba40a787750516138c8698e6d033d00ce5938b6117260c846088c0303962fe45418b45195a5b2c97083750ff625244a389791afa36046658c4f1dbe00cc16e870d05ee1e341d2844100c20472039c0150b9e1d4c593803916c222b45c983210e9a3044150873b1806072c3a38bf911562fb4000800d160e047c04187b70152024c5a28cad00e614ec4a48bbd0ad6205a054cb9316c20c0ca0c83d10a11024e0908075877e01d2041cb07164e2e4c1508b6118062fe475d84f3029a28345bd8cad11c216040904063979e043c5938b6117260c840e58bed15062c1c08f8137267610a431084f713a6275c2a1894d12ea4e8c0d94039915a1b2c00a800110ca1d1c3a6802702e600042038f450db6423c80b84c50246299a013c001058e5d9401c8e6705d2009c09684071aae4ebc80b4039aeca20bc0c7818d29ae227c3bd87750a0e149a013c82f058e000473382e9025a587c92783c928721fbc12b8f42804b005c1ef8b7a802f2e4c5938b45065a2fe465682a106ea0e5c520860312ca36041ea894d131201ec0fd912d246500564548015017e2fe400b8c11175222ac5f68b0703c6000400681d902e622b45c9811f004a009c3db80390b161ad425589ed018625bc10197cd00c6562c450823b27e61ddc282864c80c71edc0e0908b26f235d41e78b6101220c8c17a4039804e1edc00088ab1752078c00a8b07002e02fc456811f004a2e4c0b9800d0382194c2fb908b26f20dec1e78b6113da0c8c4e2896f090a0bd48a184aa804f00044558ba903c62fb400a8b07002e304405f8bf9115a047c01287051726018c593800d004e194c2fb837b007227b42558a0719ae5482013c00102e600340e0858b0d6a12ac4f685c50ad6281c38484732a4206a42dd8697071202c2012cbed021e04945e740178002076445680170c32300c0128015017e2fe460888ab00021b5c09e87e914ba2064a15810e802f300c3658015160e2ea4455801713de22b41bd4017827a2c9c00b8c111156078c4a689af094a11cc1e581c5115a0f945c9402598222ea400a80bf17f222ac58381e30002074c5de84850736271c64389af1c164554605813d164d005605b8c11175222ac5f6800115060094601801503a62ef4013808317f212146f6829b1a261e344f580f48107009c3db86cb004a300c5d488ab17da3044000800d002a2ef41c78bcf0da6039c06d4027804a300c5d488ab17da3044000800d002a2ef41c78bcf03a6078c013803997522fe4242839b1bda0a6c4e3878d1eba4d8c089402797521064455802717d9005600a86ca804f02cc0568b27004e2d8200ac025002a020c36d80391032086423640399156000405e942b00721414be687732eb21fbcac58045015635d2041c015004a106445580b3015a07f43698b451e0e0b44b6540158bbe2ea46088025180622ac5f6841903c60004006810f179e5ffc09293ab02ce05844e789d313a235f47ae89af192a27b47ad84a525ee44dc22380150c3205942c88b45105e020c059812b0e022c9c0c78f9326c5020e6018a8317f2342c95a80d6804b22ac5f68c1108322ea40f180010382031c3dd80a90bbe2c9c0128bf902ca2d1465682ad18161b5c3f4881901963f143be80930eea034ca15808281a71fa436b80010a0a052c0ca919c81071b5c2cd8083032a08cc01d872b09c61242065cc1117da0ab460586d7065a289c4a5896313a24b8452081c516f61cac23984c3021e3b9a063c0c702522c9a063cba911562fb45de800103a630440f180a917f212141cd89c7190e3d744d78e0b1f8a4d8c2508c0b0efa1edc23986d704d502fe0598b2711562c1c4568b93023e02a4031c33911562fb45d48c1103c600040068c0300c608fc30c81d3179e085ca15891f088e5eba05bc8ad172502a600080a90d9502ce3a480b71d9e2c1c0598bbd115600040e988ad17da003473c8b452afe344c4f588a906f502de00080b3175222ac5f681d3021e04a4b9089d113da3ae454a40b381661b2a00ec32f03d612644558bed000200340e98bbd25a201e4abf810f0cae196c05f89cb20a60074470835111ca2d8455b807a81531b4c39787e92232273498e942f0ee50296385945b24d101261ab85f0804700344278bdc801b2f7c9d388ad274e1b2c05488ab17b62f4c0068b19170a0a840b980a515f2008c4f293ad2449008e0b980a917b601245ea878b274e22ac0068b19131626247de89c5251635243718b3703420b240118baf03a6222cbdd8578804702a45ed800d16322e1415093a711562f4c0248bd50f1626347ae8e6317363f1429e8e8b0f6e262c7de86e1088e4a2c59b89891a922744052802102e61b2c4268fdd0046133c44584730c321a9c2d0942b17810296052898b001a2c645c280a917b601245ea878b274e22ac0528a271f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec7ae8573064a030c064886d25720ea45f0803100f202da064c325015a002a063c63526024cda061ca3319de28ec7ae919f294240049494031907e1e2c000886f1bf62f645cd803108161a24b9340bf801a2f741928573037e0ba41728069072a37c42bd8079088e345c5eb40bd8592223442184070686348c18690090d0e071481980b681730bbc38280330f3902de602800117ad02c65ea800117f502b605182f50286493202dc2d130f900860568020805722c49d340218e621b4402d93390bba11946eb8d9f0042290c3d7879f0372063c0c681911b963b8c0158599284e4a72015d10f01b20e42010c0210e6202c2010c7310da2016c99c85dd004211941338dd71b3e06340c78191005662ac49c8e3880571cc4368805b2672176cac384651b3e00ac05b87250916053a05bc7eb106a143438f84d080b720ac2b693a70e62016c0ec40b3a5660762058c4650372375a056c6d508f502a601f9594813b1b5cb3d4093963200045944089809e21c453a40838106189c3128a71009d020e53a8baf0c66013a03cc883001a2f74428887316da28ec7ae81df147e238464a8baf0c6a18cc53a90cb274e01dc0258055009e02e490040558e0a06bc040880b0a3205aa025ca3f11c228cc62783db011e108200ecbaf0c6618d444190cb274e074c0368187001a2f744298a3b1eba32546c0804b1166015403b857519362c646be86e117aa00741f4883f148e0404109401d801a2f744298a3f11c228ec7ae8baf0c6a18cc47d8a7503be020c3e08079048e38b4044801c80f329d45d786330c6a01e2044c41f0272109a041d45b00f34d24028407794ea1edc3f487f10fde0fa40228709026a202c4068519022d01b645793a680bf00345ee8baf00f2344c19b8d810af2012e44382da800b0cec42882a1147e2384036833b0542214451f88e1001228ec7ae800511063a2a004c3ab2f81001619d885114763d7400482a1129a001451f88e1009604e4443842680131e443384005800a00240fd404b84f20f3c19d8851147e238451d894d1eba0a8447d887100ee00fc02e805f00f6260c49889bf10e600dc3c983a91f8a21bc43684270a9a05ec1f7816d0396012a03bc1d30a4a1f043e285230f7a0fa433e8f6101125c9c3418bc080e70cec4288a3f11c20a84036c887083d018e027817480b305b4213404b867e456a01cc181068a0edc1f888bb057d00ce0f4828b051a284a00bc7e90fba5c9a00ac015002e0ef2013c1d70391007600e816c804b017c4df401d80ba24c200bc015274e0054b23802f0d95005600088ab002a01cc00b801d00721b2c095804a803b005c00a80730072000436580e70095005e45486cb00e6300c01c8015093222ac5f68c1100da1edc3e087c3003a22b400b906306a20d1c0124017802a00e4039801d015a22b46018c1100da1f0c3e087b7093222ac5f681c1004e176ca8f8da50042005c5bd937921ee125c2c6402791562fb400a8039003a02b458380010d96043c4568b9303a62ef49688b45068e009a00ec015115600045b08033160e00742e785db00b22f3a00ec033160e304403686cb00720054000800d1156070443588ad062e2e4c08f80631a222d1400e808300ee05ca041c11f17262c1c5b08bed1506043c5e781372676188421489d7101223840bb407783821322031c073038200e44568b9310d600cc5838c0316c22fe460886cb002a22ac5f68001001a2c9c010806306d2072c1bf80a908e60484386839528ea2832019c073007200540e0803280db01cc01c8015038201b403b8b070067179ca61886b115a0d7c0194077982201b403b80bb11561b2c456811f00e600545f68083172600e4831835d168a00742b58b610382024c2398d0b141a238470c8ed116f5024e2e780bb03823cfc66a8697016101de5b08bf900e6300c4558bed000200340878bcf2676026c4e789d313ae27446be8f5d192a248c4f691511d76082403b805983a6016203bcb2701762fe400a84991156070479b88ad168a1ed408f92b502220322036cbf900e6300c60886cb007200544558001038222b45c980930f1e1e3404e810f179e02b4583806d0bb6547c7ba8da500420c242398f250b1a553c1e784070c0501b65e7810f17da2a0c0e98bbd1eea120475f89ed138a281c0cd807700da0472056c1c10bce222204ec03917f21b2c00a88ab0002418c18b835306a20d1c5838b45195a02740e98bbd089a0b0204ec1c10ad63e82049c8ad1726304400a809d0b9e024a04ec039115a00540e084af1b4a2292049c07318062f3c4558001021e00545f6800d0bb6179c7ba81d3177a2c1c2418ebf13da27bc4e289d11eba066c9d28077029101ce00a803903821b2c02dc0010dae1fa43918721091606540a7405991562fb4000800d0a4202da01cc0150e8e1d3402c90a10e76300c3a98c11007222b454440598002003402c8bcf1156043c43280150ea62c9c01c8b61115a2e4c190874d18220a8439d8c0303961d1c5fc8bed150600cc05482c900e61f043e1805b0e1a1204049898b130e252c4e892e1136e068447288e705d2033403d8069013a03e447b4093802a1cec601874d182222ac5f6874717f21d4c593803916c222b45c98033012602a405c8d7a80b70c845058a0d1212254447089b71c42016a039c32105423aec5058a0d140e) (ReplayFast.packedGroup 6 0xcf45a98af901da07b436a8bc11736121c3a287331b822f6c5eb8447208249fc5ec4053811e008c01c800d17ba02945a9832500a601bc5c240bd818e28d2052c08f004600e40068bdd109e28ec64a80bd07a5007600e8c87001501be5cd88bb08ae2f6c3c58df8807300345ee8b19067e0cec1948af9170a00e45a94023801a2f740378b1906762e140478023012b0edc84c4023811e00345ee806f16320ca45a982c7067e2be45e9831705ce13ac0348baf033634e4011406f801a023c5ee806f17aa02945a98325012a2e12052c08f00de2f540068bdd014a2ebc0e994d900d236fa04ad05b2131014e0068bdd064a0cac5c2805315f101be0068bdd17a602945d781d3011e0c5c4278a3319de01bc192833d10e62d4c57c8b6d058e036c3c58bdb274e101c4219789012a0c3c3298f151781036e4278a351a2604cc73b83950342324a037cbd3001a02945d78bdd109e28d468981d3011e0b4c5c280db026639dc2c1824d00dd036e3c580d580562f6a052c00d011e2f740528b53064a0cac5c28af921ca05ca052c08f001a2f7416380d517b6213c51a8d7d01b62be4052909681b7023c0f78f9b01b332345ea40d5811e0b1c0068bdd00562e1419e80f315f102960478317001a2f7419e80a51709033e84c808f062e00345ee80a5a0b636c40538bd4811f2cdc0068bdd066e2be418f8b5306622e1418b808f1026425a047c1d9001a2f745e0833715f20c7c5a9833516320cc45c2831721324e9c1f882cd10860ddc6c98ff3109e02440228a330f8e553a00dc3ab0836013c27a8810801700346d98bdc801300345ee878b185228d46be808f0dc628ec7ae8c950cee627c5198c4f1a920c941778a7500123f14408829f0016403c99b93cd08362cdc0d5801b05ea24cc57c809700f5002e3c58c29146a35f43718a3b313e32547ae8d49064a0294443804b00aa002c26340a58f164cdc9e683ab02dd00260068bdd0f1630a451a8d7d011e1b8c51d8f5d192a19dc370989f1466313c6a4832514ea13d4004933725724f341d5816f009e32041ed808080131e2c0068bdd185228d46be808f0dc213d43718a3b313e28fc4708c951eba0c94443804b00aa24d44ca800b014a01e44048573084e00243568636801730a451d8f5d0f16325433b8a33189e28d46be8325256a1c4c08d800a811f00345ee8c2914763d7451a8d491afa29d4192878b011e516c406924705321b8c37080d909ea2cdc1d38713279a012c07f811b019e035206cc803001a2f743c5887316da2f5c6148a3b1eba023c406829928b603645198c4f146a35f419284190dc6432c9d387e901b5023e0068bdd185228ec7ae878b011e1474408829f14ea21cc3e28be10f7a2f6401e87b701b22f5c5198c4f146a35246be8b6d064a106440186e30dc2036c59b8713279a03fc08d900f01aa1a9446340db907e1b5c16982c9035624cc49e81d105e60f3c453902104761a1c46340d9801a2f746148a3b1eba1e2c7458fc50a3a023e0068bdd10de21b46148a3f11c228cc6278a3b1eba0c943c592f90faa05ec510808f07b6251421282f30542074200dc1a1001a21cc5b682c908320e5400d8baf01e65372066caf9001a2f745c2824516a60cac16480991a7e0bac58c941326261edc7888c8f073901be53a8baf03a611644398579023203ba035c74b0da6103a030c2a1053200345ee8dc91466313c51d8c95034229d4066806100de01ac2be8af917360a8458c801f052628cc6278a3b192a28d46be800d17ba29d43858709038a120c1b7821b0e960d3c5ea8b530096038408b81a323324a4a066d7750e161c2406f80cd1c464dc206bc00d10a62f72069c8bb170902ee0068bdd0176293c6b6899110a630a457c833b16a603dc58c40bb801a2f7431980bb166e0cc49e6885309fa3d4205dc00d17ba21cc5b682c901760cec192833d16322d4c57c912f080e4e9a05dc87316da4e9c0068bdd10a628d468986331be201a4420888d09de50f41648127016209ec53990ca816f18cc1988d2510a613f4baf8a34803702ec169824d001a2f7453a878b109e28d451d8d13018e3d744a68b9b024e034c5a98013016e2e141d58037009e2864473801b01ae3a2c7e28e9d10de21b428e922703961f5206bc127049a05ba069c00d17ba213c51a8d13072a06841a282ed00d2221c2bc40cb801a2f740658b3705ae221c6f840cb970a09340068bdd10a228d40638b9b1a260bbc53a82d300262be4124812710e603ba063c78b276902de1778d7d001a2f7418f832b064a2cdc57c8b85002637ec5cd40ad801a2f745e0884f146a344c093878b0ae629d419480ad000a18d45c28e75001a2f7419482ef109e28f46bb8a3319de313c51a8d7d14ea06940d38b371bf61b845cd84510aea004c0af93c315f102b6194884f146a344c0938a3319de313c6a4878b0aee15e473b888b08a204640d280ad02bd00760068bdd0f162f044278a351a9221cc5b68d13018e049c5198cef14763d742b9801d067600147458df10aee39dc3db93a708a203949bc8653235d00760068bdd0f16213c51a8d13163200741ca83a7166e0d0c44385791c7e39da00ecb19001a2f744278a351a9221cc5b68a3b192a15cc099888b10da1b8c5e9867d017a2cdc198801c806300345ee8023146a344c6a480c70f1635f40938a33189e)) (q (ReplayFast.packedGroup 6 0x1c200dc06f001a2f7400580bd109d003e5ef800f001a2f7400581dd170a01bc2b986a514ea008c4298a35146628fc6898c4f11c24c0c900801d16a6006c59b8adb016e017cab680393131006e0068bdd001601bc01181dd170a2f04429801d16a621cc5b693a7111a28fc4708a3319de28ec4a68a351a26006c5ea800f0d4a0b240188b19054201ccac6886f0af20e545ec806905d606840fa81c50396071c5eb883f07961fa423981e70b4a3d8428b814102b100c60068bdd001601bc01181dd170a2f04429801d16a621cc5b682c91466313c51a8d1300362f5400780bf06b6321457c401da74e4324037800f004607745c2800d17ba002c4298a3f11c2480451a8d13260615cc00f86a514ea21cc5b6937908da04d400e8b37016e017c031956c803b4324421800b0ae60892007c06f001607745c28bdf001e2f5400dc01d00122d4a007c6dd001a2f740058bc103ba2e1403780a510a628cc677801b100622fc5ef8a3b192a3d7451a8d13003e1a94439800f16da00f41ec829904f209d45a9880f2f7a20349bc930517b2220c3f48d2517ae5dd4387820108ba082c2a6401b827e050c2d1400f801e2f7c0378803001a077445f8873111a002c5ee8b85178202944298a3f11c228cc67785730d4a29d444186330186020403d8159015224ac7468635022e020c1d48058801f01bc401800d03ba22fc5ef800b17ba2e140528853147632547ae8a351a920f3c00f8a751a4a21bc5ec972717ae003c3be888b00aa0ea400d400f97be00340ee8bdd170a002c0528853146a3524692844710de2f64369800f1ee22cda007d3cd19223e42005d38f17c2002c4578bda801707745c28bdf00322db44378bd900da2d4c0048bd5001620cc416903680172f7c0ee8b8500a62cdc5d7800f001a2f744288a3510de2f640368b5300122f543698a3f11c228cc6278d81271e2f8400f8f071782002c5eb9727079e0372005c00d17ba002c5cd81dd170a014c59b8bdf074e2ebc007885100da2d4c0258a351b0251f49ea8a33189e28ec64a8f5d271e1a9453a8031058605642a087c100c2203a036cbdf175e003c0068bdd00162e6c428886f17b228ec64a801916da4e3c5f0801f013e4de45e087b70fd21e6a035c4730d85014e5d7800f001a2f740298bd510a228ec64a806f00162e6c5d7938f17c2007c0ee8b8517be05cc0048b53013e4de403e8bc10f6e1e6a029cbaf02e60764164805325660efc043890280a71b4c1648baf004206e438082eb08ce021c0424021a87a119c7b8400f83ba2e140068bdd0662014a005cbaf00422f5c005806f03ba2d4c2ea800f17c201b423f800d17ba07745c2832510a228cc62787b70f722f640508bc10f861f0451f88e10baa1a9450983cf015a028c04d807b12562f7c00481cd17aa05b403580b92ada2cda056ca33189e00345ee81dd1fb62e12050c00d17ba07745c28325003e210469d84ed114e02440a98e55008a10245b6406d801a2f740ee8b85064a214451d8c951d762c640ee8b850baa2f7c0ec800900d62f52007c00d17ba2e145a9832510a228cc6278a5707321efc0078d0305ea0b7c2cf8bc08017008403680a103b200345ee8bd517ae2f6c0ee8b8505de007c5ef80230f16002c4368f5d192a627c5f0867710e62db49bc87b708da33a44ce8135044502865d780a1015a1e9c132825917be2f6443a8be110e60c045b640ad975e00840368bdb01421df42328bd703ba2e142ea93d301f6166c58c80ad166e021c05940ad801a2f7400c8dc916da28ec7ae97e91d162f643db87bf07be2f82050c465001a2f742ea81dd170a02b49e980fb0c72166c58c882f00d20cec38081a103722cdc6e48a3501422f7a056c465036e50b2050c3a729d9023e4378bde804301b4010807d111a00340ee88be80fb007c5f08bdf10e62db49bc87e903b100860ee8b8516a62ebc0108bd517be0024037c06d17b5007e036801f01ae2f840478bdf10e62db41ef81d8806333bc902847d1886169c3e08170803f07745c2865301a6035c5f0868716a6007c5cd8bc1001a2f741928857146633bc902826914ea3d84926847901460284060807c803f00345ee81dd170a2d4c19280d717c21a243438bdb01a62f04067808f0ca62f7c0378a3b146621cc64a8cef16da00245ea8031105e20ac4198e8d15f21afc35e80ad175e3d84239801f0a5a2c645eb966f22d22f62056c17d046e13fa018c1dd170a2f6c5a98bdf00122f5401885d50d76469a018cb5317be00345ee8bdb03ba2e14192806f10e62db45198cef146a344c0698bc10ca62ebc7468f61249a2be423980910bc6036c35f86c1003e2c6400280ad10de15e45ea8bd900d21b4cb3d84ba803f178c0ee8b850062007c5ea874b09a9036e06b889917c1014e0298b3681af21d45ec887916da023c0678a1281a71a0c06340cf9142031e9c78be0814b008c5ef408f913a4e9a046c151202d0216c1f84e880df008c06b405797822d4c7468af88073015c4984023801a2f7418b808f004600e45d78053170a01bc58c833f06522be45a980850bb2045440e82c7011a06347ff406f80de2f6c0478039175e014c0678b8480df023c0118039175e034c029c00d17ba0cec192833d16322d4c0cc8af8807305cc011808f062e00345ee82c90072014c5ea81bf20b60ba45c28069064a) (q (ReplayFast.packedGroup 6 0x1f043e1813b07ba034200fc00d17ba00145e98013166e006c5d7802903a621bc5ec80211632007c1ca886d17c20fdc51b401f94ea00345ee800517a600a40118851146a081c0278d13234228f44f88a3b192a3604382804102660b6400f8193088205aa014c3ad0f2604ca010c00d17ba004c59b8023000a214451a8bd300362ebc4378bd92aea4e9c1fb81eb040e360453a8051126e06b4c1c82d8803f1f04078401d8a9247e200dc00f2195004e0068bdd17be008c00f88531466004c5eb802102e60074872801b163200a442093a680532d4c0e58af9189e38ac5e0401b803a00ac5ed8173004220b45ef800d17ba008c4298a351afa006c5ec822101b2026200ec02b17b605cc1ba802100262f5c5ef800d17ba008c00f8853146633bc6278a351afa2d4c20c800517a62ebc0148bd520b62c640e593a710822f0400e9637213a151c01a82f8804300ac5ed817300262f5c5ef800d17ba008c00f88531466313c51a8d7d16a6006c5ec8419076e00840188bd510da35940148be103422ebc02480cc80630b245394029804600345ee800517a61e2c6b280cb026500861db82c917be00345ee802310a628d46be801b17b200140078baf03a637c403482eb04f60362009c0d5274e001400b81d317be00345ee8023003e214c51e89f1146633bc6278b5300362f645e980210052071477597270ca6015c75c8013173500a600f8bdf001a2f740118853146a344c00b8baf000a2f4c010819b00d22f0441f801b17b21fa404a86d7146633bc1e5872308e63d84748822f0ca6024400983572e4e17a4aa084332329008641f8005002e074c00d8bd90dae2f7c0068bdd0046007c4298a3d13e228cc6278b5317a600a45cd8eb90ca65c9c2008eeb07fe07142018044803f4e9c421849502e500761db82c9004600140068bdd06ae43941738baf03a63a8a00dc76103b1005e0ec800fa74e005c0078bd7001a2f745ef802310a600665198c4f146a36045ef8023001a2f741e786db02e6101c1fb8b53170a5bbc1798b19038a016c0d081b10455005e9d38017105a00345ee801917aa003c5eb8bdf0046214451d8c95146a35f40b98a130f6e1f643858bdb191a076a00bc00d17ba00645ea800f17ae2f7c01188511476325451a8d7d002e1b6c9d388a70f6e1f643858bdb038a35940d0805b213100660b980190db600345ee82d1142608f451b901708da0e5409195c32566021423380210e022cdc0d0818d27aa0ac45a94019801e1b6c8838b6d142628dc80b812302164acc04292e708ce20541064017802e28dc80b81512949005e00b800f000a006444e853925ce1a7a00cc7d921f62f8200bca1302e5003e9d3847f0fd220fc36d8005001a284c774823d07ee595c3ba86071036231a005ca1303b1002600c8b6d080e023c5ec87e91425001600780c7001201345ef800f0012002c57c80c7001a2f740ee8b85000a2cdc00c8b6d003e0fac2e6812f105e2d4c19888511466313c51a8d8110de07c45ec81a12e4e34f402d4009801a2f740ee8b8500de001459b801916da031c00788410662214451d8c95146a360400f8bd7002e2d4c0058af90b9a2f7c004886f28fa07c45ea8bd900d20684018801b114e11b4055817901d6016a00dc005166e005c5a981dd170a00345ee833100de214400f800f00322db40638bdf00122f541d38841147e23841e784090816563405a400b800a2cdc0068bdd03ba2e1400594a717bd005e0068bdd03ba2e140058005166e0cc44288a3500322db40078573059a2f7c00e80f700be2be2002c47f000a006c00b800d17ba07745c28b19067601bc4288a3b192a2d4c5eb966f17b200cc5ef80090f3a2f52002c005011e2f62002cbdf0592003c00b8b5300362c64037800b0ae6007c0ee8b85001a2f74002800917aa1e7411e8039094e471cae187e2807307745c2800d17ba006c58c833b00de002c4288a3b129a071474e86d7054215cc5cd8f391ea61c5c24f80fd0ee9005e00d800f003e0b1c5ef886f17b2007400b93a6803b00345ee81dd170a2c6419d885110de2f644398b6d14763254007801f17ae21b45f093790f6e11b4709939e8037006c5eb800d17ba07745c2806f003e2f7c011801d17aa0024439886d16a62db45f0834326f23d143db986e803b00345ee800b17be008c4288a3b192a006c5eb800f037e00745cd85c90e9621cc5b68031184a111c2318fad114500c6007806f003e20a441786d300d616d200ec1bf001a2f74037800b17be00743be878117b21b4c3808447272500760068bdd00de2f7c011885114763d7400d8bd710e600e402587b917b21b4c018801c809707745c2800b001a2f740378bdf0046214451a801b17ae28ec7ae800f01763254689880b009607745c2800b001a2f740378bdf0046214451a8d49007a21cc5b68a3b192a3d742b9801f274e0764443807726f201e45a9404b840205aa01ec6350756222a018cb6d00de1edc3dc8bd90f4a3a6200ec00d17ba07745c2806f00162f7c011885110e62db400780bb037e28f46bb81eb0ae629d4451943f00d20d0c1ad8b5315f2022c351801d022e00c41138470807315043e0880a806300345ee806f17be008c428887316da28ec7ae880d0f6e07640808a12803b057404b80c48037003c0058573003e065c5cd8bdf00362f543688d17197a) (ReplayFast.packedGroup 5 0x30545a28b61002a214a00bc00b08ea21b40de8003172a2d1c6148015946634cc6278c688027000482480130c2608f463294270cc9004e000876d2091003e005860500024124083810518323054168823d0db63ba463295ad0a26509c608803b306a098c69081c5008632e429f8c028017002c18188730029002e365800f0316002a007c02f0017002c002400d88da4d1a005c8710029002636d805a8007000c60b400597be001400b801b10064e9c00c884316a621045e0800517a600345ee802300162e144298a3319de151c0048bd7189e0b0c51d8c95146a35246be8829001e2cdc43790cb10da337403d803f1266266c50f87d32c661c2cbba8a77163200845ea92b9003e06ac0c186e30026116a00dc005001a002c4634019a74e432c006800500164d4c00d800917ae42640078b3705924e9c8658023001a2f740028bd300162e1400c8135191e102c5e081d510a6194c4b588c7146628f4750943d1006313c67789f115f213bc6fa85a10d5e01fc2418b530a9e0b0c012401b800a005e00b81d28033006400d8bae803300a400c8044805342649d38821219500662b9800f166e432c00c822480431e7c53d401f80f626ec040800b170a00145e98023001a2f744298a3d13e228d46a48d1319064ae4882806702ce022200cc023001a2f74429800917ae4e9c86586950032553a004d3a72196002c5c28005001a2f74004883f0fd22d4c00b8baf03a630a451a8d13003e00840158029077100ae010800d17ba4e9c0048b5300162e140028017175e30a451a8d1303a6432c3f4883f2132011c0228029918e15dc22386d70ce62e6c6418bd50e5a0832010c00d17ba4e9c0048b5300162e140028bd3002e2ebc6148a3d13e228cc6778a351a26074c86587e90dae20fc84c8c8f0816075432988c70d5e05fc239820121b22e6a00fd3a7219620fc84c800f013a2cda007d0cb000a007c00781d2803f007c0058b85074e008c0068bdd000a2f4c6998853146a35249e6824f147e238451e89f1147632549d390cb10e621b453a87b70fd21f642368bd717b604d43c5879126de05ac385902900f601744998037130206b40da81cb07dd007e865909900162e140068bdd0046214c51a8d49279a1df400ec6db1d31004e3ca8bde80172f7c8658bdf00262f5c005887316da4e9c1fb972680172f7c8658bdf001621cc5b681570119002e9d38bdf10e6004c5eb800b0d2a21145ef8b6d043e3b2c25a400b800a2f7c34c875110e62db41fb800a80272f7c84b93a7088a0034002802317ba004c59b841917a6214451a8a3b147a344c7ae89f100362ebc0e98207003e152400e86af0d6e)))) (q (q (ReplayFast.packedGroup 4 0xb444368011002a001c45e800d0db65e6c02280a721c1004608381050022005a007c013000241241688107020a003c00c801783861bc430680168033004c00780012092041cad6800d0db60b4408285f5002a001c00b877d0ed2183cab28539050253e42e140178db65ff49c2803b008a255487040078002412400981072b5a003411e860d03fe001a006c00b2d3d001e2fa80150002412400981072b5a061c36d82d1000e21b44278a3b1cee32540d0800921c207140228d951972300a003c5f5002a00048248013020e56b40c3856f0ada1edc1688c19000e2efc5e88b95109e33a4ad98a35147628cc04981a11afa35247ae8c4f0856009c178803d28b6145c0648a648007002c12e80012092004c08395ad0f6e0b442fa800f284e5f344368a3704c6000c003800d0012009c5ca81c503ca024c19d81e0802b2fe443680b080270004824866500260004824801710da006c03a80012092004c00b886d00360e54168901700320f3c00a401b8002001a00bc0010036004c8248075002d006e009800120926164a7b401780260004824801700333ba480b84e72ad1005e1ca800120920b4403280158002412436d823d0029004e000904905a2004c27284e70ede1dc43b48393072259141e78663072a50f40228405002b002c23a8001002e) (ReplayFast.packedGroup 3 0x300c60a87d9030e11b409a87b710fe4e3c0578bcf000e267451d8a33147e071464a8cef11c23ffc66e8b9326de00fc05489432b1a073a004c00b0f6e3054421830f02120c52003c00b000a21c44298c148007002c000800510e205cc9d383df16c2305450983f717260c94774823d0db6053c29783cf003a000c01690150795000e0058001274e05cc1fb800510e230545c98325079e1df45fc8c29146a28cc6be8c4f0dc60bcc0d081c50011000600090490026041c168823d0db6000c3bd9021003a44cc27386632ad21052001c0012092004c11e80070c0a000c6324007801600048248013020e56b40c3800f0bea)) (q (ReplayFast.packedGroup 2 0x1c0078383001600049d38003000a21c43f48c030f6e305442a9313133a28d459381c51b02067c0d081b105b22d12007c00102e64e9c001960108d90036000817305a24e9c001846d047a570a003c001000a21c49d380030fd2300c0b9846d08162d84004800b00024e9c002887116c2210c1ca80030fd2) (q (ReplayFast.packedGroup 1 0x5cc001846d081628dc005800d000205cc168800510e24e9c00187e9180611b42058c15000e00245b08325063e2e4c1db8b44800f0e54000817305a2) (ReplayFast.packedGroup 0 0x1b2c36d8001274e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h81 h122 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z2858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z3783,Z982,Z982⟩,⟨Z1570,Z4155,Z1570,Z1570⟩,Z2307⟩,⟨⟨Z459,(R u61 Z3129 61),Z459,Z459⟩,⟨(R u71 Z1144 71),Z3933,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2413⟩,⟨⟨Z609,Z3388,Z609,Z609⟩,⟨Z1354,Z4027,Z1354,Z1354⟩,(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨Z784,Z3610,Z784,Z784⟩,⟨Z1460,Z4091,Z1460,Z1460⟩,Z2145,Z2755⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u128 Z2902 128),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1001,Z3825,Z1001,Z1001⟩,(R Z1610 u64 64),Z2333⟩,⟨⟨Z490,(R u128 Z3247 128),Z490,Z490⟩,⟨Z1181,(R Z3975 u126 126),Z1181,Z1181⟩,(R (R Z1820 u44 44) u52 52),Z2433⟩,⟨⟨(R u70 Z664 70),Z3437,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4043,Z1380,Z1380⟩,(R u7 Z1976 7),Z2641⟩,⟨⟨Z845,Z3641,Z845,Z845⟩,⟨Z1488,Z4107,Z1488,Z1488⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2782⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z3037 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z3866,Z1057,Z1057⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z538,(R u128 (R Z3313 u126 126) 128),Z538,Z538⟩,⟨Z1213,Z3994,Z1213,Z1213⟩,Z1839,(R u128 Z2471 128)⟩,⟨⟨(R u7 Z704 7),Z3501,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1402,Z4059,Z1402,Z1402⟩,Z2017,Z2684⟩,⟨⟨Z889,Z3707,Z889,Z889⟩,⟨Z1518,Z4123,Z1518,Z1518⟩,Z2250,Z2812⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3087,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z3900,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,Z2389⟩,⟨⟨Z566,Z3339,Z566,Z566⟩,⟨(R Z1295 u58 58),(R Z4011 u126 126),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z749,Z3564,Z749,Z749⟩,⟨Z1418,(R Z4075 u126 126),Z1418,Z1418⟩,Z2059,Z2700⟩,⟨⟨(R u81 Z935 81),Z3750,(R u81 Z935 81),(R u81 Z935 81)⟩,⟨Z1544,Z4139,Z1544,Z1544⟩,Z2266,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2869,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z987,Z3789,Z987,Z987⟩,⟨Z1575,Z4159,Z1575,Z1575⟩,Z2315⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3178,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R u71 Z1152 71),Z3943,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2418⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3410,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1366,Z4031,Z1366,Z1366⟩,(R u70 Z1944 70),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z790,Z3615,Z790,Z790⟩,⟨Z1468,Z4095,Z1468,Z1468⟩,Z2154,Z2760⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2936 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1025 u5 5) u17 17),Z3829,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R u128 Z1617 128),Z2340⟩,⟨⟨Z506,(R u128 Z3295 128),Z506,Z506⟩,⟨Z1190,Z3982,Z1190,Z1190⟩,Z1826,Z2439⟩,⟨⟨(R u70 Z673 70),Z3446,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z4047,Z1384,Z1384⟩,(R u71 Z1991 71),Z2645⟩,⟨⟨Z863,Z3652,Z863,Z863⟩,⟨Z1496,(R Z4111 u126 126),Z1496,Z1496⟩,Z2198,Z2791⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z3041 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z3873,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,(R Z2376 u126 126)⟩,⟨⟨(R Z552 u44 44),Z3317,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1249 121),Z3998,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1843,(R u128 Z2478 128)⟩,⟨⟨(R u71 Z720 71),Z3509,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1406,Z4063,Z1406,Z1406⟩,Z2025,Z2688⟩,⟨⟨Z905,Z3713,Z905,Z905⟩,⟨(R Z1531 u126 126),Z4127,(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2254,Z2817⟩⟩,⟨⟨⟨Z421,Z3098,Z421,Z421⟩,⟨Z1110,Z3909,Z1110,Z1110⟩,(R (R Z1741 u66 66) u97 97),Z2394⟩,⟨⟨Z575,Z3353,Z575,Z575⟩,⟨(R Z1319 u122 122),Z4015,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R (R Z1900 u69 69) u97 97),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z758,Z3570,Z758,Z758⟩,⟨Z1422,Z4079,Z1422,Z1422⟩,Z2063,Z2729⟩,⟨⟨(R Z949 u67 67),Z3758,(R Z949 u67 67),(R Z949 u67 67)⟩,⟨Z1552,Z4143,Z1552,Z1552⟩,Z2270,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2885 u52 52) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z993,Z3805,Z993,Z993⟩,⟨Z1581,(R Z4163 u126 126),Z1581,Z1581⟩,(R Z2325 u125 125)⟩,⟨⟨Z474,(R u61 Z3227 61),Z474,Z474⟩,⟨Z1158,Z3953,Z1158,Z1158⟩,(R (R Z1794 u67 67) u97 97),Z2422⟩,⟨⟨Z633,Z3417,Z633,Z633⟩,⟨Z1372,Z4035,Z1372,Z1372⟩,(R u70 Z1950 70),Z2621⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3619,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,⟨(R Z1479 u125 125),Z4099,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2164 u122 122),Z2767⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2943 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u81 Z1035 81),Z3854,(R u81 Z1035 81),(R u81 Z1035 81)⟩,(R u128 Z1622 128),Z2345⟩,⟨⟨(R (R Z521 u67 67) u73 73),(R u128 Z3299 128),(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1196,Z3986,Z1196,Z1196⟩,Z1830,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3472,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1388,Z4051,Z1388,Z1388⟩,(R u71 Z1999 71),Z2676⟩,⟨⟨(R u81 Z873 81),Z3658,(R u81 Z873 81),(R u81 Z873 81)⟩,⟨Z1502,Z4115,Z1502,Z1502⟩,Z2211,(R Z2803 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z3877,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,(R Z2381 u126 126)⟩,⟨⟨Z556,Z3321,Z556,Z556⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4002,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,Z1848,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z727 71),Z3515,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4067,Z1410,Z1410⟩,Z2038,Z2692⟩,⟨⟨(R Z921 u17 17),Z3719,(R Z921 u17 17),(R Z921 u17 17)⟩,⟨Z1535,Z4131,Z1535,Z1535⟩,Z2258,Z2824⟩⟩,⟨⟨⟨Z428,(R u61 (R u57 Z3111 57) 61),Z428,Z428⟩,⟨(R u7 Z1120 7),Z3917,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1745 u66 66),Z2404⟩,⟨⟨Z579,Z3375,Z579,Z579⟩,⟨Z1339,Z4019,Z1339,Z1339⟩,(R u6 Z1909 6),Z2573⟩,⟨⟨Z766,Z3577,Z766,Z766⟩,⟨Z1426,Z4083,Z1426,Z1426⟩,(R (R Z2112 u73 73) u97 97),Z2742⟩,⟨⟨Z957,Z3762,Z957,Z957⟩,⟨Z1561,Z4147,Z1561,Z1561⟩,Z2274,Z2847⟩⟩⟩,⟨⟨⟨⟨Z162,(R u128 Z2894 128),Z162,Z162⟩,⟨Z997,Z3818,Z997,Z997⟩,⟨Z1587,(R Z4167 u126 126),Z1587,Z1587⟩,Z2329⟩,⟨⟨Z481,(R u128 Z3243 128),Z481,Z481⟩,⟨Z1172,Z3961,Z1172,Z1172⟩,Z1799,Z2429⟩,⟨⟨(R u6 Z650 6),Z3432,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1376,Z4039,Z1376,Z1376⟩,(R u7 Z1965 7),Z2629⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z3629,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,⟨Z1483,Z4103,Z1483,Z1483⟩,(R Z2168 u122 122),Z2776⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3027 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u81 Z1043 81),Z3861,(R u81 Z1043 81),(R u81 Z1043 81)⟩,(R u128 Z1629 128),Z2353⟩,⟨⟨(R (R Z526 u67 67) u73 73),(R u128 Z3309 128),(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨Z1204,Z3990,Z1204,Z1204⟩,Z1835,Z2462⟩,⟨⟨(R u7 Z694 7),Z3495,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1392,Z4055,Z1392,Z1392⟩,(R u71 Z2004 71),Z2680⟩,⟨⟨(R u81 Z880 81),Z3670,(R u81 Z880 81),(R u81 Z880 81)⟩,⟨Z1509,Z4119,Z1509,Z1509⟩,Z2219,Z2807⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z3083 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z3881,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2385⟩,⟨⟨Z560,Z3331,Z560,Z560⟩,⟨(R (R Z1291 u25 25) u58 58),Z4006,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1852,(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨Z735,Z3545,Z735,Z735⟩,⟨Z1414,Z4071,Z1414,Z1414⟩,Z2048,Z2696⟩,⟨⟨(R u81 Z928 81),Z3735,(R u81 Z928 81),(R u81 Z928 81)⟩,⟨Z1539,Z4135,Z1539,Z1539⟩,Z2262,Z2834⟩⟩,⟨⟨⟨Z437,(R u61 (R u57 Z3118 57) 61),Z437,Z437⟩,⟨(R u7 Z1130 7),Z3925,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1751,Z2409⟩,⟨⟨Z593,Z3382,Z593,Z593⟩,⟨(R Z1347 u59 59),Z4023,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1921 6),Z2586⟩,⟨⟨Z772,Z3598,Z772,Z772⟩,⟨(R Z1449 u25 25),Z4087,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2751 u125 125)⟩,⟨⟨(R Z976 u52 52),Z3776,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1565,(R Z4151 u126 126),Z1565,Z1565⟩,(R Z2298 u41 41),Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z2859,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z984,Z3784,Z984,Z984⟩,⟨Z1571,(R Z4156 u126 126),Z1571,Z1571⟩,Z2309⟩,⟨⟨Z460,(R u61 Z3166 61),Z460,Z460⟩,⟨(R u71 Z1146 71),(R Z3935 u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,Z2414⟩,⟨⟨Z610,Z3390,Z610,Z610⟩,⟨Z1356,Z4028,Z1356,Z1356⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨Z786,Z3611,Z786,Z786⟩,⟨Z1462,Z4092,Z1462,Z1462⟩,Z2147,Z2756⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u128 Z2903 128),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1002,Z3826,Z1002,Z1002⟩,(R Z1611 u64 64),Z2334⟩,⟨⟨Z493,Z3255,Z493,Z493⟩,⟨Z1184,Z3977,Z1184,Z1184⟩,(R (R Z1823 u44 44) u52 52),Z2434⟩,⟨⟨(R u70 Z667 70),Z3439,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4044,Z1381,Z1381⟩,(R u7 Z1977 7),Z2642⟩,⟨⟨Z856,Z3642,Z856,Z856⟩,⟨Z1492,Z4108,Z1492,Z1492⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2783⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 Z3038 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z3867,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨Z544,(R u128 (R Z3314 u126 126) 128),Z544,Z544⟩,⟨Z1214,Z3995,Z1214,Z1214⟩,Z1840,(R u128 Z2473 128)⟩,⟨⟨(R u7 Z706 7),Z3505,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1403,Z4060,Z1403,Z1403⟩,Z2019,Z2685⟩,⟨⟨(R Z897 u66 66),Z3708,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨Z1519,Z4124,Z1519,Z1519⟩,Z2251,Z2813⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u128 Z3095 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z3903,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,Z2390⟩,⟨⟨Z568,Z3341,Z568,Z568⟩,⟨Z1307,(R Z4012 u126 126),Z1307,Z1307⟩,Z1881,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z751,Z3566,Z751,Z751⟩,⟨Z1419,Z4076,Z1419,Z1419⟩,Z2060,(R u61 Z2702 61)⟩,⟨⟨(R u81 Z937 81),Z3752,(R u81 Z937 81),(R u81 Z937 81)⟩,⟨Z1545,Z4140,Z1545,Z1545⟩,Z2267,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2880 u52 52) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z989,Z3791,Z989,Z989⟩,⟨Z1576,(R Z4160 u126 126),Z1576,Z1576⟩,Z2317⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R (R Z3184 u58 58) u64 64),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R u71 Z1153 71),Z3947,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,Z2419⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3412,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1369,Z4032,Z1369,Z1369⟩,(R u70 Z1946 70),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z791,Z3616,Z791,Z791⟩,⟨(R Z1476 u125 125),Z4096,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2156,Z2764⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2937 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u81 Z1031 81),Z3830,(R u81 Z1031 81),(R u81 Z1031 81)⟩,Z1618,Z2341⟩,⟨⟨Z507,(R u128 Z3296 128),Z507,Z507⟩,⟨Z1191,Z3983,Z1191,Z1191⟩,Z1827,Z2444⟩,⟨⟨(R u70 Z674 70),Z3469,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z4048,Z1385,Z1385⟩,(R u71 Z1993 71),Z2646⟩,⟨⟨(R Z866 u17 17),Z3653,(R Z866 u17 17),(R Z866 u17 17)⟩,⟨Z1497,Z4112,Z1497,Z1497⟩,Z2202,Z2792⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3050,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z3874,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,(R Z2378 u126 126)⟩,⟨⟨(R Z553 u44 44),Z3318,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u81 Z1251 81) 121),Z3999,(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,Z1845,(R u128 Z2480 128)⟩,⟨⟨(R u71 Z721 71),Z3510,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1407,Z4064,Z1407,Z1407⟩,Z2028,Z2689⟩,⟨⟨Z907,Z3715,Z907,Z907⟩,⟨(R Z1532 u126 126),Z4128,(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2255,Z2818⟩⟩,⟨⟨⟨Z424,(R Z3102 u122 122),Z424,Z424⟩,⟨(R u7 Z1113 7),Z3911,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1742 u66 66) u97 97),Z2395⟩,⟨⟨Z576,Z3359,Z576,Z576⟩,⟨(R Z1320 u122 122),Z4016,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R (R Z1901 u69 69) u97 97),Z2568⟩,⟨⟨Z760,Z3572,Z760,Z760⟩,⟨Z1423,Z4080,Z1423,Z1423⟩,(R u121 Z2093 121),Z2730⟩,⟨⟨Z951,Z3759,Z951,Z951⟩,⟨Z1553,Z4144,Z1553,Z1553⟩,Z2271,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2886,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,Z3810,Z994,Z994⟩,⟨Z1584,Z4164,Z1584,Z1584⟩,(R Z2326 u125 125)⟩,⟨⟨Z477,Z3231,Z477,Z477⟩,⟨Z1163,Z3955,Z1163,Z1163⟩,(R (R Z1795 u67 67) u97 97),Z2424⟩,⟨⟨(R u6 Z644 6),Z3424,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1373,Z4036,Z1373,Z1373⟩,(R u70 Z1951 70),Z2625⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3620,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,⟨(R Z1480 u125 125),(R Z4100 u126 126),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2165,Z2768⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2944 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u81 Z1037 81),Z3858,(R u81 Z1037 81),(R u81 Z1037 81)⟩,(R u128 Z1623 128),Z2346⟩,⟨⟨(R (R Z522 u67 67) u73 73),(R u128 Z3300 128),(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1198,Z3987,Z1198,Z1198⟩,Z1832,(R Z2459 u64 64)⟩,⟨⟨Z682,Z3488,Z682,Z682⟩,⟨Z1389,Z4052,Z1389,Z1389⟩,(R u71 Z2000 71),Z2677⟩,⟨⟨(R u81 Z875 81),Z3660,(R u81 Z875 81),(R u81 Z875 81)⟩,⟨Z1505,Z4116,Z1505,Z1505⟩,Z2214,(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z3878,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,Z2382⟩,⟨⟨Z557,Z3323,Z557,Z557⟩,⟨Z1269,Z4003,Z1269,Z1269⟩,Z1849,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z729 71),Z3519,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4068,Z1411,Z1411⟩,Z2042,Z2693⟩,⟨⟨Z923,Z3721,Z923,Z923⟩,⟨Z1536,Z4132,Z1536,Z1536⟩,Z2259,Z2830⟩⟩,⟨⟨⟨Z431,(R u61 (R u57 Z3112 57) 61),Z431,Z431⟩,⟨(R u7 Z1122 7),Z3919,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2406⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨(R (R Z1344 u25 25) u59 59),Z4020,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1912 6),Z2579⟩,⟨⟨Z768,Z3578,Z768,Z768⟩,⟨Z1427,Z4084,Z1427,Z1427⟩,Z2117,(R Z2747 u125 125)⟩,⟨⟨Z963,Z3763,Z963,Z963⟩,⟨Z1562,Z4148,Z1562,Z1562⟩,Z2275,Z2849⟩⟩⟩,⟨⟨⟨⟨Z163,(R u128 Z2896 128),Z163,Z163⟩,⟨Z998,Z3820,Z998,Z998⟩,Z1589,Z2330⟩,⟨⟨Z484,(R u128 Z3244 128),Z484,Z484⟩,⟨Z1174,Z3965,Z1174,Z1174⟩,Z1800,Z2430⟩,⟨⟨(R u6 Z651 6),Z3433,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,Z4040,Z1377,Z1377⟩,(R u7 Z1967 7),Z2630⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3632,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,⟨Z1485,Z4104,Z1485,Z1485⟩,(R Z2169 u122 122),Z2777⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u121 Z3028 121),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨Z1045,Z3862,Z1045,Z1045⟩,(R u128 Z1631 128),Z2356⟩,⟨⟨Z527,(R u128 Z3310 128),Z527,Z527⟩,⟨Z1207,Z3991,Z1207,Z1207⟩,Z1836,(R u128 Z2464 128)⟩,⟨⟨(R u7 Z695 7),Z3496,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1393,Z4056,Z1393,Z1393⟩,Z2005,Z2681⟩,⟨⟨Z882,Z3689,Z882,Z882⟩,⟨Z1510,Z4120,Z1510,Z1510⟩,Z2220,Z2808⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z3084 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z3883,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2386⟩,⟨⟨Z562,Z3333,Z562,Z562⟩,⟨(R (R Z1292 u25 25) u58 58),Z4007,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1858,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,⟨Z1415,Z4072,Z1415,Z1415⟩,Z2049,Z2697⟩,⟨⟨Z929,Z3743,Z929,Z929⟩,⟨Z1540,Z4136,Z1540,Z1540⟩,Z2263,Z2835⟩⟩,⟨⟨⟨Z440,(R u61 (R u57 Z3122 57) 61),Z440,Z440⟩,⟨Z1132,Z3927,Z1132,Z1132⟩,Z1752,Z2410⟩,⟨⟨(R Z601 u5 5),Z3384,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4024,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1923 6),(R Z2588 u122 122)⟩,⟨⟨Z777,Z3602,Z777,Z777⟩,⟨Z1455,(R Z4088 u126 126),Z1455,Z1455⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2752 u125 125)⟩,⟨⟨(R Z977 u52 52),Z3778,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1566,Z4152,Z1566,Z1566⟩,Z2303,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2862,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z985,Z3786,Z985,Z985⟩,⟨Z1572,Z4157,Z1572,Z1572⟩,Z2311⟩,⟨⟨Z463,(R u61 Z3167 61),Z463,Z463⟩,⟨(R u71 Z1148 71),Z3937,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,Z2415⟩,⟨⟨Z616,Z3401,Z616,Z616⟩,⟨Z1360,Z4029,Z1360,Z1360⟩,(R u70 Z1940 70),Z2594⟩,⟨⟨Z787,Z3613,Z787,Z787⟩,⟨Z1465,Z4093,Z1465,Z1465⟩,Z2148,Z2758⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u128 Z2905 128),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1003,Z3827,Z1003,Z1003⟩,(R Z1612 u64 64),Z2335⟩,⟨⟨Z495,Z3257,Z495,Z495⟩,⟨Z1186,Z3979,Z1186,Z1186⟩,(R (R Z1824 u44 44) u52 52),Z2435⟩,⟨⟨(R u70 Z668 70),Z3441,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z4045,Z1382,Z1382⟩,(R u7 Z1978 7),Z2643⟩,⟨⟨Z858,Z3644,Z858,Z858⟩,⟨Z1493,Z4109,Z1493,Z1493⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2785⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u121 Z3039 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z3868,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1661 u41 41) u49 49),Z2366⟩,⟨⟨(R Z550 u44 44),(R u128 Z3315 128),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1215,Z3996,Z1215,Z1215⟩,Z1841,(R u128 Z2475 128)⟩,⟨⟨(R u71 Z714 71),Z3506,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,(R Z4061 u126 126),Z1404,Z1404⟩,Z2022,Z2686⟩,⟨⟨Z898,Z3710,Z898,Z898⟩,⟨(R Z1529 u126 126),Z4125,(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2252,Z2814⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u128 Z3096 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z3905,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,Z2392⟩,⟨⟨Z569,Z3351,Z569,Z569⟩,⟨(R Z1317 u122 122),Z4013,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1886,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z752,Z3568,Z752,Z752⟩,⟨Z1420,Z4077,Z1420,Z1420⟩,Z2061,(R u61 Z2709 61)⟩,⟨⟨(R u81 Z939 81),Z3756,(R u81 Z939 81),(R u81 Z939 81)⟩,⟨Z1546,Z4141,Z1546,Z1546⟩,Z2268,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2881 u52 52) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z3792,Z990,Z990⟩,⟨Z1578,Z4161,Z1578,Z1578⟩,Z2320⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3211,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨(R u71 Z1155 71),Z3949,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,Z2420⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3413,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,⟨Z1370,Z4033,Z1370,Z1370⟩,(R u70 Z1947 70),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3617,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,⟨(R Z1477 u125 125),Z4097,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2158,Z2765⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2938 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3831,Z1032,Z1032⟩,(R u128 Z1620 128),Z2342⟩,⟨⟨Z510,(R u128 Z3297 128),Z510,Z510⟩,⟨Z1193,Z3984,Z1193,Z1193⟩,Z1828,Z2450⟩,⟨⟨(R u70 Z676 70),Z3470,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1386,Z4049,Z1386,Z1386⟩,(R u71 Z1994 71),Z2674⟩,⟨⟨(R Z868 u17 17),Z3654,(R Z868 u17 17),(R Z868 u17 17)⟩,⟨Z1499,Z4113,Z1499,Z1499⟩,Z2207,(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3052,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u6 Z1074 6),Z3875,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,(R Z2379 u126 126)⟩,⟨⟨Z554,Z3319,Z554,Z554⟩,⟨(R u121 Z1255 121),Z4000,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1846,(R u128 Z2481 128)⟩,⟨⟨(R u71 Z723 71),Z3512,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1408,Z4065,Z1408,Z1408⟩,Z2033,Z2690⟩,⟨⟨Z916,Z3716,Z916,Z916⟩,⟨(R Z1533 u126 126),Z4129,(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2256,Z2819⟩⟩,⟨⟨⟨Z425,(R u61 (R u57 Z3106 57) 61),Z425,Z425⟩,⟨(R u7 Z1116 7),Z3913,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1743 u66 66) u97 97),Z2399⟩,⟨⟨Z577,Z3372,Z577,Z577⟩,⟨(R Z1321 u122 122),Z4017,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R Z1904 u69 69) u97 97),Z2570⟩,⟨⟨Z761,Z3574,Z761,Z761⟩,⟨Z1424,Z4081,Z1424,Z1424⟩,(R u121 Z2096 121),Z2736⟩,⟨⟨Z952,Z3760,Z952,Z952⟩,⟨Z1558,(R Z4145 u126 126),Z1558,Z1558⟩,Z2272,Z2845⟩⟩⟩,⟨⟨⟨⟨Z141,(R u128 Z2890 128),Z141,Z141⟩,⟨Z995,Z3816,Z995,Z995⟩,⟨Z1585,(R Z4165 u126 126),Z1585,Z1585⟩,(R Z2327 u125 125)⟩,⟨⟨Z478,(R (R Z3236 u59 59) u64 64),Z478,Z478⟩,⟨Z1168,Z3957,Z1168,Z1168⟩,(R (R Z1796 u67 67) u97 97),Z2425⟩,⟨⟨(R u6 Z647 6),Z3425,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1374,Z4037,Z1374,Z1374⟩,Z1952,Z2626⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3621,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,⟨Z1481,Z4101,Z1481,Z1481⟩,(R Z2166 u122 122),Z2770⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z3859,Z1039,Z1039⟩,(R u128 Z1626 128),Z2348⟩,⟨⟨(R (R Z524 u67 67) u73 73),(R u128 Z3307 128),(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1200,Z3988,Z1200,Z1200⟩,Z1833,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z686,Z3489,Z686,Z686⟩,⟨Z1390,Z4053,Z1390,Z1390⟩,(R u71 Z2002 71),Z2678⟩,⟨⟨(R u81 Z876 81),Z3661,(R u81 Z876 81),(R u81 Z876 81)⟩,⟨Z1506,Z4117,Z1506,Z1506⟩,Z2217,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z3879,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2383⟩,⟨⟨Z558,Z3327,Z558,Z558⟩,⟨Z1283,Z4004,Z1283,Z1283⟩,Z1850,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1412,Z4069,Z1412,Z1412⟩,Z2043,Z2694⟩,⟨⟨(R u81 Z925 81),Z3722,(R u81 Z925 81),(R u81 Z925 81)⟩,⟨Z1537,Z4133,Z1537,Z1537⟩,Z2260,Z2832⟩⟩,⟨⟨⟨Z433,(R u61 (R u57 Z3116 57) 61),Z433,Z433⟩,⟨(R u7 Z1127 7),Z3921,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1748,Z2407⟩,⟨⟨Z586,Z3378,Z586,Z586⟩,⟨(R (R Z1345 u25 25) u59 59),Z4021,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1918 6),Z2580⟩,⟨⟨Z769,Z3579,Z769,Z769⟩,⟨Z1428,Z4085,Z1428,Z1428⟩,Z2135,(R Z2748 u125 125)⟩,⟨⟨(R Z973 u52 52),Z3764,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1563,Z4149,Z1563,Z1563⟩,Z2276,Z2850⟩⟩⟩,⟨⟨⟨⟨Z164,(R u128 Z2899 128),Z164,Z164⟩,⟨Z999,Z3823,Z999,Z999⟩,Z1595,Z2331⟩,⟨⟨Z486,(R u128 Z3245 128),Z486,Z486⟩,⟨Z1176,Z3969,Z1176,Z1176⟩,Z1803,Z2431⟩,⟨⟨(R u6 Z653 6),Z3434,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,Z4041,Z1378,Z1378⟩,(R u7 Z1968 7),Z2633⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z3633,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,⟨Z1486,Z4105,Z1486,Z1486⟩,Z2170,Z2778⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z3029 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u81 Z1048 81),Z3863,(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R u128 Z1633 128),Z2357⟩,⟨⟨Z528,(R u128 (R Z3311 u126 126) 128),Z528,Z528⟩,⟨Z1210,Z3992,Z1210,Z1210⟩,Z1837,(R u128 Z2467 128)⟩,⟨⟨(R u7 Z697 7),Z3498,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1394,Z4057,Z1394,Z1394⟩,Z2011,Z2682⟩,⟨⟨Z884,Z3690,Z884,Z884⟩,⟨Z1512,(R Z4121 u126 126),Z1512,Z1512⟩,Z2221,Z2809⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3085 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z3884,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,Z2387⟩,⟨⟨Z563,Z3335,Z563,Z563⟩,⟨(R (R Z1293 u25 25) u58 58),Z4008,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨Z745,Z3550,Z745,Z745⟩,⟨Z1416,Z4073,Z1416,Z1416⟩,Z2051,Z2698⟩,⟨⟨Z931,Z3746,Z931,Z931⟩,⟨Z1541,Z4137,Z1541,Z1541⟩,Z2264,Z2836⟩⟩,⟨⟨⟨Z442,(R u61 (R u57 Z3123 57) 61),Z442,Z442⟩,⟨(R u71 Z1139 71),Z3929,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,Z2411⟩,⟨⟨(R Z602 u5 5),Z3385,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1351,Z4025,Z1351,Z1351⟩,(R u6 Z1924 6),(R Z2589 u122 122)⟩,⟨⟨Z778,Z3608,Z778,Z778⟩,⟨Z1456,Z4089,Z1456,Z1456⟩,(R (R Z2142 u41 41) u58 58),Z2753⟩,⟨⟨Z978,Z3780,Z978,Z978⟩,⟨Z1567,Z4153,Z1567,Z1567⟩,Z2304,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2863,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z986,Z3787,Z986,Z986⟩,⟨Z1573,Z4158,Z1573,Z1573⟩,Z2313⟩,⟨⟨Z466,(R u61 Z3168 61),Z466,Z466⟩,⟨(R u71 Z1150 71),Z3940,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,Z2416⟩,⟨⟨Z622,Z3403,Z622,Z622⟩,⟨Z1365,(R Z4030 u126 126),Z1365,Z1365⟩,(R u70 Z1941 70),Z2613⟩,⟨⟨Z789,Z3614,Z789,Z789⟩,⟨Z1466,Z4094,Z1466,Z1466⟩,Z2152,Z2759⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2908,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1004,Z3828,Z1004,Z1004⟩,(R Z1613 u64 64),Z2337⟩,⟨⟨Z496,(R Z3263 u125 125),Z496,Z496⟩,⟨Z1187,Z3980,Z1187,Z1187⟩,(R (R Z1825 u44 44) u52 52),Z2437⟩,⟨⟨(R u70 Z670 70),Z3443,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,(R Z4046 u126 126),Z1383,Z1383⟩,(R u71 Z1988 71),Z2644⟩,⟨⟨Z860,Z3645,Z860,Z860⟩,⟨Z1494,Z4110,Z1494,Z1494⟩,(R (R Z2195 u44 44) u59 59),Z2786⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z3040 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z3872,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2368⟩,⟨⟨(R Z551 u44 44),(R u128 (R Z3316 u126 126) 128),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1246 121),Z3997,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1842,(R u128 Z2477 128)⟩,⟨⟨(R u71 Z717 71),Z3508,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1405,Z4062,Z1405,Z1405⟩,Z2023,Z2687⟩,⟨⟨Z903,Z3712,Z903,Z903⟩,⟨(R Z1530 u126 126),Z4126,(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2253,Z2815⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R u128 Z3097 128),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1105,Z3907,Z1105,Z1105⟩,Z1736,Z2393⟩,⟨⟨Z574,Z3352,Z574,Z574⟩,⟨(R Z1318 u122 122),Z4014,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1892,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z755,Z3569,Z755,Z755⟩,⟨Z1421,Z4078,Z1421,Z1421⟩,Z2062,(R Z2723 u49 49)⟩,⟨⟨Z942,Z3757,Z942,Z942⟩,⟨Z1547,Z4142,Z1547,Z1547⟩,Z2269,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2884 u52 52) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,Z3803,Z992,Z992⟩,⟨Z1579,Z4162,Z1579,Z1579⟩,(R Z2323 u125 125)⟩,⟨⟨(R (R Z472 u66 66) u73 73),(R u61 Z3225 61),(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨(R u71 Z1156 71),Z3951,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,Z2421⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3415,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1371,Z4034,Z1371,Z1371⟩,(R u70 Z1949 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3618,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,⟨(R Z1478 u125 125),Z4098,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2161,Z2766⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2942 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3832,Z1034,Z1034⟩,Z1621,Z2343⟩,⟨⟨Z519,(R u128 Z3298 128),Z519,Z519⟩,⟨Z1194,Z3985,Z1194,Z1194⟩,Z1829,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3471,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1387,Z4050,Z1387,Z1387⟩,(R u71 Z1997 71),Z2675⟩,⟨⟨(R u81 Z872 81),Z3656,(R u81 Z872 81),(R u81 Z872 81)⟩,⟨Z1500,Z4114,Z1500,Z1500⟩,Z2209,(R Z2801 u126 126)⟩⟩,⟨⟨⟨Z315,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z315,Z315⟩,⟨(R u6 Z1076 6),Z3876,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,(R Z2380 u126 126)⟩,⟨⟨Z555,Z3320,Z555,Z555⟩,⟨(R u121 (R u81 Z1257 81) 121),Z4001,(R u121 (R u81 Z1257 81) 121),(R u121 (R u81 Z1257 81) 121)⟩,Z1847,Z2483⟩,⟨⟨(R u71 Z726 71),Z3514,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4066,Z1409,Z1409⟩,Z2034,Z2691⟩,⟨⟨(R Z919 u17 17),Z3718,(R Z919 u17 17),(R Z919 u17 17)⟩,⟨Z1534,(R Z4130 u126 126),Z1534,Z1534⟩,Z2257,Z2823⟩⟩,⟨⟨⟨Z427,(R u61 (R u57 Z3110 57) 61),Z427,Z427⟩,⟨(R u7 Z1118 7),Z3915,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1744 u66 66) u97 97),Z2401⟩,⟨⟨Z578,Z3373,Z578,Z578⟩,⟨Z1322,Z4018,Z1322,Z1322⟩,Z1905,Z2571⟩,⟨⟨Z763,Z3575,Z763,Z763⟩,⟨Z1425,Z4082,Z1425,Z1425⟩,(R u121 Z2102 121),Z2738⟩,⟨⟨Z954,Z3761,Z954,Z954⟩,⟨Z1560,Z4146,Z1560,Z1560⟩,Z2273,Z2846⟩⟩⟩,⟨⟨⟨⟨Z161,(R u128 Z2893 128),Z161,Z161⟩,⟨Z996,Z3817,Z996,Z996⟩,⟨Z1586,Z4166,Z1586,Z1586⟩,(R Z2328 u125 125)⟩,⟨⟨Z480,(R u128 Z3242 128),Z480,Z480⟩,⟨Z1170,Z3959,Z1170,Z1170⟩,(R (R Z1798 u67 67) u97 97),Z2427⟩,⟨⟨(R u6 Z648 6),Z3427,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4038,Z1375,Z1375⟩,Z1958,Z2627⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3627,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,⟨Z1482,Z4102,Z1482,Z1482⟩,(R Z2167 u122 122),Z2771⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3026 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u81 Z1041 81),Z3860,(R u81 Z1041 81),(R u81 Z1041 81)⟩,(R u128 Z1628 128),Z2351⟩,⟨⟨(R Z525 u67 67),(R u128 Z3308 128),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1202,Z3989,Z1202,Z1202⟩,Z1834,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3491,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1391,Z4054,Z1391,Z1391⟩,(R u71 Z2003 71),Z2679⟩,⟨⟨(R u81 Z878 81),Z3663,(R u81 Z878 81),(R u81 Z878 81)⟩,⟨Z1508,Z4118,Z1508,Z1508⟩,Z2218,Z2806⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z3880,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2384⟩,⟨⟨Z559,Z3328,Z559,Z559⟩,⟨Z1286,Z4005,Z1286,Z1286⟩,Z1851,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z732 71),Z3539,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1413,Z4070,Z1413,Z1413⟩,Z2045,Z2695⟩,⟨⟨(R u81 Z926 81),Z3724,(R u81 Z926 81),(R u81 Z926 81)⟩,⟨Z1538,Z4134,Z1538,Z1538⟩,Z2261,Z2833⟩⟩,⟨⟨⟨Z434,(R u61 (R u57 Z3117 57) 61),Z434,Z434⟩,⟨(R u7 Z1129 7),Z3923,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,Z2408⟩,⟨⟨Z592,Z3380,Z592,Z592⟩,⟨(R (R Z1346 u25 25) u59 59),Z4022,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2583⟩,⟨⟨Z771,Z3591,Z771,Z771⟩,⟨(R u61 Z1432 61),Z4086,(R u61 Z1432 61),(R u61 Z1432 61)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2750 u125 125)⟩,⟨⟨(R Z975 u52 52),Z3775,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1564,Z4150,Z1564,Z1564⟩,(R u61 Z2279 61),Z2853⟩⟩⟩,⟨⟨⟨⟨Z187,(R u128 Z2900 128),Z187,Z187⟩,⟨Z1000,Z3824,Z1000,Z1000⟩,(R Z1609 u64 64),Z2332⟩,⟨⟨Z487,(R u128 Z3246 128),Z487,Z487⟩,⟨Z1178,Z3971,Z1178,Z1178⟩,Z1812,Z2432⟩,⟨⟨(R u70 Z661 70),Z3436,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4042,Z1379,Z1379⟩,(R u7 Z1973 7),Z2637⟩,⟨⟨(R u81 Z840 81),Z3635,(R u81 Z840 81),(R u81 Z840 81)⟩,⟨Z1487,Z4106,Z1487,Z1487⟩,Z2188,Z2780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z3036 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z3864,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,Z2359⟩,⟨⟨Z532,(R u128 (R Z3312 u126 126) 128),Z532,Z532⟩,⟨Z1212,Z3993,Z1212,Z1212⟩,Z1838,(R u128 Z2469 128)⟩,⟨⟨(R u7 Z703 7),Z3500,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,Z4058,Z1395,Z1395⟩,Z2016,Z2683⟩,⟨⟨Z886,Z3696,Z886,Z886⟩,⟨Z1513,Z4122,Z1513,Z1513⟩,Z2222,Z2811⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3086,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z3885,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1718,Z2388⟩,⟨⟨Z564,Z3337,Z564,Z564⟩,⟨(R (R Z1294 u25 25) u58 58),Z4010,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R Z1876 u5 5),Z2560⟩,⟨⟨Z746,Z3563,Z746,Z746⟩,⟨Z1417,Z4074,Z1417,Z1417⟩,Z2054,Z2699⟩,⟨⟨Z933,Z3749,Z933,Z933⟩,⟨Z1543,(R Z4138 u126 126),Z1543,Z1543⟩,Z2265,Z2837⟩⟩,⟨⟨⟨Z443,(R u61 (R u57 Z3124 57) 61),Z443,Z443⟩,⟨(R u71 Z1142 71),Z3931,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1758,Z2412⟩,⟨⟨(R Z604 u5 5),Z3386,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1353,Z4026,Z1353,Z1353⟩,(R u6 Z1925 6),(R Z2591 u122 122)⟩,⟨⟨Z781,Z3609,Z781,Z781⟩,⟨Z1457,Z4090,Z1457,Z1457⟩,(R (R Z2143 u44 44) u58 58),Z2754⟩,⟨⟨Z981,Z3782,Z981,Z981⟩,⟨Z1569,Z4154,Z1569,Z1569⟩,Z2306,Z2857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
