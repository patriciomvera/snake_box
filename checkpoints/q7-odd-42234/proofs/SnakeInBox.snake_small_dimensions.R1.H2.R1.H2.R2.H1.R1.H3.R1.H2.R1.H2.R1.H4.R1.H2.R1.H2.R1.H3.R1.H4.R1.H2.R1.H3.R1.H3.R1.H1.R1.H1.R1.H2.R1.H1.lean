import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2476674 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 128655746220096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356162593) (lf 128108474212521)) (node (node (lf 46732801187861) (lf 3375461) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 14832738501) (lf 69826438324271)) (node (node (lf 981871590655615122) (lf 2031749) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 1558312547588464666) (lf 8523800631)) (node (node (lf 7084274890716363292816) (lf 131951596797976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311901) (lf 1144037465621479582) (lf 141304224751841))) (node (node (node (lf 110512261243017) (lf 3506485) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654370) (lf 123159530176596) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728441) (lf 131407546245323)) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (lf 132504104607919) (lf 123709085573321) (lf 140203773485231)) (node (node (lf 14832345243) (lf 16107233392) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 51133398294557) (lf 8523833403)) (node (node (lf 99517413531813) (lf 16644374568) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 123710025113761) (lf 3350935))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 125359358771296) (lf 11879686315) (lf 11879686315)) (lf 1026937276696404100) (lf 68727060930661)) (node (node (lf 84628054252200188107210760) (lf 3219847) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33538661834789) (lf 186923151433748) (lf 13577312604388730732592)) (node (node (lf 4228112407) (lf 1638545) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 139103053766869) (lf 16980484317)) (node (node (lf 127005875314855) (lf 139650057355316) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956063) (lf 1603340847951945764) (lf 3162383))) (node (node (node (lf 1187857) (lf 3408215) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 16913318012) (lf 3154468903) (lf 3154468903)) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 93696104730989123407855638) (lf 123709622493337) (lf 1007735)) (node (node (lf 35736342749209) (lf 16912449553) (lf 35736342749209) (lf 35736342749209)) (lf 103366643761306) (lf 8523620447) (lf 140754603065566)) (node (node (lf 89464347826477860678582280) (lf 116560715481146) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309487) (lf 62129454227497) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 139650862661696) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779502624) (lf 136904835670185)) (node (node (lf 99516071190675) (lf 3506533) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446959) (lf 14027448523) (lf 140203907735787)) (node (node (lf 4093878299) (lf 11275395112) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 122610245001371) (lf 17249018041)) (node (node (lf 11476967587) (lf 98967321215016) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 53332555735073) (lf 141304224555201))) (node (node (node (lf 237585) (lf 3424567) (lf 237585) (lf 237585)) (node (lf 1053944579064422562) (lf 131955623329876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197630113) (lf 130857723322538)) (node (node (lf 87421443301523) (lf 3457393) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 132505178579145) (lf 9372026984762366017710)) (node (node (lf 12684861589) (lf 10200743953) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 68725987057749) (lf 2072701)) (node (node (lf 8412490009117514285188) (lf 102266661453876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697964) (lf 141302345474209) (lf 3514795))) (node (node (node (lf 385055) (lf 3522881) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 16644833376) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 68727060930605)) (node (node (lf 101715631349911) (lf 3441021) (lf 101715631349911) (lf 101715631349911)) (lf 31339638464533) (lf 14295802005) (lf 132507191877809)) (node (node (lf 10805829787) (lf 15033171985) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665770) (lf 123709890928845) (lf 69826975227967)) (node (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 15638241477) (lf 3293455))) (node (node (node (lf 663569) (lf 3359067) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 138554169589866) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 132507057823917)) (node (node (lf 1270064574955225115) (lf 12080685108) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 105015777091751) (lf 123709622395033) (lf 2072825)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026797) (lf 6376087583) (lf 140203706269886)) (node (node (lf 101716705222823) (lf 15436562490) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 128108608659657) (lf 3440925)))) (node (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 129204361732267) (lf 15302459492) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421857) (lf 9150666052578913616040)) (node (node (lf 117108525703317) (lf 3391851) (lf 117108525703317) (lf 117108525703317)) (lf 91880723694654925561987088) (lf 16040714443) (lf 132507192058063)) (node (node (lf 6241394717) (lf 12886007872) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 120960977551514) (lf 141303956185273)) (node (node (lf 29140078370853) (lf 13423149096) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 12986944728738332016672) (lf 141303419248833))) (node (node (node (lf 630829) (lf 3359035) (lf 630829) (lf 630829)) (node (lf 7315234859) (lf 123159932829786) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595480224) (lf 1941613)) (node (node (lf 711652314142883974) (lf 3391859) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855301943827497287824) (lf 8855378520966094717072) (lf 9372022478413690945710)) (node (node (lf 1302559) (lf 12080021521) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 68725718556749) (lf 14020088513050138345532)) (node (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 8302034753247350751392) (lf 3211529))) (node (node (node (lf 1695889) (lf 3342673) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 128658162139236) (lf 15906218149) (lf 15906218149)) (lf 972891882211803272) (lf 110016824881924623227781164)) (node (node (lf 88520954912905) (lf 3359103) (lf 88520954912905) (lf 88520954912905)) (lf 11363464594523139899412) (lf 1540295950055702550) (lf 141303419314353)) (node (node (lf 10671579287) (lf 1884177) (lf 10671579287) (lf 10671579287)) (lf 94905178124557991190806554) (lf 139103322218653) (lf 14093884496544902398014)) (node (node (lf 8486322024707295297670) (lf 15436529718) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405487) (lf 131407277777063) (lf 3227927))) (node (node (node (lf 1712273) (lf 3539291) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (lf 1495254456089575501) (lf 9298240007368016167084)) (node (node (lf 102814874558611) (lf 1638533) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 1117015867454554264) (lf 2072805)) (node (node (lf 87046201075363972919820304) (lf 105563317338136) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064504349) (lf 140202833862875) (lf 141304359002305)) (node (node (lf 128104984289445) (lf 138550948364346) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548590) (lf 132506789404841) (lf 3277089)))) (node (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 2031816) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744825) (lf 13355992209000642732074)) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783085) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 85837127663781805736280084) (lf 15033491552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184567) (lf 68725987057755) (lf 8389615707)) (node (node (lf 1315106069726691365) (lf 125355600674856) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 139100906021037) (lf 141302345490653) (lf 9482770506746634698944))) (node (node (node (lf 1286277) (lf 3277117) (lf 1286277) (lf 1286277)) (node (lf 4094009381) (lf 131956025983066) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 59930565189709)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 186923151458389) (lf 13577312605488510992464)) (node (node (lf 6375612447) (lf 12482723857) (lf 6375612447) (lf 6375612447)) (lf 9150418326558640242840) (lf 123709890977997) (lf 17249050845)) (node (node (lf 100616656707747) (lf 128654940913716) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956091) (lf 9445746396616225063072) (lf 3244301))) (node (node (node (lf 1433759) (lf 3473749) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 139653278580836) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443753096) (lf 132507057873069)) (node (node (lf 7969822190145161576596) (lf 3473791) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 6510288921) (lf 8892402629997261095088)) (node (node (lf 14966579351) (lf 16107044881) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 1826911) (lf 141304358887647)) (node (node (lf 57727112241189) (lf 138550679928886) (lf 57727112241189) (lf 57727112241189)) (lf 106115691372703) (lf 15571148966) (lf 3424537))) (node (node (node (lf 84672462880915) (lf 3408225) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 15906480331) (lf 1957999)) (node (node (lf 120407194820755) (lf 15301910628) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 1558297154291458074) (lf 1876149)) (node (node (lf 106113677893785) (lf 123155503644696) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 140202699612367) (lf 141304358904033)) (node (node (lf 128104984289417) (lf 119859653066816) (lf 128104984289417) (lf 128104984289417)) (lf 9371806279240076607646) (lf 136905372803301) (lf 3227943))))) (node (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 131954281152576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96716463925156082222497824) (lf 136905372803273)) (node (node (lf 1243022086335823893) (lf 3391845) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1450033) (lf 15906480325) (lf 1648379043718709294)) (node (node (lf 1286173) (lf 16912523388) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 122610379350219) (lf 974903)) (node (node (lf 8264866511433774596240) (lf 16644243480) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810925) (lf 1144037465621381278) (lf 141304224751809))) (node (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981860438178) (lf 125358553464916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557105825) (lf 130307900137643)) (node (node (lf 3691192343) (lf 3375473) (lf 3691192343) (lf 3691192343)) (lf 106114751766697) (lf 132505178595529) (lf 140203773452495)) (node (node (lf 10805813397) (lf 2031751) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 68725718605901) (lf 8255266907)) (node (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 123709890961617) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 3408193) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 15436873824) (lf 11611234469) (lf 11611234469)) (lf 1026937276964839556) (lf 62129722662989)) (node (node (lf 84628054252200188107194376) (lf 3375485) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 33538661834773) (lf 14564368581) (lf 141303419363565)) (node (node (lf 6375596055) (lf 14227767313) (lf 6375596055) (lf 6375596055)) (lf 33539064487979) (lf 121510733455517) (lf 16980484285)) (node (node (lf 100617059360931) (lf 102266795671606) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 195720049893412) (lf 3211535))) (node (node (node (lf 139273) (lf 3424599) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 17047535742) (lf 4228243499) (lf 4228243499)) (lf 119860593524939) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 1187973) (lf 50031738724379) (lf 50031738724379)) (lf 93696104703966975552176150) (lf 136903762026697) (lf 974899)) (node (node (lf 53328528793625) (lf 16912621692) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 6510338079) (lf 140754603065534)) (node (node (lf 89464347826477860678565896) (lf 119859250413626) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309471) (lf 197919140249640) (lf 3244315)))) (node (node (node (node (lf 89070240841860) (lf 3309867) (lf 89070240841860) (lf 89070240841860)) (node (lf 1342104577880981547) (lf 14228717652) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 11806208975238511067168) (lf 9150666052579048063176)) (node (node (lf 117108257235091) (lf 3539301) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 14966989007) (lf 132507192090831)) (node (node (lf 6241361947) (lf 12080701492) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 122060556427466) (lf 16712016089)) (node (node (lf 11476983971) (lf 100066832859176) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 12986944728738600517712) (lf 141303956250849))) (node (node (node (lf 368657) (lf 3473719) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 16644735060) (lf 1417261) (lf 1417261)) (lf 7121298999747529801888) (lf 1071986469458493610)) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 14832345237) (lf 10201735192) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 53332555767837) (lf 1711436586065690716)) (node (node (lf 8412526037914533249156) (lf 105565196386356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697948) (lf 123709622460577) (lf 3547567))) (node (node (node (lf 148437157003280) (lf 3547567) (lf 148437157003280) (lf 148437157003280)) (node (lf 12685025453) (lf 138553498501216) (lf 12685025453) (lf 12685025453)) (lf 128107668906181) (lf 68726792429645)) (node (node (lf 119307817394327) (lf 3473789) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608782372) (lf 990910679573102740) (lf 141303419347177)) (node (node (lf 10805829783) (lf 15033573472) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 69826438225983)) (node (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672799) (lf 128108474179749) (lf 3326223))) (node (node (node (lf 1187977) (lf 3391835) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 139653681234026) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 139104396091597)) (node (node (lf 1270064576834289691) (lf 12214902838) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 105015642742935) (lf 136904298930329) (lf 2040037)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026781) (lf 69825364451359) (lf 141304359002361)) (node (node (lf 97318121824393) (lf 128655343566906) (lf 97318121824393) (lf 97318121824393)) (lf 140200551833775) (lf 128108608659625) (lf 3522847)))) (node (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 1884360) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 1925227)) (node (node (lf 117110136316053) (lf 3441003) (lf 117110136316053) (lf 117110136316053)) (lf 91882494582086001678942224) (lf 16040845519) (lf 132507192058031)) (node (node (lf 4093878293) (lf 1638535) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 122060489179290) (lf 1153058409375531192)) (node (node (lf 55528357437477) (lf 116559507521576) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 12986944727638820388896) (lf 9482770506747171700960))) (node (node (node (lf 1207006484530167824) (lf 3391803) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 3288703013) (lf 125358956118106) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 62129722712165)) (node (node (lf 819738705199775878) (lf 3424627) (lf 819738705199775878) (lf 819738705199775878)) (lf 8855301943827363070096) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 2214846491) (lf 12080783412) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 68725718556701) (lf 14020088513050138345532)) (node (node (lf 30239724216359) (lf 123157382692916) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244535) (lf 9445746397716005191840) (lf 3227913))) (node (node (node (lf 1302663) (lf 3375445) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 131956697071716) (lf 15906349229) (lf 15906349229)) (lf 1044949476249731208) (lf 132507057873125)) (node (node (lf 101715631349897) (lf 3383707) (lf 101715631349897) (lf 101715631349897)) (lf 11363464596172608667668) (lf 1777753) (lf 132506789224625)) (node (node (lf 12819095707) (lf 1884305) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 8265136760400524181660) (lf 14093884496544365527102)) (node (node (lf 1384489) (lf 128655075131446) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 15973810407) (lf 3277079))) (node (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 16913465468) (lf 16040468655) (lf 16040468655)) (lf 14027432139) (lf 9298240007368015970476)) (node (node (lf 120407060603027) (lf 14228168788) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 1117012018828214424) (lf 2072789)) (node (node (lf 106113677910169) (lf 13423018008) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 123710025195679) (lf 141304358969585)) (node (node (lf 128105521160357) (lf 139650460008506) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548574) (lf 136904835915977) (lf 3178789)))) (node (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 16913072252) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 1630363545496281130)) (node (node (lf 7822230220957885309060) (lf 3211631) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030849709) (lf 1513262256791060496) (lf 131407411994831)) (node (node (lf 10805813403) (lf 15301927012) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 53332555816989) (lf 8389615675)) (node (node (lf 95119098552483) (lf 15436415016) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 123710025212065) (lf 9482770504547611443392))) (node (node (node (lf 1417349) (lf 3162431) (lf 1417349) (lf 1417349)) (node (lf 7315234853) (lf 16644784218) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 59930565189677)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (lf 1378133375436881971) (lf 1531274456747122708) (lf 13577312605488510992432)) (node (node (lf 2080595991) (lf 12885426193) (lf 2080595991) (lf 2080595991)) (lf 9150449853405299277976) (lf 139103322218715) (lf 17249050813)) (node (node (lf 127004935774371) (lf 131953475846196) (lf 127004935774371) (lf 127004935774371)) (lf 35738356211743) (lf 1876069) (lf 3260685))) (node (node (node (lf 1695903) (lf 3490133) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 15705358442) (lf 3288719399) (lf 3288719399)) (lf 120410416455883) (lf 139104127639781)) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 53332287332377) (lf 9445818464107209818288)) (node (node (lf 14966841503) (lf 16107315312) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 6510338139) (lf 141304358887615)) (node (node (lf 57727649128485) (lf 139650191573046) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117047) (lf 130857454854310) (lf 3490073))) (node (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 14027432133) (lf 69826572574827)) (node (node (lf 120409073901723) (lf 1884293) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 12765696389844770185242) (lf 1745077)) (node (node (lf 123705863938201) (lf 125354526933016) (lf 123705863938201) (lf 123705863938201)) (lf 35738221977629) (lf 140202699612319) (lf 141304358904001)) (node (node (lf 8560118009301034123428) (lf 123158187999296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 132506789388489) (lf 3309863))))) (node (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 16644571200) (lf 1400875) (lf 1400875)) (lf 11806208975238779568176) (lf 136905372803241)) (node (node (lf 1243039678521868309) (lf 3424613) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 35737416622121) (lf 15906611405) (lf 1648386740300103726)) (node (node (lf 2214830107) (lf 17046741118) (lf 2214830107) (lf 2214830107)) (lf 35737953542185) (lf 122610379350171) (lf 17249018089)) (node (node (lf 8265006124671624773776) (lf 138548666662936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570810909) (lf 1144036915530023070) (lf 141304224686305))) (node (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944579064430763) (lf 15436775508) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728433) (lf 131407411765419)) (node (node (lf 3691241495) (lf 3408241) (lf 3691241495) (lf 3691241495)) (lf 132503030833321) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 68725718605853) (lf 8255266875)) (node (node (lf 125906229469349) (lf 139649252048936) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 141302345474257) (lf 3449251))) (node (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 62129722662957)) (node (node (lf 101715094462613) (lf 3391869) (lf 101715094462613) (lf 101715094462613)) (lf 29140480991253) (lf 14564368533) (lf 132507192107217)) (node (node (lf 6375858207) (lf 14228267092) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 139103053766861) (lf 1153060608667254972)) (node (node (lf 127005338427555) (lf 105565330604086) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 195720318328868) (lf 3244303))) (node (node (node (lf 270353) (lf 3490135) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 131957099724906) (lf 7449468971) (lf 7449468971)) (lf 128656686547147) (lf 139104396091621)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 93696104730989123407757334) (lf 119311307448473) (lf 1007667)) (node (node (lf 53330676293663) (lf 17046683665) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 69825498701855) (lf 140754602934462)) (node (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866551) (lf 132506789404901) (lf 3277083)))) (node (node (node (node (lf 1122437) (lf 3457325) (lf 1122437) (lf 1122437)) (node (lf 1342130966160048171) (lf 14631370842) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 11806208974138999439392) (lf 9150666052579048063144)) (node (node (lf 117108525670547) (lf 3178857) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446957) (lf 16040730831) (lf 132507192090799)) (node (node (lf 2214830101) (lf 12214919222) (lf 2214830101) (lf 2214830101)) (lf 106115288719541) (lf 122060556427418) (lf 16712016057)) (node (node (lf 93469629776035) (lf 102265856147496) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 12986944728738600517664) (lf 141303956250817))) (node (node (node (lf 630801) (lf 3506487) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 138552693194836) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 129758144315562)) (node (node (lf 100615985504407) (lf 3539313) (lf 100615985504407) (lf 100615985504407)) (lf 8855234388183685070992) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 14832607389) (lf 11274616849) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 68725987057741) (lf 1711436586065690684)) (node (node (lf 8412526040113556504708) (lf 13423247412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298010295745849426076) (lf 141302345441441) (lf 3383707))) (node (node (node (lf 1302673) (lf 3440973) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 139653010145376) (lf 15906250925) (lf 15906250925)) (lf 128106595131529) (lf 68726792429613)) (node (node (lf 101715094462601) (lf 3506557) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608782356) (lf 778329) (lf 132507057660081)) (node (node (lf 12819112095) (lf 15301640209) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550600218) (lf 123709890928797) (lf 14093884496544902529118)) (node (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96111964126363120197550110) (lf 15906676933) (lf 3227925))) (node (node (node (lf 1319057) (lf 3440987) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 16644964464) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 139104396091565)) (node (node (lf 102815008792731) (lf 12483338298) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168998) (lf 136903761928345) (lf 2040021)) (node (node (lf 87045020344130017658339344) (lf 100065759117336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311931) (lf 8523603999) (lf 141304359002353)) (node (node (lf 128104984289447) (lf 131953878499386) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833759) (lf 136905372803303) (lf 3178785)))) (node (node (node (node (lf 1122439) (lf 3309873) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 15705112682) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389105) (lf 61030211084331)) (node (node (lf 6641530511650192507012) (lf 3457387) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91882494649641645491191824) (lf 1071978771065200842) (lf 140203907735759)) (node (node (lf 6241361941) (lf 14228185172) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 1810525) (lf 8523849851)) (node (node (lf 55528894308389) (lf 119858042454056) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 123710025212121) (lf 9482770506747171700928))) (node (node (node (lf 1286289) (lf 3440955) (lf 1286289) (lf 1286289)) (node (lf 4094042157) (lf 15436824666) (lf 4094042157) (lf 4094042157)) (lf 9445602263833815416992) (lf 68727060930667)) (node (node (lf 819742003801809030) (lf 3473779) (lf 819742003801809030) (lf 819742003801809030)) (lf 3691421747) (lf 1744981) (lf 62129856946257)) (node (node (lf 2214846487) (lf 12214255633) (lf 2214846487) (lf 2214846487)) (lf 7084382990303170461848) (lf 105180088500219139439820828) (lf 1711436585126035516)) (node (node (lf 161631296618535) (lf 125356405981236) (lf 161631296618535) (lf 161631296618535)) (lf 35738356244527) (lf 9445746397716005126304) (lf 3178765))) (node (node (node (lf 1433735) (lf 3391829) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 16644866148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044953874296242312) (lf 139104396091627)) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685090997) (lf 6510288981) (lf 9445818464107210014928)) (node (node (lf 14966579355) (lf 15704342545) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 9298154428528259072156) (lf 14093884494345342271550)) (node (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117051) (lf 130857454854310) (lf 3375385))) (node (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 17047683198) (lf 11745452199) (lf 11745452199)) (lf 13758980293) (lf 9298226494919463764140)) (node (node (lf 120409073885339) (lf 14630821978) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 1794139) (lf 2072757)) (node (node (lf 123705863954585) (lf 116558433779736) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860077) (lf 140202833862863) (lf 141304358969569)) (node (node (lf 101716705222793) (lf 13423345728) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751483038) (lf 136904835915945) (lf 3162407)))) (node (node (node (node (lf 145137145610249) (lf 3424565) (lf 145137145610249) (lf 145137145610249)) (node (lf 129205167055019) (lf 17047289982) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 1630370142566047786)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 1513271052884082704) (lf 131407411994799)) (node (node (lf 10537361557) (lf 1884295) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 51133398294605) (lf 8523833451)) (node (node (lf 99517145063587) (lf 128654135607336) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 141302345490649) (lf 9482761497348356702400))) (node (node (node (lf 1417373) (lf 3277119) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 954875284611965060) (lf 68726792478797)) (node (node (lf 84628054252200188107210772) (lf 3449251) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1482805) (lf 1531274456747122708) (lf 13577312605488510795824)) (node (node (lf 4228112411) (lf 12886089792) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 123709890977949) (lf 141304224653533)) (node (node (lf 100617059377319) (lf 16644472884) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956087) (lf 195720318353509) (lf 3293453))) (node (node (node (lf 1695919) (lf 3539285) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 16108011632) (lf 4228259887) (lf 4228259887)) (lf 129206509478091) (lf 130307900350669)) (node (node (lf 7969822190145161576584) (lf 3539327) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638441930775) (lf 123709622493385) (lf 9445818464106941382832)) (node (node (lf 8191210140627843104918) (lf 2031633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 89464347826477860678582308) (lf 105565599039546) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 15973802150) (lf 3522841))) (node (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 14832771277) (lf 62129856929839)) (node (node (lf 120409073868947) (lf 15704563818) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 12765696389844770185242) (lf 1135043460841767092)) (node (node (lf 123708011454621) (lf 15436283928) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311925) (lf 1144037465621479630) (lf 141304358772929)) (node (node (lf 8560081976655523119240) (lf 125357211287616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260897) (lf 132506789388457) (lf 3408169))))) (node (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 138551351017536) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568160) (lf 132506789159081)) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 8707854109071898132676) (lf 132507192090855)) (node (node (lf 1946378261) (lf 10201653272) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 121510733373595) (lf 17249018073)) (node (node (lf 11208532131) (lf 139648178307096) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 1843297) (lf 141304224686273))) (node (node (node (lf 7379454313395251101828) (lf 3408183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204834) (lf 128657088397396) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197695649) (lf 130857723322570)) (node (node (lf 1252030385236410391) (lf 3441009) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 132504104607917) (lf 123709085556937) (lf 9372026984762366017742)) (node (node (lf 14832378013) (lf 17046757502) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 53332555767885) (lf 8255135803)) (node (node (lf 6641602578041397330052) (lf 100067638165556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 123709890896033) (lf 3482023))) (node (node (node (lf 385041) (lf 3506497) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 131956428636256) (lf 15906218155) (lf 15906218155)) (lf 119311039013061) (lf 68727060930637)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286613) (lf 14832804037) (lf 132507192107185)) (node (node (lf 86441664369572614550798358) (lf 14630469649) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576050203) (lf 139103053766813) (lf 2089087)) (node (node (lf 127005875298467) (lf 13423263798) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 15906709733) (lf 3260687))) (node (node (node (lf 401425) (lf 3539287) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 16644915306) (lf 4228243495) (lf 4228243495)) (lf 128657491869899) (lf 132507057823949)) (node (node (lf 1270046982769180699) (lf 11275378728) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 93696104730988573316399126) (lf 136904298930377) (lf 203417839386674)) (node (node (lf 53328528777241) (lf 17046839422) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026805) (lf 8523604059) (lf 1153061708313116862)) (node (node (lf 101716168335525) (lf 125356808634426) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866543) (lf 136904835916005) (lf 3391773)))) (node (node (node (node (lf 1220741) (lf 3522861) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 15034024032) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 8855486620552901755048)) (node (node (lf 99516339658901) (lf 3359083) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 14966972619) (lf 140203907735783)) (node (node (lf 4093911069) (lf 12483354682) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 999920078253801626) (lf 16711884985)) (node (node (lf 1351717) (lf 105564391079976) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 12986944728738600452128) (lf 141303956119745))) (node (node (node (lf 630813) (lf 3522871) (lf 630813) (lf 630813)) (node (lf 4094009387) (lf 139652204838996) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545760) (lf 130857655943338)) (node (node (lf 100615985488019) (lf 3359091) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497320592) (lf 8265082710607389065360) (lf 9372026984762097385646)) (node (node (lf 8117414157133615939732) (lf 11275477032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 68725987057693) (lf 1711436586065559612)) (node (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808193998979228) (lf 9445746397716005191888) (lf 3178761))) (node (node (node (lf 1433745) (lf 3178833) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 15436906596) (lf 12684992677) (lf 12684992677)) (lf 1044953874766045380) (lf 110016382146554406048989228)) (node (node (lf 119309428007063) (lf 3539325) (lf 119309428007063) (lf 119309428007063)) (lf 11363446580124630417428) (lf 6376071191) (lf 141303419314385)) (node (node (lf 14966595743) (lf 15302008932) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 139103322218701) (lf 14093884496544902529086)) (node (node (lf 8486322024707362447494) (lf 125356540198966) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405495) (lf 1062977070777794724) (lf 3277077))) (node (node (node (lf 1450129) (lf 3490139) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 138554572243056) (lf 11879702695) (lf 11879702695)) (lf 7315628109) (lf 9298240007368016167116)) (node (node (lf 120407194837147) (lf 12885991488) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 1008925627771322520) (lf 2039989)) (node (node (lf 87046200935750735069642768) (lf 102264782405656) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504365) (lf 123710025195727) (lf 141304359002337)) (node (node (lf 128105521160359) (lf 16644522042) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 132506789404873) (lf 3211553)))) (node (node (node (node (lf 1237127) (lf 3162419) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 16107765872) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389089) (lf 1630370142700273771)) (node (node (lf 7822122132367603810436) (lf 3309933) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494649641645356941328) (lf 1712209) (lf 140203907735727)) (node (node (lf 6241624093) (lf 14630838362) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 53332555817045) (lf 8389615723)) (node (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 123710025212113) (lf 9482770506747171569856))) (node (node (node (lf 1679505) (lf 3522875) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 128657491050586) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 68726792478821)) (node (node (lf 819742003734659206) (lf 3506547) (lf 819742003734659206) (lf 819742003734659206)) (lf 3959857203) (lf 51133264076821) (lf 62129856913457)) (node (node (lf 4228128799) (lf 12215001142) (lf 4228128799) (lf 4228128799)) (lf 9150449853405433594024) (lf 123709890978005) (lf 17249050861)) (node (node (lf 161631833538599) (lf 15436513332) (lf 161631833538599) (lf 161631833538599)) (lf 35738356244511) (lf 9445746397715736690848) (lf 3195149))) (node (node (node (lf 1695879) (lf 3424597) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 138553766936676) (lf 1433647) (lf 1433647)) (lf 1044953874766045320) (lf 132507057873101)) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058213) (lf 5973385241) (lf 9445818464107210014896)) (node (node (lf 12819095703) (lf 15704662122) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 9298167940976408625308) (lf 115457101795695841518534718)) (node (node (lf 22542605918217) (lf 16644489270) (lf 22542605918217) (lf 22542605918217)) (lf 106115691372719) (lf 130857454854310) (lf 3408153))) (node (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 14832738507) (lf 9298240007367613317292)) (node (node (lf 102815008776339) (lf 15033475168) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 1558312547588472923) (lf 1876181)) (node (node (lf 123708011454623) (lf 119856968712216) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860061) (lf 140202833862815) (lf 141304358969537)) (node (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588483047582) (lf 128108608430249) (lf 3211559)))) (node (node (node (node (lf 145138219352073) (lf 3473717) (lf 145138219352073) (lf 145138219352073)) (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171377) (lf 1630370142700265514)) (node (node (lf 30238650343447) (lf 3309935) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 114912858317001) (lf 140203773485263)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 68725718605909) (lf 8523833435)) (node (node (lf 125905424130211) (lf 131952670539816) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 141302345490641) (lf 3219847))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 90673421238059478307651620) (lf 139652607492186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026932878649892996) (lf 68726792478765)) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339638579221) (lf 186922882998292) (lf 13577312605488242360368)) (node (node (lf 6375596059) (lf 1638417) (lf 6375596059) (lf 6375596059)) (lf 34638710399027) (lf 121510733455565) (lf 141304224522429)) (node (node (lf 127005338443943) (lf 138550545711156) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956079) (lf 1603340847951945764) (lf 3326221))) (node (node (node (lf 927837191354318982) (lf 3359063) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 2031846) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 130307900350637)) (node (node (lf 7969822190145161560200) (lf 1106053) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 93696104730989123407855654) (lf 136904298930389) (lf 9445818463007429755056)) (node (node (lf 1318945) (lf 2031761) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 53332690034719) (lf 140203773386943)) (node (node (lf 89464347790445215167578120) (lf 13423296570) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117023) (lf 1908841) (lf 3162395))) (node (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 15906513101) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 16107217008) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 1558312547454246938) (lf 1040503)) (node (node (lf 123708011454617) (lf 128653061865496) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311917) (lf 1008928926708908190) (lf 141304224751857)) (node (node (lf 8560118005452542083208) (lf 15436611648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356228129) (lf 136904835899593) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p2476674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef43a84b41917a218a579c8d310bd20f602583cd0f8e227441e47cb86422bca3d0c04b0f421f2a59fc37306952cf62ad84fa967703f42894b3990aa231c43c4b3781fa0d8a59ac6670085200e3d588028fff22f43ff4b3395c62202598cb2b0e5d2cbe33586de965b199c36f4b138cd62c4a595ca8310392ca65418856964f0f3c1774b2583821752591c3e506b92c862b086ff0ea12c7e3518760963b1d345718876963709ec02f4abb9576234258cc843162f231c40d4b15918e220a589c66d00852c4643f87da961f209446988408fbf22fc3ef4b0d82b60fda585c04b01d21f0c3f0c8c10fc12c261c9835c960f10841ae4b05855210ca581c31305dd20061b6872e8f4f1e9c4004b018dce206446988ae95ff1a3c3b14afd918e231257dcae310312be654e881895ef0f545464af5861a0bba579c2a908692bc633c85d495df14dc28648238f56208a1d1c3a300851ea63d4885a910f221c455885895db0b3c575c85b15d321fc4104ae7918e2152572cac3103d2b8e46988d095c314643974adf91761fe256ec34910631eb44184adb90c622f446b48098fca22744044ad9856e0dcc1654ad7843e18ba56ac6330c312b4e0dd8ad18bea1762567c6870c5d2b2e31b8616959318dc5438abf8c2e2af6461888f91a6223a54bc49104fe017a54ac7730ec11ce607a80fd01f6002c10982190086116c02f435386a6291438b871d1496293439c8a95157e1d8254ac353148a1c8c5188a9701fa1c74526891912962af41f387390e2e292c47b87630e762a5254bc353148a1c74526891912961c8c5188abd07ce1ce438b8a4b0ec61cec1ae447988f2144239cc353148a1c7452687391232252c3918a31152e2af239cc73906a6291438e8a4d0e4628c44a5891915962b24248850a95970d4c522871d149a2b2c3518a4295970d4c522871d149a1c5c52587650e760d4c52287231462252c48c835b06ba09e407d805e95930fa41f3805e8e730d4c522871714961c8c5188545129623dc2a380430732246439c835b06ba084c07e800a8e730d4c52287231462252c38e8a4d12320fa41f3805f157a1c7452687171496290c3518738958b1a54552c76d0ec12a7e4bc807f13650d4e1a98a9f158a292a54fcaa5153e087410f82171296246447b87150e322934518846108be002c02f8043159e03f41f4812d06b92b1654f8aa50c4a087410b894b123223dc23b80430736151c0908a310e3e293455f835d0ec20fa45654abf8ed629221a9cacf14962a7c552821d043e252c48c88f706a62b1456489fb157e291c3b68a4d0e3e28c4230800b00be03f41ae815b0a192b3e54f821d043e252c48c88f70e2a1c645268a31157a002c566c0fd0a192b261a98a9f154a189410e894b12322b2452587150e32293451883d5157a1da2564ca9f154a087410f894b123223dc3b88a4d0e3e28c4230800b00be03f4553c3d306b90d4e54f8aa50c4a188c10e8ac914961d141a98aa70ec62932564c94b12321c5438c8a4d14622af43b04abf958a0fec3598a9f15920d6455f8a4b0f321c643ae850d14612b2654f8aa50c4a08744a5891906ba2b24374879b0ed20554565c48f00bd2b2652587990e321da42848a30958b2a7c5528625043a252c48c8353154e293439d876914962af438c8a3095871e9c4434ab581460b82558c5f314852aa655d885e954b2a7c10e82171296246447b8ab1154a293438a871f149628c407d80f500be2a4c02186270a8a124c2854aa595622a7c10e82171296246447b8aa914961c6451880fb01ea2af455280430a1612143134aa9953e2ac41ac8aa915861d8a39cc7390ec12ac648c894b15622ad42898a310e3e293438c8ac514952b1e3d1885509712b161ae83e9154a1d84561c7370c4d2ad654f821d042e2ad451887191583292c55fc6e914912ae63af835c956b252c48c88f70a222af4526871514962ad42a3804295632a7c10e894b12320d5c55c8a4d1562292c38c8a310a262af62bd857900bd2ac655c8a4d129623dc5588aa90c4d2aee3d6885295732a7c1ab8217129623dc38a871f149628c41cd8043156b15142884aad8a8a010a54fca9f06c224644a58aad149a2ad4552862f0c522a7c47b8ab114961c64518846100be2ade1f38362956b2ab45268a9f07d20d8a558c39b15252ab654f894b11ee1c545258aad06c22a9e38a8a4b07362a9a556c62d15260e6c1b04a9f9296246447b8aad023e2a7c07d8aab154a293438a8aa714962a4c3164aab8c5218bc129847900852a7e556811f129623dc5188aab0e322a7a556c94b11ee2ac407e80f114620d6c38c8aad14962a4c3144ab1949223dc48c894b06b6054c55686290c5e11e40058ab101ea1184021805f04a22ace13d818c956328c438c8aaf8dd2292a556c1531296246447b827f00be1a7c2488a4d0c5a1c5438f8a4b146203d45494aab94621c7c526862915531a645214aa7929623dc38a871f149628c41cc845f00852a96350869f00bd2a8e3e18aa180661e7e3cf87b6953f2a4c5254a9d91a6209254dc76b0ec12a663d188830b792a5e3528a42952b0d6c10c800a9527198c330804295231184547c5790a152a361c6835c95171c041e1874e95131904543c37d0e592a163e1804a95071e944644a818636037253fc1bb0bb129f60e085d894f728ac53cc4d51491) (q (ReplayFast.packedGroup 6 0x28b45108641144a32dc4ba858915e220ae5d187d591a21aea2c4c0a309b21c541548a2905061c0c0e9894303621bbc4d782b505fa0b8c413882b0faa231c45588c511521cac2c486c0996f008427680dc996b1c64659c5190e55329615a82030402063c0d882cb15f20b8a59acc251949209633c85db14491f5605187150e06209441788d310961f5446e80c1174631a400f867f166932966538ca506ca0e341c989af145a32bc5154cb1814625d2657cc8f13920ad4511870311e61ddc3c68cab145e28a44ba87150c82028c17e872d119222f440e882905960b8c0c781b103f532966528a2a9107231c44185c299531a6c2e94ca5994e2514479878f1956324a059c0b3184b1bac51540b38166109448a8c8f184a329405b40b3994e323c4e48703195228bc5158a23013a323c4e4891511e61e343c18a29145a1c543208cab12ea02cc05a800900ee052c546842b135e0d941c782b505fa1cb40d688c903f622f40d8882905c532ae010820304021bbc6554cad91e6322c37789750042080c1008cab830e06b4127824306b532a63bb8a2a994f17dc5124ca582a20d72651c6790ed1328633c85d2993f176464ec1b105c5326e25385b0993332441ae4c97843e0d6a64ac49300bd324e1ae842b1923052408d8182991f0c5417681c1144932361b2872c9917134c26c8a2114161e3c644c6090e25321e3c884ad0db932162b084d099071aec640c72d18ff2bf44524c4b86c60d6c08f8aaa966b012c62587ae8ce319a459a466f8cde01043384c7d8e2e2b5263dc1c105d931e62f08bd498ef0ae41e1834a98eb2a2c3a78c7387722712638c7030dfe276a637c703138531b637f8a6287e7071c17a43f187e601641f84c6b919221ec297872f021e1632634c3cb18cf15b43a84c65932e291c52689e5051e0ee42024c6384f2088a630c54f0aa2010a62fc4d5097131761ec80ad05dd316e4f5836d1401316615c8c5787660b7a458c8b10dcd2c6e00c8b1a98ab1a5c1f3876298a70a7c34b86dc98a30fb43b24c4f856e0ad44e14c4d9246017a5ecc4650a1d2eb63818bad17b2217a625c8bf0f8131263b4876107aa1e72623c04b014e1f1c44e87d2988b0adc1654c4387ca0bd2620c8c90e6530fe15a8ab4971f1c5c5c74ba38e2a2e8a61ec7150e5530ee14786c09873139c22b4857917a215a61bc775186b1a643b04c338e5630c654185be910b22f444247d9917a1f62617c2b517160be44648be705c130b6425882e98571c743a74c298cf218a2613c32d0855309603b835c98471db4347876092af01c403786310c6e1b64343895698432ffc3954c1f982e23525e1c8d31785307646c86bf15d322ac454485b90b62ba41664c1b87721d3a60cc5fb0dbd1f163e2804a982f231c43584f6982b1dc45b0487d90fe21f2609c7170c6a1caa608c0fd1091303e31985be980b2af430c4595980a16523d6c16b0f5a217a606c71b06e61cba400c71b1001302e1778c09813a1342603c3e50ec53016376895e9807255c34486da9803062c1114bff978a230a5fec72f032a233c41182ca91a3234446988a297f72d3c3974bf9969e1d325fbc58d0e5e2fd657e887897e70ad416543fd87fa16325f8c5ed0db92f4638e8bd097df01fc1674bed877a2d0c5f5c2df17d3235c5f3c8bd10512f9646d8be38f5212e25e1c71f17851656028804d17c616542c14be3806e00d45f085570ae215525f0c6e912bd2f7e432887f10592f6643088c711612efe038806b006e238c5df45958b2a2f7c4af485f8e062f623d6c85f0f5a21dc2c64bdf80e201ac01b88e31282115c2ff844308a12f7655484d097b7217c3d6885309712f6605184d097af214c38180a30f5a217c2684bd397a60b325eac28f0d752f4e579881897a319ec3a64bbd8e3a2ef25c6cb8d0e551e963d2885709792f3e46487a5110a17125e6c1c70bb92f2e0e385d897931eb4434856709ed2f1e4298bc58f5a2f0e43484f69093119428947ab8f5621225e0c8810b892ee65dc85bb00e201ac01b88e31282138c5dfc44308a52ef633d86ff17452eee15c82e095072a0c4424bb992822ede2f98952976b18dc3994bb387660b825d8c6390b792ebe38b86370e592eb639282b90dcd2a8e551804a9757028c1714ba9856a0b825d3c1650776102a5d2c367080d2e8e2b0874c97430b1425f4b9f8a2e12e25cec5f70ba52e6e31985bc915f1eb445786e68f6b1ed40194b998ab216d25cbc3db172b07045b74b9380fe12f242ac6370b791e8e3d18855172301fc25f4b8f8c6e1caa5c6c8cd0f5212f25c5c37d0e5d2e2603f82cc970f1c5c5c2c63517071cac5c0c8c916ff1e9442b84b8910f221c25c489f80961a0c3e48875113d2df60ca8b7716f72b942df4b7987721d4a5bbc6e300fe065418482ce875711d422143a9875600f41d44b2d89562cb25bac31516e7070410043a3874a0e8a5b8c693038a17525b7c31505d92db624280430aa219d25b5c48108852da650b89910bc228425b3c6930db92ab62a38aac96cb124424486dc96c71a5425186dc96c30f6c3b24b5f865a05fc06e4b5d89d216da5a3c68f0ba5206e5a3881a96b717bc2ea4b598e3e2d0a5abc1b10bb92d560d882de96a70f0c5904b518e562d3e57188c2969b1a2454a4b4b95f61d325a4c7ad11a22c825a3c8c70ff92d162b08b438e02) (ReplayFast.packedGroup 6 0x237c02f4007800e017a002c00500bd002e490800a917f245400548bd9222002a45dc90d001522e6492800a916f246400548b59246002a459c927001522c648f800a9157244c005489d9216002a43fc907001521be48e800a90d7246c00548699212002a432c90f001520fe48b800a80ab0154005405380a6002a00cc0190015005600a800a80af015c0054017802e002a019c83f0065012e44e804a8f7722743dd47d191761f423e6c8bb0f991ece45d87b2900f230440342bb917e0aea41dc8bf1075201645f88048feb22fc3fa47e9917a1fa2426c8c71161046646381189097231c4354833918e20ca41bc8d310d108fe425823e828f212c0a34817909620da3eec84b0fb9203e43f886e901b21fc43247c791561f1a373c8b90dcd1fae45b86e68fd322cc37347e7916a1b9a238c84d08e10aee40b82ba847f203c11f47c7901a08fa0a3c7eb028d04663f381188f7f1fa408c404b8f8e012a019c7bf00651ee63dc80328f771eec0194ced8e4a13da5f6c70117d92b2638b8ac8998f1c046634c698e0231a25d1c6ff17452de63908b7896a71c845a94cbf866632fa65bc333196d33ae18b8c5c852b019c14a429380ce0a4a14bc067052d05b6032816c82e301940b8416f80ca05ba545c72115150a460338290893701a424d449d80d21272674c715150d2b2e38b8aca994f090c6534b6b80262daa220c0130881009e00a8026895f01c425744b380e212ca258c071096102560078094812f003c04b4099801e0262156c06f05590aae03782aa856301bc15842b380de0aca0c0c06d0301008e00a8022804b0054012418380da060a058c017016102d600b80b4839f00640e741cb8032072a05bc017016d10f6009843c8137003c04d42af80de0aba0d7c011035d0616036818483a300640e841cd80320732221c013088510fe009843e888b004c22241ad802206b20d4c011035106ae00881aa834f00440d34c9180da324265dc00f1975339e23a84648757004c1d545db8362176a64cc16b060e101a417c12d0aae20a602083ae8167008406e401b944a006c1e789c907aa28bc3808915128a0f441e9805f076202cc17b832d064225d44d782b519ce20a445e88d70e9e20bc64c4ce78cf232840f785dc816702cc5154ce58ace1d42462c5b50b5e05fc279482f87622514479874f18561c7c5138a1f0d361184313862f15260d642a3851081672894462801b079e27241ea8a2f0e020ec42fa86e90dde1c4c51689af0e2a0ad40598a2109d625d417e80a305c220bc42588dd19421d3a059ca2d0166282a670c8d10e9d20a64148ab499b711843134cd782f210d2657c3b116413256249848b0db9323e36b848d0dbd23164628a2a952f118434d8626918b289400d83cf13920f545178701122a25141e883d300be0ec43c687830f1e28a45168a210e2a323c3a788d5118e23142fa8915128a174c54b84930d36289c60985150a32142c50f4c8f944a1ce62fa8ca081673284670401b9416325400d838f128a23cc1c88043144a02cc2ef8739144610e42ec81eb03ca32ba39cc01b055228a464a841f053a0e344d78393145a0d9439c8a2519ae336c05985df191e272448a89450c8228ac38984e71442338451786a30d321d9402f8a2702aa1c5c1b1872d040a232c63e88959156225200dc739003628aa657c5cf08fe114a64cc715145932564a280b30bbe1ce4515832f085e1c4c65f84e719311ce65158739072628b41c689af084a10841b280b30bbe1bac65747398e7228aa649c1e50bb11ce63bb878d0f061e3c51686eb145e336c5108c8f13921c044a289151746235446388c514521c5466b88f314461904649829d0e56145428c8a1f06ba0d6c39c80fb192a142a671c02101bd338615a870109da25d45d180a305fa235c45e8829193d32ae0d885d899270cbc6558c9299bf0b2c40ec8bd103933262b38a1e9123231c4484af1823610ba00dc32f0dd632fc00d47c383622bc23dbc7151996012c3e188c10f6e332431f863d006533760df85d699b719e466b4cd98bbe328266bc0b30bbe174c5124cd582aa0d72059c0b31415334e25585b499a3195c32c8042999f085c1ad4ccd848e088a665c52f070a1cba664c72d0e560e141c1852d006509a6135826905bd331e1e588758aca1d4203ec07d070a0b323dec03310ea1ef2662c717198718d43964cc18a32287a2d5c5ab0dbd32b636b847f0db932960a78432993b2bf44304c8b99021ae2612cbd110c72d3c609482b82fa10c2412c7150e5902ce059832f14551e7e019879f10251fe612e825b05bd1f6e10e835a816730940594589893e114a060c8bb0ff206d2059ca23198225d40608a2b055228a41418c8f1392028c05987030c12322c38986e909ce28b451086410b1228bc3b187650cf2156435d88a7117a218c2684589855228a414187030b12209441540c1998202cc515801b991e27244ba842d071a26bc17e82b50866057c1c7836501461c0c4a288f30c1232b43898ca509ce006c64880c106c61f6c653887f03f620b464e4cc1816628ac65fc609197b13b43894cab8c1232aa65dc075023a026265cc7ed0f8322fc3e0804a994f06240d64b3580420352059c0b3184a288a3e4c8750f92012a454c18b06b502ce59a80b3191e27246538a2b055228a421482830e061ddc3c1878f145e))) (q (ReplayFast.packedGroup 6 0x3766230862e9baf275c15b83b10ac229e4177809d1bab13446e8c84d10c1373e33d8a6697bb1ba44d084b51aca0f1c1e183c514f6373c57d85610e9a257415b87c50fa22c0415b82cf1ba201fc0538bdd18bd374e070850c9ba314544ae8d87188a364c1b28a850e8a1a0433f8a670caa29b26e7c1951b9b1bc452a44bb950a364c25d4dcb950a364c25c4dc9915e22026e3c4ed11e1371615b88ae901303a4404820c9b870b3441087a91b1d3706529867b14a136fe500867b140536f6198831912d936ee0ca85e10b7d36e603f8c9916320b326dbc0a505c136d60b284069b672bec3a64db1856e0dc46d7c081059936b615b87e89b3f367c6d1cda314e536ae0a784309b53001400c4da78c8617026d2c0e9069d35be6b78b209b471bcc5154da1832a17026cfc6e91b3d35be46e87ab11aa20cc46b881d056e0ee41b38d6e9b3f1bb45164d9d84ca2c2a6cdc48f19cd366634385d29b2f19ec5454d95902e23726c0cd811b1d364e29585271541361e15b8d869b230c24576c07f15da363e26d8b929b1b25445514d8b934235cc5364d89851e10126c3c36f1b0b064416541e1836e07821a0c3411b071bc43758a729b0322bc4294d7f90da33b26beca0f1af713545054d7995b61d326bbc7ab11b935d62718a1c9ae70a3c18284049ae3179c2ff8a129adf0b341a58c99080e041409980e9010a1f343f14d6d87860b826b5c5e70ba515f62f285d2868315f419e83410dda35a63798a729acf0f1c1e28aa29acb0adc5bf47c783260da414582070f8d358e04e82ee9ab717b44db4b7f9a622c82557c06900ca16421a0c34107622dfc5578d5393e22f1e37489ee955f2f1c5578a3b0ab629226a6ca410ab628ca557caaf0ab634f25e3cbc70e4e1c9451e8a3714762a6c6a4c69914692f1e5e38a2b149226f46a48a3a978f2f1c6a68d529aab145c5f14bc79aa634f45e38aae97c72f8c3f54b7f9a4e2dfc6aa8d5b14ea1d4446a8a49147628ac4258d2c96ff349c5bf4d5b9a4e35546ad8a2f1ac226ba6adcd271aaa356c51f89b11ac30adc6afcd310ea1356e6a68d5b138226cc3a8851717c9356e57d87511a92293257dc2b71a610d061a0876515f5355e41b8cec95f7349c57d8b7f93ca27844f989e30a2e13545638b7e9a5334cc0734b7f93c2279426a86ff13c634a428b893910c221e446a84d10b1a1d443a6813504d6012c3f28d5709f62dfc4364d57826a04140734afb9a4e355457d8d5b1aae357637f8a2e9aaf355c37f84d51499356e37f8a3e9ab31bfc52c4d578dfe29345e3c517178e12e23e3c63b0f8d2bee6aa8afb0dd226fa6aac7210e4e28fa57dcafb1aa71ba45164afb95f61ba452b4d51878a311a57dcd3d15f6353e37489a295f72bec6a6c4d5155d352e698858095f7349c6a48a4d15f627ec695886111aa13442c0809d139a0c641774d498a2e35126a3c7e910d9351615b8d438fd2350643684f69a7f1eec3f84d3d8dd228f269dc52709710d063b283409a73156c4d84d379442156c50f434194f6349c53a8d29145629244d08a55147627bc4de86ff056e34c44f786ff15f6281415b8517032a2574688834105ee0c5c4c1807f059e2bac25e4d358fda05b21a0c6ff15f60adc28b81950ea20f1c1e28341061234bc28b858d00961fc40b68105021a13ec25e885710d90d063a88d3510f621e440e884b0682311269ac2b70b1a057c21783651602311257dc3b9120e2bec3a84d338fc22a12698c7e911ad34be3f4887a9a5b145c27b4d2b856e21321a0c34109f5241e1b389069a531c8438f89e29a4f349c2b085671461349e526855b147d33de15c82de98e731cc67b4d259492146451d4d238916115a690c3b306da101268fc98f0bc2280a68ec21f1895059e524895d14da260c2c6858b02ce058c68dc4991545111e223844b0db134664e98637139d345e0aa81009a2b09e413e818c9a2707142ee4d1193ae27bc2c08a749a1f295453386370b89343610f8cd10c51342e66886269a130174247862f11be0882683c5ef0ba5341638d871713d502d60ac80b49a071c6438b8a369a03291428c8a3699ff0ee41e189c498e71d442c08c7299f333e467eca6b0c6e296267dc58113aa2f444e94cf98b7a296267bc9dd1686270a492c92514ca18dc52945818e020f0c3a8457d8b02016c2be4cf580ae014c2c14cf38e361c544f94cf182b202c2677c43708a1329e0ac80b69613178452a492780d6009a492c6350c822942281c5950a7e140a491c7190e36278a490c2ad049a247e1208628923b20fc28c88b692371c6c606872b0c8226d248cca4909b2260a48bc00f0026132a48ac3730e3619044848b2b0e59244e01f80fe922300642ee490f8c4e237c33b490d93ae22d40c582ec834f06240d3490b863e269a484c19515b1140e281854311be010a483c2b711eb0c140ca82ca91c70ecc17f840491bf189c123862e834f090c0d348d3961e1012005c8ff001522fe47988be917b23bc45e48bb91d622ea45cc903117122de47b88b6916b240445a48b3920a22ca458c8fd116122ae47888aa913b23a444e487f91ca21fa437c8fb10dd21ae47c886a90d3239c434486591da219241fc8f5107d231e1e78b0880bf238c02f4015801a0052460c011194d009e0068026804700340114025801a009200ec0630039007e031801e80bf) (q (ReplayFast.packedGroup 6 0x36e615b8db89c8701a403280630b26030c3ec887a9be301f42b08a2b14f22574390874d0cf21d441dc83c5078e0b6c539890112be28143c38a6d17a2299c3e087ed1c720adc41a887b0b1a05b40818371020a2a4c1a78341840a18a2118c3750e5a08c41a4407d80fa0d0419e8cf31382390c6f88e458dda26ba6b6c2b91ad9390e03e89bc9c831d441e283c70e5e1cac2c5837508da2a8a71fc473095d38f61b6816b080d38ee05d84bc926724cc0028007113937c64d989bd0a5237c45908df59bea235a6f8c5290e520cf41d883c707860f141dc89a71c762324466885710fa37c429484db097137c64d58319126215846f84e3b878a0f1c29489310e5e1cac1ba83771546192c37589b49c732d046a884d09c4714a425c407d80fa0adc19e834119e638e45188a490dda388a71cc07d068238e4376834100fa0adc19e8cf31c6d38e615b833d19e633047024df189aa37c2660c529198138de6928e049c6b163405d84d09c670adc19e8cf31c63349c6af4e239442147c7024e218dda288270fcaaf0b1a34d63e0810d1a69384628c855d181a37665a787509acb28ac2948c0d118628ec41b855d09ed2c2e09d80e880fb359403e8a750a6b1bb4517407d9aca01f429a487392920adc1b98a4905a22324461881d10622b8c166834b0e9e1d440838e13027e2c2a168c2b706e63034396846f15ba0b44085811506960b3440e88348a6b28843768a4885a314d43dd887280fb35941a082d100fa37626bdc00710d101f615b8373067a33cc03e8d7b061215843a888d711aa2074419834915fa0adc1b9833d19e63034665872d0a5a08c4376808592ba1ee43e686f714aa06540424dff800e22d26bdc07d0dda343e2b087511c46235a03ec4f5056e0dcc4a18a2b00fa0bdc2b08b2111ae23545a08afd10663034665872d069614b468787b50fbe36742698d7b1c4e1c4c32086031451367670880e880fb250c27a82b71bfe01f46ce875111ae20744848e2680fb332c595807c9b3b159415b83731c3e230c4188ae306960d246ce874e9c3f159415b8373181a1cb42968add15421ef454288971c3e1d3c46b88d5103a20cc70b834a9c3f0adc1b9868104ca19fc1a4864f106a20744844add856e2b726ffc943056e0dcc59088d711aa207457e8e1e85a335941688dd993261bb44d04d33919a21f42c6490d8dee2662168cd65067a0d04679890d0dda34ca042c08505a134ce699830905ee37642698d7b0e2617cc5124dd98ac20ee44fb8943078a0f1c1d882b706e61ca419e8dd91192233440e887d1be214b42978aa3032238841684dd992860f141e38373181a332c396852d1546343e3268e26921b0d0419e8cf31aca34cc18482f707720f0c1d88a2b140a260c2b08dff1192230c4428ae30e9a19e40e1c9d712be1bdc52a819519d60bbc17680ab121a22d40e18d0f1bb2001a717c2a70dbd38b60ca85c49c570cf46798dff878a0f1c1b98c0d19961cb4296895d1bfe3872699cda51c4a3694699881d121238a63768e278dd6288a712c6ed1285387e1668d87181a332c29687bb1c3d34ce4648d329b4b36944648e23903a242470e4e218096387e3e780849b4b3034665852d12ba34cc40e8da49c3b28ac70dc6f714a936964ae8da49c330f141e38a849b4b0f141e38e189a67303429683730e5a332c27a8835078a0f1c15b8d33150a2a841188da49c33361c5514e179b0e1eec3f280e89acb0d046b28df9149937f609b858c9acb0adc1a0833d19e637f47068d650ada357a708c13b09a1359652482b71c22359433c867f148e290c70ac5ed0ba5384e15b837304ca0d2441a881d1212383a708ca4912920dcc3e08dc5181a1cb429885330f6a1934707c6eb1481382615b837300961f043f28e09181a1cb429885330f6a2b766c3823115ba2062704c2b71192230c40e88311c120d2a706c529181a2d265a488c29c1702041684e099b6203a2703c081097937f619e834119e60f1c1e28df31bfa0adc1b9833d19e61bac5208dfb0a6214cc70189491bfe1cb2702cc0d1c071fa44644e018c06283a6ffc64d154537f62948dfb981a37166e288c29bf314a46068df7919237d642b8c5e9be737bc5244df18b1a057c21784330f82092c3f683ad020605b26f7c529181a232442b8a7909710d061a08ded937e1ba44de4d9f8a2a317a560c9b90cf626ea1a0c34115813596698874e97bb0c141b383b90e420adc40c8b1710622b8c421834b06921d3c3a88407027e09940828b0a8977291c33d8a4486830adc1a08d9f17ba268c53b8d65130a0c2425d8a07077236e26f5cd931b1d12ee03f82b7061229cc25d82cd10422c4440c8ae309b61c84590830912c6240c19e83b10786276418c82ed05de027405e815f085e10cc125826f075a04b408f8a610a2214340e38159091e36a26f4ca1b0be6298225dcde906de01fc18484db0e420adc167881910422b8c3d48b2112c20f1c1e284ba9bbf062c1104d51878e35426b2c7211bbe281c1dc8d649bd306543758a569bbf29cc1988ddf1bcf1c846b24ddf8e420ec41e189d905de158426a809d1a5621842684bdd9b3e2f743908dde97bb2f746ef4db986ce36e26f2ca090766276a6f1c1951bc32c041674ddf8dd229d26eec85b0979376e45788810b7d375e074834a97bb1ba44d08bdd05ee1ba417d8dd71ac9) (ReplayFast.packedGroup 6 0x1e3c3758a570e420adc58085e1032a258439082b7059e398c03f8a851c3226140bf8e65183939b62f08c0e9cd3139c50b4e519a2239a43748a6f140e0c147284e699a2201f43748e689cd7139c50d4e699b121c8415b8d3112c6240c3c78721067a1d442c0874d17a20ec44ec867914d20c6453082ed03922484219842d02fa0eb41228aaa981f06546074e6797a2296a6c4c6e914dd344668889a0981330246c44d119a222862732c4970b6d398e15b8d871b6239865508dc91b4d396e03480670d7d392e39083c51c8b19fc3a74dcd82fe0c5c2174d8b8ace28322cace4b00da01c42ca85b89a2334446c58a729a23391439082b700fa344453985590ace28ec29d86f31b9a28ac0ca8e6109d2396a730c1950b6605fc72dc983061201fc6f04e4b80da01c42db4d119c8a29b4539872100fa0cf472d898302fe392c4af89010ea21d345e88d11076219e45338317085e10cc1d28aab04da248272fc49b00662142705c2b706e2382a72ec07f09ae12fa72dc309056e1bcc51586f100fe29545848195059e207c56185c29cab147425c4e518e420ee46c48d770ea1391603e8e450f2a362e7288e55162e210c6c54e59860a281272aca05120e3732728c3b9140930264228843108220744198ae31b0e0d2c60483489b130d9c6c44d8b940a0d9c6c54e458f1229ca719c5e90ba5369e0ca8da680fb01f416889c1136638cc7288e550ac21e344d583b90e4226cc3a8878d1356235457e8e451001395616889c11366158472a4c1d8cfe0a1c60e4e559c660b444dd8e51138239544d9437586ea1926324872c9cab39544d64e3b9682215c71d84d09caf14a462f4e558e4239543a688d515fa395c722c5291c89395e375891a9cab19e46f789b69c6b215c5a0887d1c6a12f2729cbf50e55394616889bc852b0a5411b83750e5938ce1688dec983b30743a74e09861605ac20547d18f8a1f4405384d09adf11d421f42d180fa0cf404289a505a233cc1b98a751c120c14504878d14e235bc52c8e278bc2384e320872d1c232324707c8851b4138365fa858e9c13269453a8d6f14b2242441188cf181a293429485349adf1bac53a4bdd9a663032168c08514ee1ba4168487389aa28ba3bfc7b30f710b460428a7483870adc39288ae810b0adc03e8721010a070c4a489970efe292c1b98e090f1a27ec1dc830505a2288443987510e9e384c6b78bdd1192230c467881d10621eac6d8834b080e04fc65cccb902dd2f764a48c0d0a3e2f744838e0e90e70c141b982b711ae235446e881d15fa20cc3d58db1181a0d2c203851f0a6204cc70b42d1860a0ee439084b510e612d418283b912921c843a888d515fa0b4427a8e329c13070c03e80850efe292c3908a471b8a0dcc390872d1b2319047074d6f86e60adc1848e4d1032208c41888cf0696303409f851f1c1121ce43984f51a4d319640e82cc8eff265c4a48721056e0cf43c1877f13f6291c1dc8367060a31944228843108220744198ae31b0e0d2c1a4875118131d3c09f8265150a19ec6c841c3810a30246b781c3132614a460688c315c61c842b0874d0cf226446f7899a9be72bf44134d6f98120214390807d038637cc713878d1c1a1c8470889f7060a35ba713c56106e61c843a888d515fa30343968529145219047134e1f965630326f9c373056e0f1c1e283b91be627dc2948c0d1192233442b881d10fa393426a84bd0ac2387a726c309171137ce3c68df29c932cac1664df39be638ae71588c89be70dcc3908c0d19961cb42968529128628a43248d669a3701a468d4de7910a16fa6dcc3071b713026042807d038637cc5168c09140e15841dc87211ac13026724856111ae39344c283311bce2d041d883c313b20bbc26a8c089c931584390874d0cf229846f78a1a9c6f02bc1774df38f06392c6f94e2b8e4236b26f9c7211be62c841dc89f49be71c845908721077215843a6867913fe37be2f985d29b4b0ee46b9c3671ae5343e1dc8750846310ec22a41c38dda02120b3ce490a1502160b380851be628aa042c1670e420adc71b89a102ce343c5248309096a0dcc39082b70386235c46a881d15fa20cc6068ccb0a5a369411880849b4b059c0e188d515fa292425a8e2a838726840b3807d0e521e5c68782fb14920c242b0898305ee1c843a8874d076219e46d281c3181936964d0816700fa1ca43cb8d0f05f6292418485610e421d3433c87510762260c17b83730a5a14bc6d281c3919222140e14da58dee29544ae87210e5a35963268d669a1f29244d087211a1e35945158529181a230c57185610ea1343e52489a10e420adc6878e369acb1c846b28def1b49343e25a87211b4a343a703c52b1c0d393e24c858a9c9b235c42b807f09b612fa0b3ce4b02cd34fe2c6858b026a05b424c8d3e9c971c8457d4d69877232661b38c9882cf35a40b34e4982aa1442723ccb902d9390e0e485dc9be3047403a809482cf059c5244a798e4234aa0b3c1670ac2268453c8a2b06121c843a883c5078e136c03f895d150a364c6c38d5190421ea425f4a7994561c843a88581056e257453c8d511ba937ae2378aa09b23201c10641678e420cf40b385611a21059e03e8df10ac2268451583090e421d441dc83c5056e136c03f8e4314e628143c38e1902ce06446c841678612136c03f8e430172059c43d88571bd5)))) (q (q (ReplayFast.packedGroup 6 0x217a74cc1950bc20a3c6f3884508093a5e38f8bec9d2b1c0c55a4e9381be036c0a581848027004c00684549d2313540b58b931d1f2ce42c64e8d9cf622aa745c6a510dd3a2602f86a310dd3a1e1ea87770ec93a16320800a9d07000c0008e818bda21ba73fcb810e6939f600180011cf717cc4374e7989aa217c5548d8e9cef34c45a24e75891e1442739c00f001a05cc05680d49cd7371c06b4e6982a60fba732c70301460b84416880d10bd398e27388f09cc305343b24e5f829e0612728c65f0cba010a71cc03f007a19d2715cc2d0dcd389e26b807f10b612fa70ec4ad08ad386625685b89c2f04841b04e0b86ba09141b14dfb8bc219ec2de8de398f22c544524dc99b92303a6e6c72d0e560e041bf846b1cbd37160a781809b470f941ad4d9d9b9216f26b2c71b06a627926b0c94b000e001445b4d5f8a1a144c0968477008533be1c1864d0e59307618982ec95bb0dcc28f8ddc922f0b8413382e2921b070418e81fe8b2b145425e4027921a01f401385951cc5173600380168b2b0dcc15b8d5f1c39009e024807d067a243439485cd07521e441e183b10b2a275c013890d15ba0cf439485cd0752012403e8cef122e28aa56ec04900fa0cf448687290b9a0ea43c8859507860ec456e89d7004f009c4c14b4b82fe037a56ec04900fa0cf448687290b9a0ea43c885950172008c50c804915ba01f22e6c90d06e6012439082b700fa17345a583b907860ec460e4d5f80fe393441087a909a612fa677c3730e420adc726895d14aa208c4678c0d0e5a14c42998d64983b28143c88c1c8b9b01f470e85cc99031a1c2ea45cd87722814486872907860ec4024807d0f22173437e8c1d122f1e442ca80b9004628643c8859506e61c842568c811192235c606872d0a2a18c42d785b9122e15640be874d0cf21b6c1538cef008517363c8859507860ec437b88f3139237340118a0b0f22165439084ad0bf611642e684390daa1b7c33c82a7008605f42dc85b70a2a15645fc8c0c99030c2440e890914a930764eb8dcd13052b7625685fb08ad2436024807d121a1ba43c583c313b20ee45038e6b06321c4c3018a1a921b012403e8add121a29cc1b28721056e1bcc51588af103238aa5a5cb011c99243653983b907860ec439082b70f0a275c5028dcd13060c24730890d14552b761dc83c30762012439082b700fa368c480895f14e628143c28add06ca0e8c2a784ab0cd616bc2dc8559084605fc36d89830cf22d2c7264add8f0a275c6e689830612243603f86f11bc62952013c17f062e10cc12583ad025a04a42dc80df095a009a405c4ab0b710a562b38a328457159c51e420d854e1b6a024c07d045601244cf880b125a0dcc39082b7052a268457d87511c961d3c33d890d1192230c40e883106920d2c09f820c921b0dcc390872d0c821bac4cc420d950a1f84403820d1c16225e2b380e8841b08b4106429593260dcc39082b715f61d442ac8295118620c41a580e10ace2bbc4ca480b87860ee44c5898f134230743c783190e26266c3dec5f31321193e0cb85be852b0dcc390872d0c822432024c22b00fa357c024829506e61c84327806900ce375c2f0864119021b02327c7211b8a193c39082b7181a0dd42988533154215b45428d311c95193e1b987211c4e38a214ac04912b20a543de84eb09be260451483090c9d1ef64ac85590e420f1432783050612280c4c0878f02fe16cc28a8dfa8c9f1c8415b8e0306e61c8415b8c0d0e5a14c42998add0f7a2a8444b880b0c9e242440c883115c60d241a5874f027e0994542480b8e420adc3f48721106a235c73243c58dda28a214ace69052901261b98721056e0f1426984eb09be139c50b893f1ac21d4446b88d5103a2d0457e8833181a1cb41ba83490696191c31a810b0f761f94024830912ea147c6ce404982161ef4405820d0092385c28f8a0a9ac3358418489729ac30adc1b9893f122a3584464881d1c52393471c4d619c32282a6a7c7dd10cd0f163908d61078a353c4658ae91ca201a40338dd70bc219043604e51878a353c7288e291ce31904737c8c91b7722146dd4d4f8e420dcc39686411bae0dd46068d4f1c51375e375894c878b1c846b0829592b21c841d883c3078a0ee44ea8a0306321e3c38986ed0dd6177c1768a2914a606c414a8309130205fc219842f04de1e7e12582ac852b06541b98909103e208c3d388cf03ba30343968237052a14cc298879e9abf08ac6eb8d5e9c5739347314e1d9cc228aa6ebce2b0ace29b4390856d1b8a25741b98721056e303439683750c8e190470e85330f762a843f28a851c9623544198dd69c5729b471583730e42303439683750c8225746a78e1c9ccb0d2430a874e9cc7260c2748a189c730f0c70c8e391191398626e8a189c2711bc6b34d5f84561c8415b8a6d1abe257473083730e421bdc52a8b091c2539865158e518e420adc7018e198e4230341ba8d4f8a6614c46b34d11902e233a115cd110456353a60ec4e7132130261448404971305fc2d94903860e2e22115cd110e420adc03e8e5104561ba44b08a6f140e0ee41b38305181108ae3748a6f0f1e39ac3758a570bc206544b1890312c2156439082b70ada159c51e86ed145a398c184898502fe16cc2db853d0a72125c021822b183a39845808e0a983b1c845428e19183939862f08e609cc7) (q (ReplayFast.packedGroup 6 0x3bf604f82bd00be00040018e8910ca3b3472f8b8d11ca003c0068e6b816e39aa72fc03b007206140a681491e06397a779c8eb0e06017c5c688e5056a027c47782f90072003c00682e1013a3bcc06b4d8586f2361277bc379059608ce11984049de7057c0c2814d1dd705247754e898002000c74488eb013e23bc1d9870300be23dc5c688e5056a003c006800300023c2c77b88b90a521c6c6178efd013a3bcc5d24f0b971a23946e389009e1314a46064f078076000c000836304461a644374eeb813e23bc47582f9000600042038ba506ca3baa782c5291d5d3c0e1ae876b075d3c0610e83629d6b1a8c75a4eff90862bf45c54eed8e2a0df4470882717ce2bf458b884511ae33a475782cb1dea101c3a8874f047611bc088825f02722a8a68bc2750c512ade13f83f680bf3b34374805e907f087455b405f9d9a3bb44828775057a027c01d80390006000445c83af1a2e3bfc38d87170e322194458883f0ae21d843b2869f0d420fa402f4d17813e23bc4758039000600041d883b310ca1d941ae85711a2d3bfe04f88ef06fa3b3477689050eea00045c688e509d623ac38182b505f2003c0068efd080e057c06b809d194e30bc28a85b29ddb000c0008b8d11ca3b3427588eb0e060ad404f82bd007600e477b88b9075e3bb438a8e2a9ddb2e3447288eb0e06027c4778715077a0df415a82f9001e003477680d702be101c77ec7e910893bee1be83bd056a0be446b88dd103a2f9c3d582cb05be3be60ea8ef49bb31c5428f85671bb23aba77bc6e91d993bd61be84049b6f088c1b043bb8e060ad417c83bb1b6d36be1bd8dae9de7057c06b4ef181821f125d2c2f907662e92777c67b18553bb64758703056a027c47782f90006000404e80b702a20b840ab83b31dd70d744324ee98d322e7276fc2b51dbd3b9e007800d0002036c06f814b016d3b7e7018b8a971b000c0008b8d11693a9e1d7835c971b23ac15a809f11de0be40018001171a23dc37488b911fe370e1be8bab80fe14a46e1485b80fe135c42d8b92971b23ac0518703056a027c47782f90006000437486ed117223cc1be807f09ae398c5e982cd0ab220644108a9d0f522c441708b93017a0ef428a815f120a1dd42d9409f80060004480809f1d952d2626b8b930ace2f5a04fc0030002240404f88ff8dda22fa04fc901013e134c26a84d711ee2d24472409f9202027c37588f8813f240404f88fd91ca004c47844df89d62d22009c4ed1cfa004a167c78d0c061c4a04fc8eb0006000426f89010dde227447e890511f62e3443488ab0be6027c31886410c6e23fc45886871dbe18a204fc2b505fa01fc0ca82cf10322a7404f881d11921c5438088e1175633bc772872b03660e142988aa2971b01fc38a800300020cbc2fa8ea7001619045c6852911ee1e3c731871297572eac40c4ee59c921cb2771c67b18f93b8613a85d49dbf08743438edd8396175276dc1cb0bb93b6633c85dc82871c041e582e102861d4276bc2b5109919261c18648813f1c041e5809f05c13b562fb886e97572a745d54ed38aba1c7c3a884fb07623b46070835c8187007c0614389871220e63dd883889bf137c766c003000222d226fc0010006137c765c6e911712d2e426882715692d261988b4a89bf23b447e88eb1692137c48ec91d11d13a6e298872a89bf000c00088b51d960dcc48283c305721c0400180011d36137c27588f310fe028c03f82e115f32be41664e9b8f1e24141e187011d36000c000832f10d20cc443f8ecb05721bac47c890910322a7455a4e9b8e263a0c15e89050006000474d4b4b801e00345a54ecb801e003417b82fd11ca2404763c4eb16952d2647e890511da23ac0018001123a2274000800311ee2d2460685291d1322fc37688b4969323dc39083c31691247600180010dde22d247ec8eb000600047448ecb1d9a22e476383d507ba0f7c02f85790aea20fc48e88fc98831fa462048fd8e06000400188b911da1c6c15c85591a1235fc47e4ec78002000c7448ec70ec53b3e3bb87629d9b23ac7448ecb0e061dc42ac800300021bd43798763113a23cc1ea83dd07be0ad4476805f0af215d4684883f11ee23f439385171aff1fa46bf4ecb9d123b2a20bc4170b6537f62b18dfc9d97000c00087611d8f1ddc45a43878f7620e41c34e8b81f63b1c2894e8991d63a2c7444ec981f61432763c62506c53a2e0018001116a0f7c00180010eee1d942ac85770af605640a788f71d1621fc37486ef0dda22e444e88f3123a39e26e4c5e11b913a2e007800d0662035256ec07f15b93a26744800100063a2a744c00300023a22762c39306b53b0e1c6835a9d8309cc156410f8816043c2024ebf8ede1d82235c46b0971045e08b84070222043425e4117822e044c25e4ebd8ab6162a27cc0e709f13aee0df8eb9853a0a0275bc5710ec93ad6352805e9d6708743144eb1877a0b7a60dc7211835226e44d86829d5f1c545c54ead87b62bfa6edc1951bb53a9e00680111d4d3aae2ba8ac49cc315dc02f4e5f9cbe39840c24ea9813a057c06a4ea78552080a752c6970d2a017a751c03b001a00440ff820304de0aba750c7a7051e077274fc5df000600043c787750f1623bc482800b0e2a190454388fb119217d474ece0f10d1353e6a780be9d373a6c02448e3851e238a74dc5f510dd2f4e26b807f17a6) (ReplayFast.packedGroup 6 0x400b40578002015a00cc0010031244600089108ce300043384c6180023182625c001189533460008cd096db00045b64b1380022c4a1d1c00107452ab60008aac808700040214aab80022aaa549c0011525398e33c86169c3f1c7c2b3874c9b8f17dc2ec40d789ca035a67ac00119e9345e1218220968b0ae4426491d824610c2482c127030523e646b88f7910a16f2478c56d07821d52477c5610b1504e61be8734817b02842688139017923ae2688b450179137e18a83cf18f5017e0008019002e0ad415b88bb18862192006c4e7059d000e3028712800324740018001116a23c400680030002135447b84df001a134c001800100be1ba445c88eb0e2639f445548eb9e2223e400180010f1e1dd43c588ef120a002c2f088ea80bf23c4006805f0006000418f84d710fd23c6001800111e1239670f8ad880271a74759400d8006000402f800d0026239418f88b492031a642ee48fb8d321d8a474c76d0ec5004e0018001001a017c00988e9062622d2479c1510161004e0008003002623c676688be91cf159c5e842d18d8a16d20a3c5f1164900ee2f68d988027003402f80030002004c45e83191169004e1fd807f1e2223e415e80b9001a0b4400180010026074c0ca833b1722217441182d306fa3b2a009c8e70006000402f800d063a22d2007c0a1001d004607283b7028d003e2b484d0801b003c001800111e200344828011116a000c02f83db05da1ddc00985f3039a09f43b140138eee017c1ed82ef00023a9474940118002000c007805f001a24141ed8f12801b23c4001800100223b54006401180221c5478888f911e2003c168805f0076000c00088690026002c32088fb12021bbc73e86ed113a23cc48a8865079e2c9c176809d03920ab46e3878f11ee14a439588c9168232125d5cd170399004e478800300022eac00988b497570044478800f00be000c000887f17562194593809d116a000c00086ef059e227427184e711e623dc2948c8515522e4a5d5c01111e2003c16880030002240437782cf113a138c27382b706e623cc5d588f68023000c00088b90dd222d2006c05f001a000c00080111e05345e13e8d169b8f0004389843302963bb2007c0030002003c45a490d8ace1342476c4a50da900e60b580bc801f000c0008ecb001e23dc00180010dde227447782d11e2223e401c890511da1e2c74f800b1d4623ac2f0886891db003c47b8003000222ac2738e7d0e2523ae38a8f1111f2000c0008641151223ec464890d1d3900e600180010dde227478888f90eea00e44768e630e263a0c005891509bd00e602f83e50ec60bb43b2827d11d5003e2c3800f0072241400180010dde227402f8ecd11e623bc16880b900fe05ac6e382ef013a02f43eb8ae71d5222e43b58e929d5314a46c74e9399e21d926e3c05f07620f946dc88ec8073000c0008ea91d95003e4728dc70072003c0068e929d53000c00086ef113a3b3447988ef0a523abc46488cd10ae2d0443e800f001a15845c98c850b1a3aa44724ecd8dda3b32773c3c11545339638f8ce49d6b1db43b24e738ab6134247ec7191715137e78b88e685a3000c00089010dde2274168890511fa21fc18484de91fb017c17b8003000223f445e83db05da1ddc7398f190ec6000c75a8ee69d4b017c73983db05de1ddc01d871301961d8c2198ea51d8123f600180010dde23f444e42d18006000448086ef113a0b4447788fd860a137e78c88e685a323f4480805f079e23b43a3800300021bbc44e8f1910d20c2447286ff09be0b4247ec00300022404377889d1e2a21a418488fc9e2b000400182f71e29321637f8c849e3300040018f1790de243602f800d002217d44864f1580be3c4e63d886e9e23000c00086eb11693c3e28584930c4d3c3634f85790ed13c2e09b81390ea13c1e13882ae9e0707fc0e0886e9dfb1dec7564ef384f60732776c0cb01613bae2f3886e9dcf09f40e64e89851e0df46414e6b880a39863968e5f95fa210a653c71b0e592e6638b872e971b1dec1ed876284cf099c12d840480bf000c000805f11692d160af8b9891d715d473048e189ae217a423c51f0e321cba04fc51f0979017e02f86ef11d1017e04f88ef11d6329c48283bd1e16397c02f88dd0f563bca02fcf0b171a2394006800f11d60ad4381809f11de0be46538905077a397c170809d01ae057c1dd8ee700be23dc2b088e1000600045a287550e2a09a477988b9108a211c379881d10fa23cc26a89010b1a0ccc54288691b0a364a72fcf0b1cbe017c47b8ca7120a158404f88ef11d60ef43818b8d11ca0ad417c8039001e00340018001105a2f9c776880d108a22e437988f309aa134404e80d702be3bac0c24e5f971a2394007800d00060004735805902ae053406a8e5f1d12072a72fce6b029a2e34472800d001e055c06a8059013e00ec00180011cbe0aac744c3331169397e735814d171a2394006800f02ae035c72f80d49cd7027c02f8ca7171a239401c800f001a00040c280b707ee035c06a827104f6397e478809f171a239415e800d0006000400884ed066e3b540fe4ca780be2e3447282bd013e003c006800300023a244328ecd1cbe329c1f48e6a994f027c15e805f0002000c74488651d9a397c5c688e5001e003465380d70e1e0352653cefd00b200040018e8910ca329c0a88f070ed1))) (q (ReplayFast.packedGroup 6 0x26125f9c76316ef1c142e94b5b87da286c2f985d315a31a8c58d85d890370704568473b8f4e1c0c5dc8a5f14e61bc437a8a55137a28645bb8a050e760ec41f289ef10362d6c5368bf31b8e26825f9c36714aa1b8c3708195120e2c2440f8819158620c460785bf0692299c31882050d3218a240dc3e513de0fb45028a5f03622c6c5db86a3032a396448385d31a0e207c2ef8ea114d91cee3818bb90f4e297c5398b77140a1bd44de86f105de0bb40d88bb71cb239bc39d881b017223ce03b88f296ef00d476583db0ee2305417782ed0ec605640e386a31b511e9e3818bb917e629cc50c86f5137a1bc452a8a5f12ba0bdc37186e11c6a06545bb80b9062e281439d83b107ca0ba44f78b5b06ce241c536881f10322c5c584828f15861e9c4188843080616fc6d381e3069604143228f608e771bc452a86f5137a06543798a2b14be39bc3b7876d0e6e1cec5248a6d16120a3c756881f15861e9c60781dd14ce06c44804ead92ba1b8c4838d851b5e27bc1ae8ead14ce004c34c87690c4e05542478d509d5b0a3c0ca8633181e222c58a8803114a078c61d801d09321dfa737ca55032a1b8c370876311f619e43478a6714da2c2460788811116223c4118ad50596241c102836506b627ba5bbc1d30dea26f43798a2b0de2295419d898307b61dc45bb88fb1d5a207c5338a6d15862c246074e3594be26845db8dc69aa300d4002800712212fce3818bb90dd61bb43748313063a0c7c52b8a2d137e268c4c284d716ee01fc6a84be182b20bd25dcc9d90dd2275a40dc6f5137a1bc452a81950eda1cec536835d16120a3c4f781dd1036241a5dbc9a10382297a58dc0351635259e0038da892c728b46428a7692bf1f7442e494f89da115a01ac035129e1bac4af495b8a522bb24a9c3c319ed252e1be894585f22fca4a0c3e505d924f66fb872a925f14a46fb8c3c9257232471a88cc80df027464240618e360dcc772405180fe0bf4166404f86da238a026c3730e5900de1de8e92806b257c030896700de257c3768be112c6256c4af895300a2013c0268f311266250401b892b176e252c4a280350a520cc4199893d125e39bc09c49539772257a037c06f12a53cc6377895e9283257c79889411ea13cc64af806112ce1dac3b98f3112c53db61b68f411cbe238a7b5c2fb032a36845728c44907306240d4438b90720e2a7b4c21f0c513cb60dc82ec9807002404c4bbb87662eea5dfc32709ca024c6714037806e254a4a0c06112ce1904601895a89c71a243bd807187aa1d8a035c60908b100de05c894109c62efc01b8bb700e201ac78ac4f108a100de2dd803708852efe4a085f309c616ec5df44e389c6257a171c2b505c53c1658a85be89c7138c4a0406f8ee601ba342cf150d0937f61ed8b6e9a6b17cc2ec4b5b8d1e2d6a030c06112bd255e33c8ba280c325044a98061128a138e271807100d63cb2030cf05176e252c03089530dd2258c38a89570a5230f446488c3119a215c571887d0ac21bfc26a8b21174612f42c68dfd04d638ec69a4f6797f61d3a7b2c52918793d8e5fa8c3c9e0b3c144af867912a637bc4a04f6195421ec400e4f059e0a257a7afc1c71ebb06bc0c64f05976e252c3748f0512c63d6e4618ae317453c165db894b009e013402886e90dda1bbc4b189451e0a24ca4abc64112b617b44ab4c8589aa32127acc6450f69338633d8ce118f13d5e28c8b591eab2d3c61e4f53840608040c381ac96b315745ac4f518dd2258a7a7c2b505993d363a88f4b8282134273ec38100db14cc397403580da01ac01a80df01ba01cc04c4bf1851239f2037c07100de1a3c5f84b03813a2c0a7a4c30100fe0df415a8af915693d1e33c8d069e8b01fc1694f43814215b42684bb792823d0c5db895e9e8701c40358c3912bd3d0638d836d0e593cfe1bf8404956b0ef455a4f3d844218ba79dc5eb14f907be2ee85d303de18420b1c1630b193ce617a81ef05dd3cde0b084069e6b03f41b04f338c6e16fa798c64112b53cbe3208f299e5216f2796c5f308ad3cae07e8510980701c403786310c6e300a794cac311961caa793c0b500f13c9645481ca9e47037c06e8073016d3c861e78f21023a2a32790c6f9007a0f3c18682d905da0d6c1ae818b023606a40f2842a9e3f0aa436b4f1d874a2a4a78dc6330c2d388e5738e229de70bc477982ee9e33087c3164f17872a0e5c0214f158f422282789c55d09f92ace31082511566312a12ec25d1c890dde395872f0c8e0ddc3da4f1186520cac0114dbd864a36f44d38b9389ae2e4a694c27f07f2016c356413d890a04b4021410b8a0213dc09e810b1a513c0e44285c29ddb12b426e85ae907717c466e43cd86e60e0c1e6883b0f693b5638c8bfe9aaf0f7c37087630eca19e42ac857b02aa15dc4e589cd0a32274434c868f13a6275431a872b1196230c44a8d570c32270c10283629d9b0f7c3b24ecb8ee224de35283dd0ec522ee49b8007000a22ea759c78705521b7a752c74f1e16097c5424ea3895a1e442dc4e9f8bde366273ace750a193a7626a80811d062ce425e487f9256001c002887e9d270ad417c82de9d0705a4295858c9cfb0a345514d5f8d32174a000c0011abd173600085cc9ca300047284da9800236a2686c0011a1934760008d1c80ab000402a4d0b8002342a281c0010a05014e0008052802f) (q (ReplayFast.packedGroup 6 0x30f45c786310c5226e2771c6ed0dde26bc37489bf1f523b8c4e087750aea15dc2b887631f4e24cc4d883e707d60f7438c851f1352269c4d588010572380a771c6ef1dc626da7d9c35d13513ec67a08faf969e343a793cafd1e813b8e7d48e150dde1ba44df87150dfe3ea42ac86ed135e1bac4da89bb0c823b8c4dc8f271362147c7d5cbff18793c9e37786e9137e1c542ac856f0ae624cc79388c315c61d441d88f7b1352343c2c089ab134e072418c82ec9e4f1bbc2b7857312661ba44df86eb136a26ec320872d06ca3eac31786290a12117c1b08677135200f4128824d1e8226ac7d7889d0bba1e3c37686ef16360724218817f01363c9a7d7c1c503193eae37786e9137e09d410e827704da17544d487050e1a3d0421689aa9dc71bbc37489bf0dd626d432087150ab21bb44d78bd111ae23543f48afd11221cb461e8ee3135a0d9428f8205068617cc4d889a90baa15bc2b98b1b06b53ea62ac86ed0dde26bc37489bf0dd626d433c84931f3a3ea44e086ff0e2a1d3446b88d515fa22447d5851f136215cc499827904fe1a4c34e89bb124a26e4771872d06ca1fa47d6c35b068626a27d5cc3d171e19044dc868713753ea624985770d4a24ca7d3c6ef0dfe27043de87629f4b00d430184ad09ce0b3c198832f0046115a7d0c6031f413e8e35189b69f43139c2274f9f85723e5a7cec6ef136d3e6e4d482b9134d3e6623b84649d7b135475e4bb385f22eca7cbce030e553e564f3819513193e4e17c8305131538d63768e349f23144c285812101fd3e3e01e85569f1b27b432089e69f1701dc07f4f899356269c4b589a906020ecc71e48fd9f123e2c32089b513fa23f45194f8b9376280c47e8a388b9b00d400285cc9f131cac38c89b1027227e271ace3513ed33066608a210a3e28c27c3c6e914c13e1610c835a9f073e04289850b024211f42ab4f81891211cc2594f7f8756144c28581210902155a7bec1bd05d900e603f830700713dee01a821d18953de609483ae9eef0c741b1818b03993dd60ac8eb09ee70fac7b74f718d3e1d827b7c6a10ec53d86198842e962309fc35548eb856a028c03f84d705fa3a54413882d15ce2c4440684bd0a2a23aa57ccaf91d293d4601a8007000a22e27a1c45508ae11ec221493d8f7a24f2798c02104053bee01082009d6309f44b3c03512cd2e16660872a927b1b8437586ef0e061cec5c289b713a2293c49e87630ed21ddc3b9870913fe297417682ef151219040ac88c91aae06f46ddcdbb133524f638189d10dda289437789b7170a1cec3718eb10eca24f452e86971aae15dc0ac8a4305de0c7c18c897d1b8627fa49ec6e30e762e1438189d11d621d9433c86eb149e1bb451286ef136e1b84320893d148615dc6ab827d05da0c7418c899b13fe1784744493d8c821b84294893c9d631bb451286ef136e1dd43bb8709148627fc17682ef1b8609f44be80ad1aad0f361be83cc804f0af40134dfb8c6637ea024c7470091021615e8084956b0c0455a4c3f8e023bea5e9c2b517a51aa617e8c3e8c9f18ec32746a78d4e01743544d3f955e34fa1e6c3850799009e0e980269d330c1474c4ead8c82320a71dc4d71c75012615e8048810b1d1c0424cfb8e4233ea55ac6ff15692b7615b8adc9bb31bfc6ec4bd385fa2f4a723c0651c8d31d63908c749cdf1bfc7a14d0f8e42343a6fcc7011d6130fe3818c3e9b870c1c6e1400f89ae003a6c2c3051b09369e2f08da686eb1c6c1ba4d0989263422026c71b009920ee349883a99cb1bfc672490d8dfe24322c0c7210b0131de3908c769bbf09d46ef4d178312345a5c2c6ed144a1ef439d86e11bf21a7c249869514b61d9452e8775148614a426a8b849bf31bbc4db86eb149e1bb451287bd0e761b843b187750eee1dcc52189ff14ba14a46fb8a888f7b1bbc376873b0e061ef44e88a25136e0fb41f583e513d2355c7378ead14ba2a542ba8df914853ab639d87bd0e06274473783ed07d6355c37789b707b627fc1be83e513d21bac52786ed144a0ec437186e11512230c41888370692081475687610ab215d42bc848f148628d4317852919da296a756c7bd0dde26dc3758a4f0e0627441ed89ff0e761b8454488c910ae1bb451287751cae290a737c3ed07d6355c37789b707b627fc1be83e513d21bac52786ed144a0ec437186e10eb61d7c248869514ba2a2446488c3103a20c4483834b1426266c070831d197e1824289871312fa28d4269830715b9355e01a8007000a21ba3dec6ef0dd61cec38186e10f7a273c4d38e6f0cf21a8c35286990d1e1d6c45d89d313aa355c4e28a891d43232c44a8aca9cdf1ef438185d317e717cc4e347bd87621cec1f683db07d60f9440d8c3717e6385437786eb0f7a26ec4c489b5135219042f08f4111ef23dc4644c37806a0fac1f686a315a2001458d870d0b9a0bc23dec37d0dd61b846a88e151c6a1ef44cc89e714a635cc4218afd1e122a1c4238a41124a28cc2b78c369c6b1bb4714899313c228a46d4c30512291ef66d487bd0ba536a61be86e30dc2065418282cb103a232454485d30bda303e2f98a1697e71e9c35185d316b717cc4fa47a7806a001c00288bc8e771c0c5dc87a70e761ba45308b5b006a1ba437789bf0dda28b43758a5705de0bb463d81c9038e268c5f986a30d321a3c6d48a6914de02b431985e116fa) (ReplayFast.packedGroup 6 0x1334377870f11393ece05480529eab12c42e98b458e161c142d7470f8dde08d44dc8fb30dde1ba44df870f13561bac4da823513723b8c33c864111fa1c544db869b12662d144d38fbf07623ed47aa87529f7f1bbc37489bf0dd626d44db86411ab630f44658ae918f226247ddc31d18f5356e47e86ef0dd226fc37689af0a2a147c4d8850d1a2b0544646c0f907e6014a5a2c6ef0dd226fc38a88fd0dda26bc7d48b430a2a147c46a89b115fa14347a080fb13511c3e37786eb136a1ba44df823513723b8c33c864111fa1bb44d78b45138226dc34d89331a2a323438787090632269c7db85150a5226cc0bb85b2991b1bbc37489bf0e2a1bb44d78d5b134e3edc38085290e9a26cc46a878f02ee2bf4646842e9ab71bbc37489bf0e2a1bb44d782ef19d602744b586ff09ae35e42684d158dde2d144e0867911fa1ba44df8fb507b23edc4d34b458dde08d44dc8ee311fa1a7c3bb8ecd126523f6377823513721ba44df86eb136a15645a28d150cf2124c771893311fa356c4dd86411622269c7d98fb78e2a30f43808bf896230c6448d48fd8dde345424986e9137e08d44dc8ee3126605540ad8b450ab226ac47e89a71f6e26ec34489c10e2a2c427dbc6ef13561ba44df86eb136a08d44dc8d1511fa269c5a285590c823ea47d9c9c10d3226da7d4c715187a2d3c5a14ee38d3a26da47ec6ef135634542498679168a08d44dc86e9137e1bac4da8d5b1376190447e88cb15d231e44c4831d12363ac4499827f05d9246e0ac815b05dd23f64dd89b50c82246c47e8c3d0e6a26a44e083651b4608742bd89329ab73454377823513721a1c4db4c3784820aaa588cb4311aa2bf4397880106ca3eca485c1bd16dd0cfe71d858c846b1bbc11a8b1113763ea434789b6846b1bbc37489bf0dd626d430986ed135e270461b86ff046a26cc29485611dc619e419f42358dde270437f8b1113763eec3018c370dd226fc38b86ed135e1bac4da878b095a139c7d282350e2616bc2db89ab0cf214540938fb7171e26c44618d5b15c605243a78181077a242a7ddc6ef13593ee660d8b4f1e81356e28685151ab53ede37f851f0ace3b8a7d6c1bb03fd30de37789c1186e3ea63778b111f713e9e0e485d4986f19e461b4fa387863d6e42688d50ead3b8e38b8bf9171d2d1637786e9137e1bb44d78529168930de37786e9137e1bac4da86ed135e3b8c4d985291eb62e3a588cb110dde3b8c7d34b119a2a1acc37786e9137e1bac4da86370e2e184c7d48fad0eea1d943de8fb51f2e3e8c13f86ef162224cc61b83e91f353ed613f86ef0dd226fc37689af0a2a147c40289b1092214340a989329f5b1bbc4d686ed0dde26bc3098d150d661a9c7d484e70be61ba44df86eb136a1c5c2ec827d0d5a1244246880508ae3cbc5c385e109ae2624010896a9f531bbc7d3c9b30dde1ba44df86eb136a345433c86ed135e14a46adcea1171d3456377889d913a26da5a2cee31365227637785d30be626b2402c6ef0dd226fc37689af0a2a147c28589b0867f1bbc4dc89b70ba61c142f68761137619ec4e04265806a03f407a80fb08c2117c4998043113a086c7de862904fe3454127835a846b1bbc37489bf1dc61d844e087151f4e1bb44d789310dd626d431b823511ae23543f48afd112230f45d785310a6618745658265068608bc3da8805041508d637786e9137e1bac4da8235171e232c44a8d5b159508d63098b45006a145477186ef0dda26bc37489bf0a3e26c4285850d0dd626d4309876113821c542c38fa70e9e2b2c1d88893112a1fa44658baf06ca0cfc4d480fb01ea03f41ad82351266116c02b821300852d163778ee30ec227045a289b89ab71bbc771876113822d164db867b1c2a26ea11ac6ef0dd226fc37589b5137218dc4d98ee30ec227045a2893104ae15b43e0884f150a1bb44d78d5b137619ec56588951122232c4528c3d175e14c4299849b154208d435e4d5b8dde356c3778fa90baa26da7d4c05d04de32b42324b4580ba1bbc37489bf1dc61d844e087151f4e2d144dc8fa91f761bbc37489bf0dd626d431b88d711aa1fa457e8891175e18741b282051f593ea637786e9137e1c5437589b507622c6c3a888d511222b2c33d89bb136e17b42ea4b458dde1ba44df8ee30ec2270438a8fa7168a1d441d88fbe968b1bbc7d38ee30ec227047db89b11f521454286850b0dd226fc38a88d515fa3ed413b86290c623ef44d48f4113560f5c5a289a69f7b00d422f80f501fa010c55980549f6b23544198afd11ae2d0437786ed135e3e9c771876113823edc4d88fa90a2a1434285845f1f7a038437489bf0e2a3dec4d48fb513563d041dc836d0c620d041a64fb5806a3ed4217842d02fa0a640214fbd806a047c555821100853ed618c8331134e23844b54fa98dde1ba44df87151f4e1bac7d48fbd13723dec4d48fbf11aa2bf461e872f123620043188365137626ac1508fb50dad3efe01a86ef1ef626a42c08d0f134e26ac18c82ed04ea09bc2168433024a2aaa7dec6ef0dd226fc37589b5171e230c5718fbb97a23ee64dd8e15136d3ede37786e9137e1c5437689af0a3e3ea45ff86ed0dde26bc37489bf0a3e1bac4da8c3d171e211c318864113720d944dd8f7b0c5226a413688010dae26ac7dac70d08593ea637786e9137e1c5437589b5076209dc3a888d515fa))))) (q (q (q (ReplayFast.packedGroup 6 0x424e5388a531fae1bfc848c8f90ea1423e3058611211b06ec2ee508b91022b8c5338eef14e91e8e0fb84430756110401f844b089a1e8a844c5291485421e67c85c1210b158452047a39e3200241d8850b0a2215bc1aa8a7b145641dc37a874501323b8c3cd841d08320f3c06f89830f4641d283bd07714e5420e2948a40a0ef41dc5155081830e177242cc85310b22b8c5618cf90e2a1d4283bca7b14da29242948b8714cd07de2bc907703ee1bac2bc907703ee1bb42bc83ab0a1541fe83e897509b2288283ec4d509ae25e283dc529170d41e638189d0a0ef142c22d906c83ef17240fb83551ce907de0fb85790a1612443b05073924a41ca83ac82713ae1aa44c15073962a2bf483887170b7a2942838ca870e5627dc29489fa866f1c0c4eb41f78af20f541f2805b00121e74285845b09120eac21f8e7509ba1bec264844d06b203d42d880b70086060406d833703ee07cc12a506f88b641b43828794a0db1bcc835c5c9088541a64808d56a0cf010c22f8d0aa0cb055c0a88362a0c709ec1fb506182a201dc05b505f94c2147c51a505d807e01041d6505b8f2213fa459c0071165202e3c8880aa0b311ec24085b8a0af0f5c2195055855217c410050539cea339c28850518d161a342e6504f833a3eb25aec4ad16b9413634c8768a097068416c50498bd61752823c3ab08a541161f685770ed1410e31a8e889bc739b43198de2848b05541b18cd5048a088a820c373009a3446688834aa07f145c6c748e98d2e23a281bc31b206d40f62fb9038a07715d475f50398d46175a81bc3ed206b02b4179503386fa101a818ceb10bb140be2f585d8a05b1904395502b862a1fca814c3cf06b9409e0e085f10bb1409613886da9167001445950238926056c13f8006a0430f6458d830d07ae1734178501f8d3a1a6c2e6501d8d221a4c2e6501b8dba1b5412682aaa0331a3c3bd8766a02f0c3c63d5015851e320a809c1250301404618787f2a01f20041a585151ba5403601184569efb0c3c7be500b83920fac1764fd38d461a942e645ad8f3a1d820c2c0db01aa046c0c285ad0ec109861f28768845b15cc7e9419984c208b40cc4b1d963a163a1c4ce7901462fbc5e985290a56149c01c81970711402634087c09d670c5c5934ea58be23aca6f5c3df0ec533a662a87630d2a17323f9c1c105e10e7e1cf839d008508de286850b01ea117c02141d586fa099c20282cb1dee07540ccc1b50fe60662088c37d0e2a211446488d71dea101c6748b8b046e3a940888deaa00f237c6ef4b19880a2c641655005863e0c740114ccf8732333a6e2c5b91b8a16ba801c7250e46278a5d3cba71a3538261478e088687235c46a88910fd20d0c30c421b8436001a800c6a50ec51b3e36785b29fff0e441c780429ffb0e6c1cc804284730f3c1764233847208ca7fdc21306b53f561ac8fd495c313d44918ae09e3b292428b8a3a806b00d478e4ab3806a2aca09ec03502793c4601a8f10800300d40004e51806a3942686c0351a19347601a8d1c9a1700d46854007806a001a002c035000919c601a867098c300d46304c4b806a312a668c03519a12db601a8b6c962700d458943a3806a0e8a556c0351559008e01a8022804b00d40124043806a010a555c03515552a4e01a8a92847b08f41c34ff99b06295c3748a549fef08d44de86f914a93fd601a835b06ba085c07a80429fe717bc34885d69fe3259c2eb4fef806a150c29f80429fdb093c0d648f58dc623d26ffc0351bfd313601a85790af631327f5c7631d620bd27f4ca71077a280a7f3c5b30b6e11f42584f17806a3c5a72fce5f1e813f962948b8e9fc700d42f98453089e13b401146c3806a2a4c31442d18d860b426bdc0351af531fe63f86b89fc304847c54cd582b633527efc27d03953f760048443008206b22a6c0350a9215340214fdb8a7e14427eccfd914ee1c6451f4fd98e2a1c7c51e4fd794de1c5453842218c5a189c13c822090cb00d4003800510c93f5613b822080070cbc3c680029fa700d422f80430a7a03bc2864fd18bea17527e7c6a50ed13e2e0a88f8a9f9b17942ea4fcb8a3e30f27e4c5e90ba93f1e58d85dc9f8b03d41b04fc3842e18a277dc6071df53f060ad81530a193efe3c88f1e9f6b0db442347f38fea1fca27fc17f0b6d04fe27f84f7027e039a7cec6950ec13d8e30386de9eab1d942cd84309dc708d44de4265806a1b5c36a82a7095631841d18744846b1bbc11a89b904ca26ec01d8f9c9c7f055c03c4d5b8dba1b5c24b86311ec6162a47ec457113b00d40fa8022900b0ccc671470f891238fa266c8d51515099637786e9137e1bac4da86410d6623f411a89b90dda26bc26685150a52147c40289b31362118422f89b7113a17cc27385d30dde1c3c4e088fd100a1bb44d786e9137e147c4d882351372145428682651352118429489b30cf23b8c7da89331ab605244d385b315161e3c46a8f271355227628684b1168a17647aa8eb1029216d438385b08e1f1bbc37689af0dd226fc29489b311fa1dd43b08fb50ec9133635984cd0dde08d44dc86e9137e1bac38d87150e3226a44e089b10e1e0fa41f389330d3e2a442308627090a243a387c6ef0dd226fc38c89b10e2a270438d89a911fa08d44dc87691d163c347718932899b1bb437789af0dd226fc37589b50c821cac46488570972) (q (ReplayFast.packedGroup 6 0x1d7406b8785216542d60d58254a1670eac84ac51101fa33d2779d0b30e8939ee22281ed01ae0ec484a90d3218a39ec77990b49db717d476d50b58ab2177c85a8440a1b300140054ef3a1a60eac22085f30c12144407e870d002e3bca73dcacd1cf61102862c0d703da111486290d3a12a373c1d58e750762435486990d7800a37fa86acacd116942561d58e75151e00142208dff110f17cc6ab444583da0eac06b851101fa0152207c9d705f228121f8cdcf212a426a0f6c3ab1cea111406b83f1110e43541fa81ed1226142c2ac8493081e1ba486083b10bbe42dc866440f8f0e433c2078744a1ab0eac73a8a8f211f244c2884887875639d41d885df21a2221c0f684411226142c2b790d30be6182463686ef2151221e1d58a8f1226423c28780051ea215c445f8d61116221ac26a8529110e2152489c0051226110a869c5590ade42dc53a875111aa2bf45158a5514ce29cc7f28a48a19f1e1c36d43f187e21ba485650cd94ea1d4446b8885173729545338b9b14d9430686087210e3a27aa860c9f30e4a29aa849d09314e942de37f8a7487e30eac28884410a1615641d885df219a433c1f883d7215a42d62f990b6a15b297c13d827f0bb9429e03a90ac87e30eac288850b219e0164220855900ba0ec42ef83f10be618245318c6d21a21d4446b88d5110a2bf486590a704690fc61f890d107561444220844d0896142c2ac84450762177c3ca8a730b0616e408d818101fe3e2c03a80db062242d437f90c0a19f434422083b107d615c483b85f3219d434668289f10e4a29a2867ca6101c2249411a89e9189e4102866c4410bde180c52f50cb94ae29a45cd8a6ea193249439650c780b201742c150c58c061102861c9f1137e281c48389a2888b112423d8444a183249485a875111ae23544428afd0b7a1cb485fc9fd06fa26d285aca59138229c45048cf915062a22112c19b04a9035e06b8fc1000e089437690b4a17b0a3c4fe50b5a16a297a85dc635009942d613f8d129ebb249485a8a568b8324942e0872d13ce0dcc4da45cb8e02275a112c0d7044a3d742e590232176001c07d815b0a1e339c22f821f087a18a42f485fb0d5d42ee13d90b984320632811c3e707d2001a7aec22501ae0ec42ef8443075611040208f190a16056c8118007163608641f383e11a26297c304860321721bd47ae50b98ab242de6388dcf14c6293c3a888d7110a16f449290b594d218cc53750b386aa1442849ca6d14aa26845338dfb1409373e6e79092844b172411250b180fa27ba857c27f04ee18a2112c443075600fc1125093a12629da851ca630e02274284bc7910db542564408ae30ea229d2704c7ab1c1108961128e7582b6054c2874225801242520e7c3ed07d6001a06bc1cf212e035c851843b044a118431390230a15089602d805d07f2002473a80ff007a089437d86ed14be3d7e2fb8f5ea15b047407f50a38b92428a854c07d13d1428e02d81cf001210fc01f80ff1ce9035e84b81cf00ba016c00483b10bbe15e4548850b1cea116c248848901c203fc01e811d02361bcc851844b089a10ec2d886fb0dda3b8c3b090a901ae42743ce860d189e10646719075162a20cc53989251a0a2cfc2de89e681af08941d885df0c0e1dec0d783ef031a0bac06b8a73215a210c4d089ef1492260c5028e591c7942b66828b151066170c4f390ab856e2cfa854c0090bbe17bc2fb8bcd016e035c83a8b1515fa29cc853c925009a26346d089e6a14b0dcc7b550a38b9210fa84bc5c9212d42862d7841d0b61048e06d80dd0246026284fc9ed140626ec5238db9130142761ed85aca107420c5115097839e016c1d58009088600fc84ac0ff0a21423e2bc850e83db0eac28841cf8b92423c0e781ed0c0610fc23a8a8f0a16156478c86f30bda31b430286030762177c37d8a1d21261d4446b8885149e286c2e1c5c310aa26e40ca899c83db073c0f685f114bd07b684786f3212a123c78c81cf212e15bc53a90930916124c2ac83b103da0f3c638875111ae221437985df1e32426e5338a5510aa29ca849c7150e3a29a20f6c6f300ba07b40209092a12b073c84a850aa1331a9c3a85097951e425622d90939cce10fa847c1cf211e180c2fc8440a11f17240e784411ccf17bc52f41ed85561e5c36d41cf83da1bb40e74859924a297450e8c6d10b2399a845ca770ac2292a353c561148507de5388561148d073e0f68d7103da07dc2ef844307561104020847b0be618240e786a6a10f29bc53b8a6914ae292c31985bd20e72ccc5de41cf8ade3c642888359039e1bbc0d741cf80ba073a439c8731499216646b88850b7a293a0e7c559076206340e783cf0dd208d4530907314ba31b446a885920df399c3d14dcf8e2a1c5c53541ed8b9207b23d1ca4d1cae28ba353cf190d4e12520f6c1f71cea07b422d8509091210fc22587a30b5e16c420e906e8f4707dc3d18e7506b20d540f6845b087e03d4021849108c21bcc52f85f70df6373c53950818ac229226e7c92514da0ec42ef8dcf0bba249453683b10bbe071c638908b1dc633e42b09087132e065452041ed8f4639d41aa86f301ea0d640fb8f190a16124c8478437008629cc1d885590bbe249484990810c1a066c12a81ed0319420649285590762177c6e7d081031a09540e3828318e2422c67c87150ea223645748dcf0d75) (ReplayFast.packedGroup 6 0x3f6c01f869d02aa43ea110c1ab1cce183410d80d707e2104c37d822088272a5c47d857b0eb2240431482751aa10fc60d58e670c1a086c06b86fb209a088685b8ef284372a5c5b58443075601043168167043608820d5ce6701ae436c0d584490896156420985730ade339c28886d109860fc42fb8a5e888b111487b43f1887e00fc23d83f08da342dc53990d10bbe110437e89130bee29d47be90f3219a2ccc3a644138892112c2ac85df0826436c2ef844307561bf401f85111f161b42225d0db0bbe142c20983aa8893177c89484138df6295453990ad08262322222c1bd05da0bd418d8444884f1a940df85dc8357399c308860d01ae177c0d588f90df6414c213855902aa39d42b791251582072488885dd1f1601dc13c803d1ebe005a213c6110892112c306850b1cea339c891910d0b62016c02e85dd0f2a05f42138f8b01fe0bbc00481ca91f3110c1d586fd007e142c28881671f16156453a86d10ade43ec88888f88da342dc5158a7514e63d748688a7b13de221c3688fb10a520f0c4fd8af5139906ae89386fb086e414c3058f5d189a1a942ee8d1304ea09bc0e48055035603cc021825506ca27bc52a89a113ae3dac4de460b8ed2448c28543f18c1635bc86885df0a1615642b9856f14e62b0485b81bf0bba19e48978a1d0e9a235c442910907e144be5ca8c7b0f2a0c6c6e24b3396664422896c40f137944ae02689b2a2532dac893c3ab0a1615c483b512591f229d2891c49119cd44864ee83bd1385447e0bb8ea29b2b36541a4511d843618a288dc009044144666988c729f37313c7cd5101948a440459051178786272288ac50b0de60eaa889c6930542425a47cc9ef14aa299c53989d70c6e23e42c0511183920bd2733ce671431443e524898309b628aa885c9f107862762884d1090786442a886c44b089216ba885d10b13cd442688489cea21721544f551099a3216f2883c0f9000944166b7843f0902142a881c9f10772281a880c9eb0772280287fc195137d43f62a08b6aa1f7001407f50f98a6e2daa209c885082543de4b385cd05e943d61d989fc9b3b36743978b8f18b53e267c489b2a1e7297433d8a5a9b6f0f8c1f08d5696772cec02b4b9b87c236da443c887173543c610b862ca1df26fc4ec86a9130943b685782170c5218b423086aea1d701fc4be40d78b92035a874c53d0085439e60689bb182626e26ffc05b1bfd439660989eaa1c7028c4b750e184fe1d8286fc18d00a943764f08a2f009226ba27fc77d09fd410e4d08a6d137a410c50250db898e2daa869c5611f6d433e0ab815300f2014a812c37306da26aa6cec9e7100227f206bc0d7098e3672787c27f204939d685b90b09bff01741fc4d9d96d6035a455c2a7219d221e44487a9097228aa0c2c2b91b39035e2e48fc11cea061478790bb01ae22ac02b888700ae37fa455cfc1217622aa865c9d5133e280c61f89ba830b3f0473a818501ae2b3411b850b042e35bc865862900aa015c8628dfea197035c0c28e75159a015402b8fc1003241a2862c6030be61aba847c005115539d62e48f0f01ae061473a8fc1211e1bec37684c31dc6432c8628d090009432e1fc83f50a16118485b8b1b10ca173445982f1062a105c04250c59e1e035c0c28e751f82015c3768dfea11f3c3c0c28fc115222c6c8344f0fa15e061273ac3ab1cea431478783ab211d431613f8626830b17240c2444d959a113428550bb800a123c79550b38f4629da856c9ef14ce29cc53690bb137942864db804913d1410615b9040a13742547794b3f93e629dc4e08b3f009942562e58a7495831ab46a844199582270220bc419082d10f623a843ca12327bc5338a6d137a0adc31a90409de727bc53a8049137939ee4f789bd056e0d2a59fca6b0c6a29c22e0c2b706ce0d2a0f6c05d07dd061606b83b10bbe07b47e0818520a603f4379844d0a1617041e883cf07aa31c46e7855919ea15bc4598ef31ea117060f6818501ae414c07e844d0a161bcc7e085df0b822cfc02a83f6967f177c1f38a8f1ea21e9c458886b0e2e18dc2de8ac311962a1c37d89328b8315641d883e107ca373c67a856f11663d44458886b0dfe39ea226c05719cd06160f686f303da061422685c10ab20ec43768b3ea0eb3e544d44b3fa1a2177c36845c1967e41d422585c0a0eb142c673848921412cfe59f90750be6170283ad0b713de142c6b785f70df601f2779c86b116239ee31b9090967f1bb452f46d194ea42dc3a888d7110a426a2e0cd6f0a1511360f686ed1f82061485683f4888b01dc058441390aa299a0c2d0d103da035c1d885df20a603840a981850af21d7c3ae85710826111400288651ea222c443586370b7a220441886fb1dc6017c59f4445876209c41f586db0dda038437d90d1137a313c4f78a73124a4102209c44908f612ba0c2c1ed20a6054c85390d101ae0ec42ef850b19ce11d4248848900ba10fc02b82290896113403b80f300861bec3768ee30ec211140c283ef0836106420e841304aa037c0c79075162a2bf42e090ca830b054c85383db213a16c40c0818505d20c6c2ee860c888b1b44303877b03560ea412a41ed81ae0eac0f68e7b0a163bcc3ae84450f0242ca222c1ed075639ec2858ef30eba111406b90c521a61e2484a50d38a163bcc3ae8e750f3615bc86b50c583da0eac73d850b1de6))) (q (ReplayFast.packedGroup 6 0x330a8a9c38f1152454a000c00106b91f6e85787daa1d314e4874513fa15e1a347bd4cf987a233e27c7c0411f1d421e12783aea0d7232444285bd1421035e06b8481210e41aa89eca0506fa26f287accff1bc943362d38430a12729ac4dc8eaf1401421e26380d6a0df18dc4fe4ffb9ffe0d7a388c4310e2210aa7c2c31f21993bae37f807c9d1b273429489c890d321a45224e819eba235c46a888515fa16f452b8a5314a226d48a089fc9b370d6c136842c99f30a8421846cf8d9e16c247fd0f513cd22e64d78195132500e64dc8a271402291401c897e90b3109c308485586ca095216bc75105ae2f448a545f993ae0ef450245c386fa27fa226c48b09261b6a16bca011686274a0f8c9bb148e28a48a389d51cf2260206bc1f10dd2035a0d5c77318a9035e0f880d722aa0d9489f85df0b92298452d8855149d035e8aa81f103560b5c06b86e90b8611347fd90928b87366c79581670b863adc2bc85f91f0a001a2fcc5df116222e445b87171d02002c775886b1e5e14a447f45c39b36144407a81670ab2177c6e785f91d1a22a41ad82130432010c00384930ade177463685c91eba21643048437210e33e43959083228e170c440888915c61ea48374e8d9b363cac74645f98bf2180c89e5155a2ae06ac8aa85c903e21bb41d551578356035c8ab850b08ea3fd28abc0d70356325c0f891571e5644fc43751578a120d728aac51106ae18b2882c57b01fa20fc85d50d58c6e296a0f8c1f114bd33e646488c3110a2b8c67c9095a1e61d32849c50b0a1a11d407a80428993274c1de8a0083e306ac06b81f1152e004c264821f000e414e07d8362899307c42e481ab0026435445a80fd1e5642ec1d58159099201e20f8c1f10bde2862305c637142107c62e481ab01ae455482980fb01fa182c45a90930bee07c488241f397a219ec3ea41f18ab206ec2fb86f31b9e28745399159000e42e410c81f103e60d6c1408c7b06ca19e484a9156a2b3124c2ee515797f24322849d05301ea184421b804304260d6c1c790928c17182c2bc88b5000e1a9411351558b9206ac16b80d7088611041d580410bee3cac0b3850b035e455445a90b90ade124c83b85dd11520e4c84950b9a172071400351558af222d485c85d1044d454e109818ca2a30ad44ea8e6d1315301638b8635180a330a87fd0ff1345453e15a8dc8a29b015402b80531581452e7f489d4918b1e4446251498ac2283a8a3d133145145061be8cc2a24f084c021506d843e0d8a16bc6fb05ad22f64fe863714010b5e16b85c916d50b5e37782d690d314a451342d78b9211040d591411e561bd452f85ef05ae22d478c907685af17242208a5f0bde110c02081ab0dea035c8a08f2b228a451c89382d7071a0d6c4348055044521a61c6835b228a22a40c4906d21710b5e2fb85ef0f2a29d4886856f05ae21a4458886b001637ec45e42d7800e071410c90b905ae0d6a8a3c1ab22823cac78c88b490ab21545418baea28b03ec2b9850ea17342e400351439e32015c31388f90d5d45062e483aa9b53428c8544859943a286c3538858835706ac3768da8a26f07241764da9a28206ac89b84410be618243018da914c631b485051418dde06aa89dc049136d433686680b09b5306ac89d8da9227f179c2f9913d8dda110289dc6e9035536a60d586ed1b51429632090a4a273293c4cd89ff120e26da7b6c6411ed944de6b881aa9b53035c0d58eb70b92110c220803f0082180c3048da90eee1bbc3b2876320ba15ec760842d08620cc40c14da99d6e44dc37789e9144a36a4530871b1bee44926d4ca47149629044cb89b31b5227ea89bceb7226b4224512513394de14a45235089a112298275bc7751d6d3ebe7d78800a26333cc397512f90022d3c60d512999e61cbc81289f313523abc4ee51258e5e40944d48b8b13b9448e8128e671351446e05685cc835717240d551159a1e27fa884c6d30865031617680c505e9423e003908ea17b259c2e682f299f733ec85e89eaa1fb27b402489baa1ef01dc00b44c38d4e130a6f2cde513e5437e4f889e50a522782866c159219942068408a74a19b054428750bd97a227b2858c9ff077227a284dc46120db15bc2854fdb8c523ac486f86ae9ed71434288857919cd3d7e42f897c9ceb28ac26b89828da3001407986d09ccf0df44ee4af1823e2bc25c8cb9113c12476094891c9adf2abc4a44b9186e626ba599c42d08620cb464842b385662722489d0bd1331111615c89d6844f35446898910835706ac87e822700b6059c673845f20d9089e11381ab0de61112306c073002d111687e8443075600fc0208511223603fa159c3b313ed089e0d590fd1cce035c2ef91150ab2089c2b8856f19ce144437982b30c1a111485b90c114ea43344eb83c313dd0ace2218441122600fc2fb8f8b0dea444484d422794be06ac3798227035611042fb90b70dea42c2113c1ab21fa445473380d70af2339c28886f30886110448980410bee3b2c35282b31a26089c14081c9066e1bd47cd89bd13de295453389a114da1c946e448f98c4e09e4316475984ea1772368c2110085130e4f4858113a1112e88e8054889328b44df8b911309104e39a872f0e363e32110c9ed181a26ea108c6a1042218a210dc0f900a506ae0d582210436297a1f8c6410099086e2fb8a97043635bc21f91050c4e) (q (ReplayFast.packedGroup 6 0x4744901831f063a0c4c5129025136e266c4be82b72211480e4f49079012e474417b8d7113fe27441d982b92386480c74a897d16ba284a901c71b1c552d763c584ad16ba479e069845691fb1e2c25685b70b5e049c874818100b6016447e86df0dba196435845ab8552080410181871fda06b421a82510b55130e3c58eb7169a2a548b183eb07da130a8e8c0971ae21e2c38991c389ce284a855c2f905fa25c204bc09714c142a651189af145224544c94097812e42a490086ef1f3624f49108a2521563e344f2920321a2474a855c097215208d491083732156230c20991c3228e190484150ab8e361ddc11a876507621d8441890ab01c2144c24891d0a15329843778a43244235c44f48a2513fe479c4db88c9056e370c40e897d142642a489c5221812e2a5434b8b4d0ee6458c3b284c302a6144c286847723e52ed64ee89fd140240945da44c3800a3e448f9803f08ee03fc28640979486025c4f48a5d14c2289452791e719e6190446488c316822b8c26189b7056e2c0e63691d2898733cc5318b030985486653b908b1b6542a627680211b533dfc7c184589ab71fa40884bb382222f9c5d94c65860e01fc4abcc650221047615c884d104e2ad204bc09718da44d490c40978dde025c19783191b51025e5218c6d1ae21e3438984d30dde27a45308a63226a26dc85486a7056e33cc154884d1ab623544ab407580ea047404b521f856e370a90ed12524372ca4754521993d2298453186a71f5e27fa90bd1fb242e155a8fdc48523f5485e0968127086947ee23e86de9ae3297c3748d70a2d30654527509fa13e28a284cc9fd13ce26d452c8a23148225ec1dc8db8a0e741cc7364ba7974e30ea6b8d0991ae2297a84cd1fb14c227a452f85df149e45a484c89b6a42b0a3c58c5099a1322974320804d119222146d0899aa13318245094b039486298c6369099190a0ec458148d391a63a4a909c00510d548460ca830511c9483e17d8914a41b43f4538520b93e228b453b8a4b130a281c4df9103a20636e28eed1dd130948262428676a40f28bc42d8986a40b0ab421951698dde297a86cc00721b13ede8a491691f6e271a63fcc7f0e55465e0029196a4071ddc3b2876107ba0f7c34f8864a4031ddc5b0486394a62944520908310c62ef2884c3091c4d1b3e367878b0c061814493833102fe13ac06e85b71e46055c88446cf8632180c302892702fe13ac06e80df0d9e02ac29e8098a3ff061c00c51fd9192209288bd11713c147ee52f8603142546fe35591bea3f30bec4de4fe18a163f84289421b843614328fbc835069547d61ee83df21ad474e2948f969a230ae438d836d1e820ecc6885045a13a41148e98768a3e7124423248878a2a221a0f6c05b03d920261d98e9484b310142038259026620228f8c9cd1392269c6c7896c8d57016c02c86aaa3df1df45b050e78efa3b3266dc69f19b54396874822d0a15088687390e5044147b623088dea13b42743b451d184fe47428f5c461121d47a60a6815701b93a1600280071d0a21aa8f3ca5d149e27a489a86410e361caa8f2c3dd0ed1478e0a98768a3c30a8c21550418e3641028efc4850a1547765168b93137d476e1f4915700a547660a4811b21f5475e23b85129f3314347cc8512a2f31c6c8bc51d58a0a382a1a0c36d0e362bf44198f41069218c41a051d387d6435a8e8c3df1aad33a61f28ce91fd521a64348a68909343ec42451cf87d61d8a8e6c9fd1e82279a8e5d0d11b3a437c84188690c6e3d044fb8fe513f547260be85b4a38f0cb421951c587ce347402a4ca7a04a329a78ac0231e29470e39a872d0e36437a8e0d1631aad46fe1ef857b0ecd46f61f49023000a22fa7eac57b1aad1d763ae8fd50a2534fe69f84d0a37704d40b751b99f0212cc2468626a36f085c79a4db38e4236ca614c72107720d9c15b8c28a36b13a4193808f02f6338a8d9cc9106b946c610f818ca35f14e425385ae96670e4c1e88b3306b936ae0ad8daa9f8b3f1407a827784ee0d728d6c88f110146ae7ff83d1086146a64f282b71365469e03480650b2546964d48d0f1355193e3278a8319dd14b6296864b18791f2e3c887ca842b30344db419b8336085412a51a3865a05fc21a51a1a1d208da78cc45f1e3122de45f8529116d38fe8ab8e3f00093b9e1df8ee6a33f0f441e990d6a33b3ffc7fa519b9e2e3fd28ccc06500ce102a8cbc00710d535ee0028d7aa32b213c24e51938c9a0dfc4125191842e010a79fcaad046d0a2e1458f3e80db0e140364db595420e2c6da8a849073090c41c4ee79cfa3b9a8c7c64b0b7946363c8817f16b9462e1c98744a3130dec20351878292461608d818099870654799434391aa0d0c6615021a0420bba5ecc05b0ae62f628c1d17111a9460644a88d8a2ff14cc29887b4a02b0db480a517d8156005a8bdc2b7136d30a641a88d706921d3c1028c28a2f30dcc15b8348a2ef3ffc81451758c460d828b9c38f048e0d6a8b8c8910c2d45be3c984348bf317e453a516d9fde14328b5d169143530be38b8c2ea2d3282c2948a0ea17742ec566516787ce45961f48d56a2c715e47ce51618d2a1b6a8a1cf2b2285457e1f183e1000d1abe78c821f031a1184314827d0d5d45765a8874ea2b70154847515781fa2b34705835d0a263fbc874812d08ee155a8aac0fb0003382c0004cc395fa) (ReplayFast.packedGroup 6 0x31ac7b2872f1ade16345d18b21047a3c2c13583cc87130ad4470886110ce2c5c3ee8388a4cf1c5429485610ea22aec25e5265863225025a8cdcf148629745318a5b14c244d45de863516a1498e42b8b92a2c7458c9298d56a4c327dc5118a29145e289c6708992a4bf33844cb4f5f90a62bcc7af525d811202a403c44798cee482423c405f8dde017a92dc03f007a19ca8edc50706bd017e375805e9e1b20fc78691db1aad310e4b385cd188622ea3aec75d0c5d49667058222a4af1b9439741918f5e1ed400e819103c5494e2bd83e90ec9465e15a87e8929f00844a74f03832a3c0a6ddc02109da3d0a02fc6e9136e017c8cb8dbb14c1465e8cb8a60a38b0fa48ed519780be422451292571482420c52984d5232e2e1c5285197a4a6484c8ed9197107f471407e883ea3b703ec83691daa4270f9c81183e92425495e02f8a25148627fc89a8a5d06fa19049198734a3b715ec8ed525587ce0fa43d352538af23c34230869f151e144c7c7920906b218aa8dec3e7237936ee521879914c6289452785290d4e27fc52e8e911d5e19044be88c9142632fc6dd52519f1e4822927c4610d162b5c02b524d99aa382c7bc80789eef0bbc7bb82f4a49748cc5c552498ea21d341d886791a39491e38a82b5077a356a3d1c8570f4549166e78a2f149a29dc4ed8cfd248714a4920c2b51f2d017e374805f046a298c5308a25148627fc294923fa4663aba7eac05901f614342898477105e155c1b0812b1c7e1194435c21f00a5017e11a908903561dcc49e8f8722c63f543b981ab0eca2d3481183e9000a017c43588b1116e18dc38b8f96a47b13ac791523b8e361c8453b5089a112297a6a5c7210572352a91ccae71cad42268448234a46f235c5a08c84a46b14a440092339192488642b8e569ba30ae46e8885ea2630fac9135089923a297a709c32f1911247691090890ae231b42b785730ab227a45318a7911aa44547c38a2518da0af4709891d1425384e4f4837314c61c8415b88af118629e446a895114ba0134898806d0c92384c3a84e1989ce386248ec91d0c06139c2568003201924763c78d7102fe0cc427582cf0c0a249c79180df01ba02ac2e6809905420f5c48e45ab865e16ac00152318f1a0cbc1548c950b06056c6525089a44215645218a2513d2135415b923114c631b43908a790fd21fac43c88d511921ea470386e921122abc5305231927a27a45128a431c0a3e1a917cb290e553dbe1ee8f6e859f0cc427682cea45b2e4c4c3522b930e217c4ed522987ba489a45fc005117d489e3b986970ec5489627680210c12348c2c18159029e32da911c30712d922fe00388bea443025c52f521f8546068c7985199912a1f9a8a0c4e902ea16ca790c439008534161db85c0965f12a4597438989aa0e22632c37d18c91ede34087b6868718d41a143258e020c921bbc37506ed2ed66828bb4823b1c8408e4ce18c663382368c0f90da12be615a8af8848b056c1224397872e3c82720c6990eea1d842ba876302b63f1a557caaf1c8136d68cc8db49a7f135469f438985fa0e22773c7151dcd41ae5b4906a86871c941a14dcd80d23732192c3bd06490dde38d83768b571e442d5411d8e06047216bc74705ad38fe07e8e3ea123341484848eb8e0623aa670c71d19c1234e17c88d296670a7459950158e364052368ccdb0da136766828d9c804f1d1c0134fbd8e2e45026cdc3d11b35091602c82449eab188c7de4e9d8efa3d5271ace3504692ace10f8ab28a5714ac74e4dbd863236f27a4c7031e91193e38b864e9d7b145c75e42658f220992903c5ef168d018615b806091e31bfc47851c58d424712873c57721cd44168828acc915719b44554fa1895a3e826b6c7011ad943d619e90f49ad30fec6b44ebf8ae23afa09ec2530279381615b85290e363812798c32d1e61474603280670819158e2b1918582ca1632892ce0322493d7e7af89d0a27327dc4ba88091391326690389c0812f1ba404b4b0f99322c3c3545109859a070c40c50f9945e28244e08a7713e6293490f8986812f1bac04b50b1981a42865948b9295f301fc17e8af8900b13b440250259516273271ec8270d51389e2758db89ba716d48c2850e9ab70be46ad4db986661c4a6bbc3b9221135a6855830112d50a361b382b709aa05ac03f83071b72240c6ee83b7076a2c5c421840d150a0a346c94d1791f2345c3164bb3944227dc51789af12ea0ee46b48d7716412d760f687688b4b0acc4e489f712ea0c042d248fd82a63e622d2ca2113ee27244ba8e3d161e202204bc09714c1130e3c584e70e262d7447e432585720be45d94097812e16942618325142535c63c784eb06621c4a20bc2b906e60bf471343258f1e35c427384170e2631b45318325065e428220bc78f09ce1c4c198832f00463adc20b90f908a9169652789e914261c6c26180971ae2139c8e88a5d13fe19041b68f411192230c40e8831244240943ba86ef046a298c89c82b7216200841a585a51ba548863208f4111921c6c83c89d124070ae43f445a58b4a115a8e8c09709ce1c6c51284c31ae2254452e89ff12fa19041b6872d119220745f3880913a240943ba8c6d14c642c411a910986da0adc63250258e261bbc18e913890130ae418088088987025c2618fa51425130e04b91d11ae2480c18f902513be139c26188fca04b)))) (q (q (ReplayFast.packedGroup 6 0x62c8298ff089871774113818b20a50d6633d8a1686a727d450a8c7106b20d4c52389b3132e37245204359942a31c450e871d1cee271a1aac5451ffa2ab42a38a93042e227a112c5d91d62174a0fcc5f515a6048a0fac4910ba5048e00c85d8812f017c0fa87750ae23adc04b83e707d247040fa8f870dd61bbc11a86e900be15c404b8eb70eea1d841f283e71d0e07e427391af22ce128434f84910b5e16dc33785130a2a43a407e835920c20d548c38123056209540c78443089e177c4ff837d0a0907e60fa8f870dd61bbc11a86e900be15c43ba8761012e3adc1f283b11d0e130c0fc869f092212342758f5d0cde142c28985b713fe145487480fd06b20d540af837d00ae04e446787ab206610247c98283044914167ae87351862293a261c3e907ce423a0fcc3e520f215c43b083e9076207e434f8491091a3d746e989ff14c2145429e89b7030216dc09c84d31192215c26190eb0979130e4e48cb1185d0a666b4922283f30fa41f383b1126646f492a8c431ea24a3c43f41f5846a247411a805f03ea1e3c0fc84c30ab215bc2b98a1309ce28944e88d5705323f143868d9b06ca3ffc29c85b902fe4282261c1f500be1e3c37586ef0dd2284c2738fa5235e130c1e983d11aae12842d785b70a2a43a40bf860e89873ffc000915724f507e602f878f079e0c6459382ed098607e42b78573217907e618c83cf00be1e3c43581f902fe13a48d78fff085d130e13a826f06c610cc0bf88f283f30c641e7805f0f1e1bac377800110d632ec6b8817f09d61b3c0fc80de83eb1bac37786e900be14143c584c30ade15cc4378a1309ce180c256871308ae49a40fa833501a638648ea90e883eb180c934914503e921be02f85050f16284c2738603095a1c4c80284568987017c2828a130c06130a435c00111e60bba357c78b0c0a389a282cc6d0dd608d4374805f0d5e15642828f5d1b9e2984531909511aa2bf493645058dd615cc374856f1aae1bbc6db821d0a0a3cac9488ab710dd14161ad836301ea14142848b0322851abe35782350dd61ba45318a6121e6293c4ff8ac914b51abe37586ef0dd2017c4358fdb0d5e3b24948827f10df19dc129890f1eaa09da357cfdb0002455c07a8ff51606421c357886e9fb7010429c82368247008419981229b6f0f847bd821d1d622cdc17a82ed063e33c2435c05f0dd21bac53086ef10d649bc29e90e9042e40346db927122ae2c0c8438fdaa01b43a410b853d0a72145493a846124e22c0c316460f8c1e18c48768f5c8c1f183c4db4fc58f1e139c7098d7120190a6625385a11ffe0a647e28042a4f70d6c07a88c10086454c43750a197a625f2307ca2514c2298c4be90a1187907d63018cbf03ea183c36e86df04f238e4581835aa4d32adc93d83f6a28b180c65f81f50c1e1a3436e4f2b8a72117c8a28f2b156e2b5c43750e594ee295c5378a07134633845344ec987ee15cc07d8ec924d24392948d0af21da0fdc8748573046d4a3e1be8af8a51b3a244cd486b8ae621aa945c9c511c225c2944d25b16054a1e2b98bd8a50b2cdc02a45ab8f1618142d58e2700494a0e38a8751169e2092940c2f524ff23cc1b1506f9a3213241de906e9ecf1c547b3527d84a206b293dc2710db922ee566821900a9183e3d38f51117e22cc45d887f1e9224ca14cc299235507e630781f9086548f6198817f247949e610b8e510c5949de40c8944a4eb0ec463690ed23d618c433c8a6324e71c548ae5271a1d246dc64b886e80a30ad4028526f959a142c84d823710de001c55987db049e1aba936ca8713fd49ae7858406a4d343b410b813d06c1307615a82f907992f6607d915720da014a435c0fb07c60d8c705915706ba43a4029886b03162f6460e803f075d49961ea8764985f27dc5138a2d185e26ba921c03f007a19da4aac955154548a64a68aa2a4370bf45f741bd853e06f410050938a52424a13bc27706c1476e36f86d504e60aaa8b1c52922c546fe31b89b8a26b1cbc41288690c6e420a849d0931fca44d44fe5163a4363aba89acc3d1d5e424c31b89b4a0cf0ad4632505193b22e2c4d344b388ae115423d84b29e3327dc4ba830113913a2e53489bf140e29bc6f189a29b7b0be417f89889ac7269c4e989c513aa378c4c54ba985f22ea25f5c24f035d2eae12881ae96a30f841f1896705e12c0e12983ae92a3094c23c473f8e7e3ff422f8f2a913f476c878486797d61d3a1e6ce490e5d017e377805f10ce1e3484483cd2452458a1e6c6eb00be1ba41fd9089067a31b444f8dcf144a290c4db8a4f14c6296c53091350c6e30f48e988c9056a215c4e883cd1b7a0f3c6b143cd89aa32141e6886115ce34ea44fcc6d10ce1ba43598613160625445128a43136e298c53089d10e2a0ad4426882710c223546428ba3198e2c8416e8269113d2c0e02f9089079e0c6417682ef233a00fc02086571e32419c5d590510c0a48c474548678dde1bac02f908910ce2c0c3bb83d50eca46fc3b185791d6249943748a2514863d7483c89b714b629844e8871724852c0e43386e916a1219e02f90890dd2219c1ea8f0c90cf1bac02f86e9148628945308c6d2112219c5318715136e293c52e89d1056a19045814d6f856a34c2433ca4307f60cf416d83cf06322c9c8ce809d08d2298c1e6c52909aa1c542b08c8510c22d0457e887b11ae) (q (ReplayFast.packedGroup 6 0x42e410c818f113e177c2fa85f30e0a1c2c38681af1fce0104127800109620d6c6cd8b4507621454641872b1192230c442881d15c632dc504894b13b532de65b87010b7e273a65bc74f17563ccc50a4c8394ee2ee438090e4985f183c04b8829229930462de8baa800330446178000986324148a586bb12262b2c2648a6a970729dc5c189d8985f0bb489b80fb12cd304645d83e1029a35425eccc71143a1d2c16b4bab9b8229625c1ca07077a4392435cb691eba31c46e78735120a452c64189131ac60ad450a8dc913211cd67458ff88c1f025c11b860f0e6a17cc374886b23421c143858fe7029a001c85c82510025241648289c1170626d2482c905170629c45048bab13492e0e38a874f11aa432c57e8ad38c822092482c9fd14b2273c4cc8715088121ae5ec886a8e6b183c10f82370dd2025c8d086ef007a08d43758735076208941f183d301f614341b0851506ca2aac1278679031a06ec5c18c711821183e04b89050be608dc7ed91a109622b4c617860f122130be56691b7000a04f40094ad3a34200f437786e900b24a1c0298e3f029a026c38284eb0b6d241611b86e9012e089494383d3012e08dc37486ef234200f4482821700b24a1c0298fc11c7e0ec40ab814d236e145404d8365155619e456985d898233d9c5388a09134a29645d5c6411d312e0e7fc8a6f1772268c50390ff056a0be490a4ad38dd608d463881b1039632dc50d8f6714e228244ed8a590c823a4c6f98138920b08941f19286905303f44828acc8d9f00fc4144441987e1d3a11bc0970d9e17b422086cf0dd208dc04b85ed15a52c0e6389245138121be7c78557044604b479a48699b9e31c450e8b831436451c4348e8d0cf630ac6b789ac90c7118460846cf846e218c1e786e910de1b3c1d8809716061bac7ae8bab0bea17cc50e8c711706451c434867b0e212eae7bf8f83012e17640fa81bb0a1614547f18b839eba373c50d906b0e55218e374886f0d9e017402d82370762025c1fb81c7173617642fa85e70be635f46088dcf1eba28745d58a1b10c62e0c89988690a521bfc92f89fa98231a6c56b4bab9aba49825cdc491179921be367805d046e025c43783cf1736124476d81f497372cec3674b03812e1bac581486f812e08dc36786e90dde017402d83f70dd62c0c43780fd159a3e3c4178b9a96072a5c23092510a1524168eb8c108d9f08dc367890507a60f4400349058dd2025c58185e70be608dc367915f00120ec448288bb1eba287450d8c71044e177407d818b06c20d948a49282920b025c58185e70bea1b3c37480970dde241400390b91756004a581c2370dd2025c569c22507a62412564c9c513b23a3482849058dde3f52367c237012e24141e983d1044a1b3c5604905812e24143678ac901fa4532564c9051f321b3e04b85f3159203ec07e86ce9593025c2f985e70dd208dc289850d08ee49442ab90af025638fc02986ce920b1ba404b822501f6025c377850d0a2620bc23b8557024604ac13b8e3e917709fc35647118e3a1c42439c67b0e3a18cc388c617230230aa1a9c27b0bb908de11b80970bda0d4c220c6910ba50d4e04b85ed06a62dc400380fb06ab0d8c0c585d886a71ba48ab80970bda048a11bc09706a61ba48ab82371f1e110402d805d0dd60d5443788bb0bb217d42f982ad10e61c444828331121f1c1421648bb96d61ba445481bb1ffe11f47f188739b9e36dc50e486fa29a025a220c0970dd2455c2208dcf160621bc43985f50be628746db84c306b609e43564873913e025a437c441012e1ba48ab914c8883025c374915710dd08de1a98097159a1ba411b88bb1b9e45343758c2f0a1e03d422085f30ba617644878ad30cf222a463886ef06ca30c45178a4d10e62b22618cf5d1862374c431913511921fa444291510b7a26ec2f089889ba7295c53789d91346453c4df4c31948a29a443490d313a51106374866f1b9e28742208c310bea36dc454835b0426010c243848d0bb936de50d8f5d06ca41ac89a4c318bb222a47ff8487091a174a617c05d092207d422d8bcd0bea3ffc79285dc9607179c44f487f9d1a47c211bcacd012e142c28680fb046e453423286ef2172010437581f9035d08de28680fb06a62b3404b8237071e325c00c891100aa176486286ce86a721fc375809706a617cc2e9848d16061ba48ab805715a62dac7f14b0390fe025c1a985f303ea142a564ca7114d641ec53b4aad851e234a1a9c87f00ba1bac04b86e9046a1bbc556851506aa3e3c4178f5d143a0d6c50d8c3d0446062c43188c90bb222142fa870d05da0d4a556c6ef0dd22ab21aaca9706aa4942556c6eb012e21fc45d8acd00ae287450d8f5d1b9e025c569890f155a10648359070955b3d747db8a1a923b26d415a89ce921f071c5e683f305da12447c248bb959a1a6c68e805690ff025c45d85f30dd221fc44f48bb8dd21bbc7ea82350dd6025c45d8515105e243c1ad8f5d143a2b0413a8279143630f47e885d510c623243868885123922ee37486ef1faa000407a9157012e21fc56088bb06b6421c85c914c923b44dc1a9c35322a2285239ad15717b21cd2487d157012e2f64367489f8bb2174c13e86ac90ff455c04b886f97b21b3c2f9873490d7347434e80068e6b40c411346cf844e183e34e908e8a0b19ec51344bb897629320e2c5d5038a) (ReplayFast.packedGroup 6 0x7d428948b38d3a3372437c69b23d521ae4d489e113ba270c7a4896e90d327844e188e112dd215694589f685af1a74317418d800206340e2c57b07d245520d7c68f1fe106360008097031a15e40d782d7038a00141f3870520010b5e00386a51a250716000818d012e06bc2f982d6835f00040c68579012e07140d780050d4a0f9c7708b36838b001c81186a5038916861f3900085af15e48ad418d831a000404b83550b420b5c42a80070e0a2c7a42ac0970be606342d0809700020d5402b908e8b43025c0008355001203f456680050a261a8c230845b153621ba1aac3e71f9d0b5e0d78007012e000435185d284e71c5c39588cf141e27d44c88e0912e506be0918096831b000404b87750ae23adc58f83e7031a000475b80970ae21dd458f83e7204609ca094c97300fe26b2000c00105ae15cc04b81290bda06bc918815b01f6016458883550d0e41b476e4355812e04a416b800101f6056c2f683550987016447542d7812e000409485ed046e06bc3c68583046e0b5c003885485af1a4c1508b67195a16848d5412980020b5c0ad80fb012e06bc0a78059025217d470587050e1a4812094c6eb00020b5c09481af162231c40ad80fb098641b404b86e90ab2174c33c8053166e3354312836502ce145450d86ad143904a600082d7035e056c07d84c320da025c546857302b2014c03c8cd5233a04a422f809b02ce48945b5847d1fc51ab638a8bfb0e99130e16b81af012e1ab402d84c2905f090411146ad80020b5c02c815b01f623aa16bc6ad0dd2000404b82d70bce22ec4178863000d20be04b8001035e1ab437482d70bce22ec2f9908f0dd2179c45d85f522b2123c2498a9723da072c317892108f20f3c18c8357121d1ab637480970d5a179c2f985f51b9e06bc00086ef105e1c14386886b00ba45642b781c7143a36dc79283b110d121ae56090b917d6366a417c0970d5a179c2f985f5035e0004417914d01fa28746e78583218e36dc8ac9029039520be04b81af000215bc56083d1229a304459b46ad812e0b5c00041af8002025c0d785ed046e1ab45b8800701f6056c1aa47a7940e0ef44ec46ad812e06bc2f686ef0dd200045ec85ed05af089411bc4930ba506be37482370002156404b86ef0f4e1bac35685df0bea17cc38681af01f6056c48d906d05ad06be04b8001046e1bbc3d386eb0d5a17d400390b9117606ba356c22500b203ec0ad906d0d5a07123d3c0970dde08dc000886b0bbe17d42f3882f11761e9c07d8bab00a520be4178001048a08dc2c18000905f025c43585e70bea177c3778237000220bc45988bb80261a7410e862f0a12254413b48b38ae61e9e00287a7126635444598f511af6002c33c87151d0a3a22417c0010ae6025c11b88bb15810b5e6e78c71170620bc86490bf05ae26ec4e089b9134e26ac4c483bd19c10b5e5c18dcf105e3d745438a091d020b5a45dc097046e304494288bb06a5304613a82790bb921ae43582370002160c04b86ef00022f6607d8123175705640ad924c968b1cbc32090be91d749641b1486b812e08dc0008573044921562b98273800a048a137c27304de1752417c8c315c60b5c50e45a384ea09e42ea42378dd2025c00084930ba617cc2fa8d6b22b2017402d86ef046e218c0e383f70b4508de04b86ef0002124c6b5856f00ba016c11b8a9724a242ec67a42378ade017402d8cf521763e3c41782231e6906362f9908e800308dc04b8001031a17b43c58691094a07d436e86d5049a20a239ac9cf0d5225ea307ce8b14ad168e4548b6906ca3d746e78c7117061cb4464888518221cb4465889515d230c220ac0d3004506360008237082a183c04b84150be6177c0c682370002320c3748dc10dd63d746e785150a7243a47ff821306b60ec41e78c711436168c8ae8a1c8b473ca45d54415846e06343c7809700021ba46418dc10dd619bc7ae82351b9e17640fa8d710376071c0c3818b0a16145429c90e921b63ffc8a98e3f04aa0ec450d84150e26168c42a8ca10e6914162828a2890ab28bc4ed88eb130d1cd6638915c831b000411b886b031a183e285848916890636000805d012e21ac2fa82b10be6177c11b86e91b821bac11a86ef1906145487482130c1e06340c78beb06b60ec47438f5d1b9e1cd439588c91196230c4428ae915c621543a78d6290ab16fc6ac460f8cde071c0c388550c1d21ae04b82370002370437582350dde320c02e805b0dd217640fa81bb038e142c1fb851521b622a471f83650c1f2da47ae8dcf18e221ac5c1872b1192230c4428ae317b2183a71fc4a11fc5370604b82370002320c02e86e91c7e37048a680fd22ae144c1e784911db537066e080969c7f025c00086ef046e320c71f914d012e17cc2f385f50bbe1ba48ab8acd0762145473b8e87943a2eac37f8f5d1b9e3ca48724e779eba373c39a872b1196230c5748ae31cee358e6b18a089cef1bfc3a74e3f812e00046e0c1f51675358e53889a518f22962162c8850b8a0b143f44cb7a45a28ba641c4610d3647b4414d0e90a15000604b80010bda00ec4148b71000e30be07d8f989053025c000803b0bda20a40914905842e196431441af97d606ba261c00900b20f4c35684c2835f061c0c481af0bb9183e6088904835f22ec1ad4001985e08dc374860f1b9e025c37782350dd63d747cc80fb000e))) (q (ReplayFast.packedGroup 6 0xc1448a8b1914d20ec43b59000887700540c2818d012e1bbc21d44c58e061fa221dc6a5087617cc2628beb08973e9c7cd844b0a061c942634503939e269c572898a898f0ecc6de87030dce30b45aa85d6898b17cc35289dd1352279c31982271f2a26342df8305051e222c40185db03b910ee11384c50ed62f6421d44c5935a28444fa89df132245ac9088a1a88f30a3c4d1443b9f3626b450889df132210ec4e3444b9f3627744d5898f13fa271421dc7250e0637221aac015012e1a946b543138626402a1a9c1bf1fa1089e2fa8e80830b297c3528a6d044e29540c285e1134223fc50c42278af615e421d8a18830b00545028a4914da299c113835313de29543198185066e07241f582ed17f63df418888f3130605ac50c801514f615642de888910fa16342c88515092e3dac78a418594ce29b452a86330e4a29ec2ac818513ae2fec04e84d1153221821a9c6a507ce1d8c37a879c844f297c11386a506a6299c53689bd13de281439282b706ce0d5452a8fc9036207240df833713ae26841d98aac86ab1a94319844b066e07241aa881f158616f42ef85d686ab1a9447a8354889737241aa443b8bd208921a9c6a5044e0f9c3b1879d0de2299c53689bd140a295421d8b0906a510ee352835591fe26821a9ce6d032a0c14147888b10062d5c0ee422794261a94113879d06a61d8a113c2270d4a174a113c6f110b1084625e8a20837b128c22b40ff8ef61d8206bcee1109103460e09038816b0fa43b44015802a1bb46e0920714bd025634b8d0680e70c6c01081bc802b005403985710a6e142c22f86f315de0384548809501e6441407c90fb0d4208443b4863107ba0fac7e38f2a812b0054039857115de1bdc37985371522025437680d11f82413452f409580b21a8404a80fe80e71bec03980150dda089c06b84c7016a2a44883850c84231b44108916c81af089c6e08073086e10ec00a86ed0af215ec002883f0d421bcc52f8fc701ae19dc1268247050206fc0e4835481af035c2d18628844f1bb42258a5f002a316c826869915223f04113444b8dda005452f857b0af21a6411343559cee29b207fc059107e03fa039c0730dda00547438a5e816b1a842d640738dda01cc00a8c4d0d42140a04ac03f007a19dc22540738dda297c37d8dc1002a1a6471b83550de615ec2bc86ed0dee15043ac850908be02d4265807b012a02340398043042218c45fd89bd13de29cc4eb8c1d1305025604a8911007a11e488e40b5898a089c03c8e4301691d663ac862e8a833e1411343558af615e400a883f01a3259c83440158dda0d5429b85710dee1bcc285866f002a339c06b81f514bd00561aa85710a6e142c6e08aef09ba132c37d8df1002a429c0ba81530b621da425391f2802b0d543768a5f0ae22bbc07d8dc109ba14dc26586fb1be2142c00a8465094216c40688450802b15c422d84a700290d5637d86f70dda299c55e854106aa42b4465889521a23d7459b8ca31cc64272651c6ed137a299c55e854106aa42b446189ef066e070a55ec355166e1bb428680e10de63d7453389bd14e627bc84883730762328c55e4ea18d56478a059c32d0165337601f805301fd0d5637b8b370dda299c52a86f314be1bb45398a6d06aa312433c86a321ae03ec28685151d42304a30dc2050c352af638b8617157a432200ac355000e00542284b378dee1bec59b4beb8d4a23fa59bc6ed14aa26f45338a6d189a2cdc37990ad1192221473689a114be1a943768c4d11fe370259bc6ed14ce31343798b370d4a297a59bc6ed14aa29b43198c4d07ce29cc59b8a5f0dda31342bd857917d6370259bc717166e03f4102835d0c3a0d9444a88cb175d2fae45a88ff1e4a2fac85c48ff8bee337239ac9cf11fe1cd27c2c08b09ca132a7aac5f703f516b68f285ac9e6b471486b4acd8d3e118456b8acc8b5b1bcc2d64f2b93fe29844f48d1113a12e262708b889e530a940d082029c7f38fc4df4f25800e0864811835a9dc303e47cc4edd96362402743ce8718b71a643b0904d0dda3fbc2a091ed18b61e74766c3df1aa13a1e82686991522143474381531aa13b2634c8901163609d447d86cb0c5133d667a87689863016c6184a7f8ed22c9474083ee84ab29fc02941e7854610ac0f382549bc726845028de313793a3640489d891fb016c47e4e8b975e27aa62dc6a51f9e1d841ee879c95973d748688afd11223a2c8648c5b15964732745ca6f14d23c6c52b4e878dda1a947e7876107ba1bcc3ce4e858ef624da6cecb1715fa36748618a569d031a9466e4e7794aa29cc4d089ef13ae483c4de4e49a256279271fc9f10b82281a71bc5790af63542704c6a321ad37063768a18984f05cc6134db794ce295431b8a729af706fc8244d63910a16fc0ca89bc9ab32c6c2eb4ae5920e2b947364d139fc211947cc803f1f1533d61f78c8384f6175a618c8fd0ed12d763518b5c983b0bf40304c118d1e2a52587c2b506fa2c3a5fdc3eb22212f661f59000845308a485a4bb5940e268c52b89f1137e0a3c0ca8367056e2c625d5c8f305e92dc671b805296770df460e4b0f9c9204e2566c57908c22cea00ac00500292b062f08f2e931327641d989f1140e292c4ec8985161e26fa4a8c3ef0ebe23f2499c84511923e245da837d0e6524862bc8b1e835f17b40d7490f8eee15ec76648bb846e) (q (ReplayFast.packedGroup 6 0x15c22d80f300860ac437783a904510ac600a818d012e17d42634229856208a235cc00519ba1192334c0b5002a025c159800b0ed21a8c33441238be6048a33ec00b016a1dac3b2867d07da243c00a809715361a6458f818d0566254233ec015016a025c005876b163e0acc334c9671a6a423a1c5c703169508ce33486d884372bf441991cb1c7d085610a8a60816b005411980b521121a6410d84610d95086e11980b50016005484486990ec229ec15984c50d72086c3ce867d0ba5086e35c84c521ae1a644f7801514561c9437a89bd13ae281419b840f04360e2a392c7291ff1086e58b890713422b1c28a908d04350e2e15c882707151b2e8f6862f1bbe17721bbc07b16690dd61ba917f06ed1ae682686991d9919f634c85f10d9618a448085638316072a262d04d0d320fb46a8438b96ae315a05ac0b50466002c1c5869f08c2312428980fd249d0e2e26283e900160acc119838b1aad131605a800b04660acc1c58f0c816b08cc05a869f00160acc1c5916500160acc1c587651aae03ec83680531e7e1cfc8db40b5801608cc1598761016a0e2c6ab8461151e3cfc39e82170c550e2e826869907d21d846a8846110c647b43ae423394be08cc005838b002a03fc83b41d19e62061c0e840ff8d1e03fa1c5ca5f071608cc00a8a7b149228ac37c8a7314ce14a452a8b811fc90e2e0058233098a0ec400a8a7b149228145158a730a5219f443c856314ce1c5c4ae89bd17162324461885710620e2c4f791790412081c6e544c58ed21d94347879c87170054515823314e6292429489bd140a299c38b8b8b1192002c1c5868f04c2275c15a84c48cfb29cc00a8e231455131e3b483ed14fd0e2e119879d00161d8415992531c1108ce1198a5e851b090c11142859cb61aec35c846b17e108ce00582330ee21d9458f91f48467002c6118a6d050a08cc53386f114aa131c4f78a05002a28ac1598ae513422814524895d03820e2c86b9037051a260a1c5c38b1431112e0e090488717070481e42858de2002c6118a6d0466002c5ae83370566435c53389d714aa27bc15c86330e4a1fa44498e63186108ce00582b304660b6c13083e50d46455462142338de2112c1f482b31c12002c6118a6d0716112c4018b9d002a28ac368867d14aa0af41d8833d0e5229ec4ae8a4914ce28144eb89a10c660bfc63c88a7115a221442b87ab176216fc08b8233050919f652a838b10062e746f18a668717002c611867d14d90a166da838b050a101233ec44b10062e741d886d11492299c5028a550cfa18cc37a89a1051e275c17f89bd1ac63a6442288a706f20dec5d3480388960fa415988030d46423a401c5d3002a0acc0058c230896177c3088a7b1006221c286480381fa200c846805690070fa4847475994da1b4658489a08897002c3b486a3056630bc70442b3802a0acc04b800b031a112a2d2ca07138a0ae42bcc70323a50d561aa89e4889701643528fcf0ec20fac1ee870519e90da657e883306da403a1aaca4b139a29144fd8a410c6e3442159c2b314bd0d067c0904686270da455042b3801609ee7e7827b012b1a942ee400b802a15e42bd8095117e259c0028d61000e13541598097035e240400588b106263d4445b8b8686271ba4159cc4d012b02541aa82b3002a025c3508e4285670c4c00a85790af6025441f8355012e112c91388fb0eee1dac15985a506822d6c11243418e360d0489989d510020ae426288c88683005404b85030d4248d44e6899705720ecc1a0804e8b4b08942a0c5f313bd0c4e04a8355002a025c281844b11f61dac3bb883f140e27c44ec89a307660bfc2259227002a025c47d876b14de140c3bb86a1107e35ac3778bb4856702541aa8015012e140c22588fb0ed61ddc91386a1107e278451489f7145a264c15981c9062617544d785e7060a245451142b3802a0d5404b8095089623ec3bb89f7244e28a42818993107e27843b58a2d06da1a844e482b30572238c1a0c3411085140e2fa88b288970054225809686ab025441f80152112005404a83550a060fec53d86a1149229cc721883f13de1c6c00a8a2b0a52095c2ac833713ae1504430887909a2217c2c680a51c8e31ac08687a48a8320fc4f7871b0d422bf439586310c5209d448045038ee23dba1aac355002a025441f908886ab0d5404a857b0af23b246cc4355812a0d543ce844b11f5109e21389a0898f1bd44de4355812a0d54225c27b12010d5604a88fb012a1a8448082750e6e18a204ac015012a0d5404b8777126d0d561aa8a5e887710b42198fff073e094c09283ac86ab005404a8ecb1d0a41da0c2c321053a06fc7aa4095802a061434b8095012e489c2f68c82812b025452f422793c216945164095830a025450c4185802a061404b818d06aa10ec2ef8541044e1bbc5328a5313da1c9450186a513760adc5f5899f098e241c4ea881d17b223243b591cb14dd089e0c28015012e0d5421d818d0dde1504113850314a1089e2a082270bbe2fac352844a8b5b347c4fe422793ce089c2f0898c8a83089c5b4443b830a0d5400a818d012e10ec50189ed142e1bbc2f98a650e4a294c35289bb056e2fac4cf84c7032a241c4ea881f17b22b0c3b58f5d0b7d142638189d4887700540c2818d012e10ec5288a150dde140e4f58a011372140c5f5899c8a070a3c15b8367032a) (ReplayFast.packedGroup 6 0xeae1d5845708aa12cc23d8f2900850eae30483aa8827104c221807700422d7c19680db0126111e02f8a5e8887032c01085f708ae127c02181a183420a8c7984413857a08d437a80770166057c010832d01b6024c03d8b5f0757292453d8a2b14763c7405b855b1d1d06962bf800b0b05032e196808f018f05e46714077818e01dc3048a5e816f1ae425e407780ee008405b81730df22efc7a140b780ee19a41968021011202da063c077065a00842fb904f0c1a19a203bc32d00421b2c2fb904f1f66008419686cb0bee02ac0d280c70196139427484ed0b9a01dc1cf83ab19260b621d5c39f0bee02ac2e686f90dea110c21a845309461e4a03bc6cb0bee008403b8588815706fc14e820080ef031c36586f9034a17dc1968021209e032c27284e909da120c2408017015202ac03b86f507560b6433e85cd0bb2174c0f2869122dd0eae1d590b70bee134c1b2838d082608040df83f908661e4c80e84468827027415485110825069636585f709ca031c27484ed09a60274196800b172e0cdc0d282d91e620d941d0838d05521be420941a589da1b2c5cb833709ca13a426981a50cb20d941d0838d001617dc04e870907be056480c841394e6104c4648b41147639cc52447099fa6174a32cc6cb0bee0cb4010904f019619f432c81e5086a10ac3ad85d28cb340e432c44139982104a365c4ed14bd1ae66608517147919f602e8059053a080458d842a8cd30cb40108ce308ae11540bc847b073e412c02140b7802e02dc0ce81b903fd19667d985cc815302a40b98b348b4b2c547998afd175e0b06160884c8ae3123424985b6884f0ca43898a2f012e000437589f30dd208d452c8a7d14ee48ec4ed84270f1e1e2c5048a7105f22a243208061119e01ec03f87ab130e2e940af88051439109e11a800113e61ba453b8a2f149a14a460687a311910ca618e832f084e00046f28a09065227044ed8a2f0666261c4f984c586ce2be2213c329138228bc18e89db056a0ccc1978a0905ee28fc3748a7706fa147c64c44058dd229da1f7c37d051e3bfc202436986fa0ef47578111119e20745f387ab05963be46fc427b8dfe0c1c1de8ab504e72f9c088413793c601344d8413593de01844de4133826e04d417040f38016298a01cc237113d00565e8871d1add002e13d8039001615c43ba8015012e2484159818d1c8204cc13980f284f700e400585710eea005404b8921056639040c6890f01e507164e2897105720e2a099c00b002a00e40c68571012e390475b8775056639a44908f988073297c09981c5159a27bc005869f1d7e29cc2b8805d0ec21df45028369119e1eac3b4805b07de1de453683b10072112c4d08d730df226f20e2c133001615c40e28c3514bd071600581330ae209ec0e28a5e86030c044c1427b94be002c3b784c513de1df45028a730ef229b44eb813305720ecc34c827b1086013c4d08827084e15c48268e6921ae0cdc40489830b4a17540d881bb1d26244492e89bc884f275c52f800b0ede13144f7877d140a29cc3bc8a6d05720ecc13d8843009e109a262c133107e3cd222dc659123e1b5a1b4cf410c62336a13dc71b06d1071682683eb098904ce0e281331242297a099c27b14bd04160998105197109ee0e286a30ba6002c3b78a730ef229b453385df0b4a09ec464888508b618d42de427b80161df4502877914da26841478a670ede29cc2c3827b08b729542f48a1884f7177c38b86350b7a2c546e688a50d81071652f827b21ae0714139833724a627bc4eb82b908b643445398a67001615c43b090e70d1e2814536836d0c6a380c39641c580161df4502876f14e6299c3bc8a6d0c6a07144f78f411196225438b85710cd2398c822466980161df4502876f14e6299c3bc8a6d0c6a3d044648717066e480c4eb41c584f6071486b45a58bee2862079c00b0ae203ca1b4c00b0ae20da22bdc3e50ec9155e3238e9a898f14c425c445b801615c43b2853b1f810ace352876084f7297c005857104f50ac60b991c684e715ec62842298d2e473a113c7e91126185a05ad0a913c100e62628461152e477c437400b802a02d4005809700721a645bb8760807302d43758038839f395c4f240398016073c01c88fd0ec9073e0e7875b0cf208a433e80b50ee63d7401c890f002a063404b800b056609cc15885150a1a03840a8814906aa2b2c413822709da1bbc3848cbb01b1089e86f82270a523a344c242b380b6344c6468f98856302d43b9800b002a19f47ae8039121e016c0c68d131f3203840a482730dde1c243838f9b19760364158427384e627da158c35521a2089c15889891266344442b887e8563270c2bc89f084e743444fd85a513b908a60e7875b0452005400580b50072016c04b8d151f3108a600a80b50ee619f401c890f00b6063400589df13ea08a40708f9884533d744e38d111435073e01c800b186100e601c80b5002a063404b82b300162c7c079c007045100e633480b5002a025c3ad8def002a02d40c682b30cd21ddc1f7875b0ee619f404b800b0072145428580f31736073a01cc015016a025c159867d00161dcc7c18d7d1eba0634334877707de1d6c1d88bcd01e608a424a805708b6141c2ab812b0dde01e404e82eb0156175c84f85f51b3a286c3eb8273007108a60028f990d723e42079c66f002a0634286850b0d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2662651c485027a328a6dacd330ec5367615090569ac72d848738d629af302a41774d7382fe13a42dc4887910e174a3d6c55b0f5903c607880529adf1e243a24d638aea263a69ccd390ac2002c4e04bdf81460c0c42f8bdf1ad9358691b8bbc811302240294d5782b606926a8cd510ab628e26a8c00b03ed353e12482aa900715d44014d358be6282a699c493034934a6217843504e20ab2401c577131d1a360e085f1100631ea345c31b206908b6345868d131d059e11681669a4305340a582f495a71d3c7b388d50a3e2bf451c8ad3146533de15c8e2b19ed329e3a78b4f194d347e31484910c5934563b0876318aa344e0ad898e9a230df47a24cfd862a2c9a67ac3e11e01337614785e103b90fd602d805d07e9336e28b8a3e87ef0d841ad815307ed32ee2fa8d5e955326cc4bc8b931552238265cc2b50e0222ba651c35d22e60484021408d811a014a64dc2b52435324e26b8d4f09a13236594809e98eb087c1b04c5b8a322ffc65a4c578f224722208c4112025314e5398a75140a44bc4f74c51930e19ec4bf4c4da03e189c009845d131d2c3e34c8b0f1201312602e869b1e79310e2ae8a2098632ca42604c2f82b23c8a60ec3d306b52fee34d869d131d2fae1e9898e83cb07945f58c9308592fae0a68dff0449079621a842f03ca34a42ea4bbf9db21d325dac97b11c2273a02bc67b14d901562f882a903f5014e029805700aa263a310c6210ba52ec66f98f40974f147c5634b9b8cae12ac36a4b8d8be236625bacfff07a610c25b5c17f09d202ca499c1c112652d7e65b8aa924552d76515851f14751a4e3498691131d08862da85b3095a13ca09bcf5d044204dc28c8e48959f1a443bd8c3509c6123c8ac9007159d2d6e53986ad14e92d6651985e113292d5e52b85e113452d5651c89bb1302291c53784d90ab605ac28c87191a662e2a5a5c4ad18a52cde3be893696370904156496789d200844b34b199412002c4fc40d187d60fb4068898e961f377c3174b05906e230a135c74d04d61d42577c5ed0bea0122572c32d16092b364c785751ee12af63c787129207240c02889c4956f0fb44c74aad93f226544838a329537180c4ef4a9983da1d8c24987648eab13643d647538eaa1b843a9406b804201aa54bcd2309652a463208cb4951f15746874a7f942218cc50a4a518a6218f461e498f800a435a4c5ce470b19262628b8aec92cf12b4303845692af423c4b38dc71aad25461548607190d24ce2f88c808247203426840078dfe24342b38d78800b423c00380050246355a490c857207d0bce1ed82f2923f147c5f24911856a09ea47ec4e711f906861de82f9056a0682487c5671d2d23f63018e1c8d8700f410b86c291c7197c7e148bf825a155245bc549193522d6517852914ed22c638088ad9ade2d0a444ce5f1a41221e7ef85d8830316bc2db8127030121fe3c784e71c2521be00589cb13f228e451b86891719218e4a3800b12c921662b0855b13b6002c4e548499bce47f241fc93512da27144d389c909ae35dc03f886b013e06344e5431386d60c4a40fca770aba28f2401c7f302ae40742eb47d78fe61434288848f01511e8e5718b588ebb352c4f8473f86c20d6c0a98ab68e7b379487a91208e13279c74589f08d9734644ec46b999fa29da33eca33147a18dc51b46698956476a32cc74f0e9a159c321c9cb077a27e22e6ca070a3e27da2bfc36d0e61143e4428be70b7a17140ec82e480c326b403089de895301847338ee488f7382c7bc835c88ab146427b444798ea44843a7444381461c0c26c8e72883b027406c441b85f22c3a209c6431eb10eae0c782d2848706542f086411bcd079e40e8857017228bc48182b713e6000451f86e914ee147c65b41a3998228f45258517145906861be895681af0b0c39740d589da285a065c1f508c902a60ac81a48133487c79040778042115c26984e509d2006403b8021065a02ac06b896702ae05cc06a83df013232fc0e0809300f6054c0ad83b10ba60cdc33c834108a62dac2878d2701962b9c05440d7840207fc15181ac80ef01dc1ef822480ef487c79d8099197e467c010832d01560fe40b9815701aa014c04380770085032e46a875514e902660498021065a02ac00c841b083a0804798896723d2055c1ef84ed09d2139406a879301321bc40d64099807a068c04c8fdd08a502a65158f1d0979024e010832d01560064154905516ea3cc40dd896702e6024c054803d04a2090c12781a303ce10d48f4815707a60f7c3c3879109ca035404c8c711f36056c1d88d991606035c8688e308153008400c82a9065a415479881bb0126010c8ff832d010e02a2049c041095206b403bc43908a50066196802100ee0eac06585f70156413c0d0804301260aa482a841312ce05cc06a80890031104e25485890d22120c36c4093875606840218021019617dc19680ab0886022405480050b12120403b8b3502be024c27284e90df20d0427686f509a608dc28584128887032c19680210bee413c04984ed1169068606585f70341104e5248a6d145628ec5398a550c823c742ad8d3319690eae03b832d011e05e459a41d1865a00840e8820081971b2c0494019865a0aa400c8efa812701dc196802101b62d7c06580b300f6024c0af86f50826110c22383aa888701dc010832d01b6024c2fb86f91e85) (q (ReplayFast.packedGroup 6 0xcac06a8a7104aa2564394851f0f3228e4275800113da43f4577833303ca206c459909b13aa4364192817508390cae195831f09dd0cae06a8a7104aa25644ea850514063fa43758a5309de0bdc199832b133e26ec15a8195053236222ebc195053116a62b0885315ce215c571887918d631a4135898a81ab03546c44583856a0654457927686a70ad46ed40d5801628e438c872906a603542758e410dde1bac5328f5d1376294c2c18a03150e23244428509063e206c389899f0bbe330a284c509232e27522c1c4eb066235c40bf85f30bea24dc87389271ac63c8a06ac35301aa280c282c33109dd03563758a4701aa27540058a390a321c64529850505ee0ccc195899f082e26ea282c35309df285c25dc4ed083317cc38940d581aa0d4c18f8c0f0e25105e1be82b517f90d563758a5286a7002c51c876b14de1c643bb8a030eea291c28c82351716232442b86ed18be28a2165cb3105950a66088837d19bd09ee0ad822484ab1bfc538421b8a321b841be8b8b165623d20f5caeb172507a65aa8a0283cb1bb401c41c58d26175a0d6cd6912da269c18389c481f321644e640619412270435c8a868073025c39c80970bea00e407c800b09da109c40d86ef00c200043748d0303ca1abc0d640f9812e17d407c8353164a07140308039012e002c00086e91a06263c0f586ef1f3607a42ac8c7122322c0a0f4c00b0002025c01c8061038a263c0f586ef1f361ba46818c710436038428685151a6207a210dcb030e7a0d5410d81f991aa2c820f5c5f5066613ac713856f03ea22ec2858fe1214e16a406c41c58072025c2fa800b00b60714357889e838b002c04b8c7100c217d400086e91a061bbc58181c50ab231cc46a8afd23961d7456441e996063e6c6388c73224a422a0e2c58304a903e60308039012e002c00086e91a0619e407c86af0dde1a4c0e281e598e22c0c22388d515fa472c73b41c5866602b43f940f9812e206c0308039012e17d4005800101f213ac21381ad80161ba46818c71088e2b2c46a40f9801600043748d0301f1018604b85f5007235c4374800b00c206b401084ed244a36a20d6c6e90072018404b85f51ae2025c681800b0dd2000440d80f9943a286c7ae8dcf138e31c450591d3097627945238a4506862a2a030c0970bea35c4199800b00021e3415492172462142c286883b16ca47644c7815315c900e604b85f50dd2002c377803900c20cbc3c682a9107603e443f9231242e14342858c9116ca10cc0a9898e81f3000c2d584ee80c31bbc04b85f5001600043748d0300c229f47cd80f913ee250c5168a2f12ea06b44d740f981f226ac4e089a912d604744d340f98e7a03e44f9898714ee105c4ed40f99f36079407c89f7128625d40d6c27b139103e67cd80f9053225cc03f8f491a3212a207cc9c521560712030c6e90dde018401c80970bea002c0008d0301f2139c3c584ad0e26206c63881ad0cf21a4c223857303ca23542d78afd0a2a44a20f2c1f9130906b62ea81e90db903e684c920b239623244618ae3220218dc07c81ad176627820d6cae310ae1bfc3f491a91d5215848d240f992ea25bc4bc896b056e1bfc8e94061812e17d40058001084e139c87c40398dde025c2fa800b00021ba4681803900c2206c0d680f909ce109a0d6cf5d035a07e40f281ea83f327c4503811d13b107967cd81e510d601fc6df8307095106b64c081ad1309018601c86e91eba1bbc00580011a06286c0f281eb00c206b44c041eb93ee28bc4f08d5d0a0a0ee465341ad930e31444b781ad12e1018603f89f5060e01820f2c9ab083227044d481ad8dfe3ee201cc1f900121bbc04b800b000200e40d6832f0bea1e3c43f80251036079410141ad80720cbc0fc80090dde025c2fa800b00021ba468180f9038240ac0fd88f3035a3e3c3eb403980721e3c3778097001600043748d03103603e683f8c71172227c44c28cfb13b100e619781f9012e17d400580010dd2340c389881b09a600e4277886906ca03e47bf8f830bb207ac229458380b63b8207cc2370b06056c0a7842e807317d40058039054643a42fa88290a1a07d407c822483cb3fb40f2486b98e21cf4653886a90530a8c4144b91a0fe3e6c6388b9110d139de4f89219137d2e467ae8b911cee0dcc8e989b29cef25bc4f289a921be36020fcc1f9012d33ee8458dd090d33d746388869149a27cc4ed8a77116a3e7a434cc711eba39dc67d88d711aa2d0457e8869219226146e889d89cef422c39688c315c6158425d902513c9373e4e382b913bd022e04580529a07340c00586e91b9d340e3748d0285671d9458f82b31cb70fa44c74d039a06396c5344e71856a0c1438083689cd339c45444c8d998232345c54e67960a13ea72fc14d1fcd396e3918a3c9c9329147248a2699b7336c5174d699ad242ac4d54e4992fe28dc81f89b89c8723ec34c8c3502b6069454c8bcd1a1138fe15b87ea9c6f26542b389a499e30bbc1768cf100120732718c54f0745317662e898e9887310c50f4e2387863a52114ceab11d208a455b407980f2014a474c8e910063ad20e2c1c513b938763b1815b0ec138264c781a50d2e2a526f9c12106b902be4f982b71381005e057801693d7400c4f58727146d37be2b38a349bcb1ddc0384de38eca0f7c4c74dcd82fe1e4421a4dc18452358a6dec99d0c6e) (ReplayFast.packedGroup 6 0x1c63bd868f00e10e5e1cb830d079e2c9c54687dda1ee0544004456b8d0e320422d8dde8a8315ac1e08750883705fc3c88ae4864b0df442342e3817a27ba162c5590b6d086e34985d2817b02f410d41eb80fe32320ebc319157902f64f48541017902fe2478d56817b1bbc37689e103d625bc26b90e305b631bc4f1893913523e6c03f82fd1726214c42e8a9d15e61f7441182e3122e02fc05e8c9b0f8a075c06041eb846a2c3c16d81cf13da278c3948b910dd6279c7c681eb13ba2a2420d88c918de0b120f5c1cf0dd63e346b886ed0e522e444f282b50af227820e7c6eb039e1bbc4d441cf83d6270c4b7821b13ce27743748b9113e21bb44f089e3064a2e2c4c688c90d5e215c0e749c384361bb44f081eb13ba1bbc4d4807f0dd22e444f889e3167507ae4ef89e90bda1bb44f089e30dde1e3400189a90e261bac83a8331063225bc4e181eb1935277e37689e113c624e44ef84e709da27944b78c0b13ba1bbc3c689a91b1e214c54e86eb13ce086c1c482b505fa3a542ac856107621d944f94c0b93ca1ba45c889f10dda27844f183fb0dde48744d44bfd82ae02c2587c6e913e1278e4f186ed13c1278e25a89e30b0e1ba486f49e38dde278a4afc4bf12be02fa4f1c9e90a8227944ef89a915de1ba44f8851f13c6002c4f986ff17fa27746b8887f0dd62634587821b13ce3e344f685e106a52ff637489f115de2ff416d821a97fb147c4f1800b13e60fec4d4893913861cf47cd87011ab51d763c1875c9257156c28f892b15212f1e7088a86976705fc18b843295df2f1c5c849eb95de27aa5c8c9f10a0a002c4914b3183820bd254dc25f0f81255e15484ad0c0e254436f86550cca19b45898b6d18ae05f42498dab086209fc4ab4a9580f601e2432c3c118cd106633f83bf0e9d086e10d89c30dd21bac11a89f113ce1064005877512462a6c598913110061d9454a83ed0d2a2192598c9dd13e227b4734898d13be0c742738c8895371dd418c8d6307b6473c13e82ec88331bb44f086e913e2086c4e18a9b0a3e278c04b8b311722277418c878f13be139c20c4b3193861bb44f086e913e2147c4f180971036086c3c585ed161e0c7c2758712961f008c47e89de953727cc37689e10dd227c411a86eb0436270c54d896f1726215c4648eaf161e277418c800d13bd2a6e10d89c3063e13ac59889dd17221e2c54d871297231ba44f88cf30dd6279c11a89ed1cd227a440d898c96631e3c4f484bb13bd2c3e6798f8d0e55086e4e189e51aa627bc37689e104362c3c588d22111ad086e4f286eb13ce08d437f89f313d2002c3de881b13c6263410d89dd0eee480418c876316223f4c1774b0f9aa627bc376823513862c3c0058b3116cb1ddc5aad20107b61d8c5888d32966327944f089230e52437c92589dc961f354c39489ef0dda437c4f289c313e633cc37689e116420ec4587896f063e0bbc04e8c8524722182587c5610dda278426a823522c62e4c4ee885306322bcc605416d9e1605b22b2cf0b0b19058e2b28162960702747394aef80164302575c8030ec92b4e2f8868f15fe2a6470e8d58959b1fec0da4acb983e0402564cae311752abe38a8aae95031c54569436985f60da2139c2f904e5269e3a39092816f12d405b47d58e06374212ac2550fa9068638081a090cf1c0443343ef860a0fba4b5c1551d4124de3808d4a86ab1a641aa48f58572388a473c3071a2122ee37f88e6884f002c213457f8e3615fa261c053098522d63438d0a82031bfc70f40f7857a08d2029c0f700a5021e04380528013002408040b1801202c2459c9950a3e264a456c5cd13f1227e0af85b090d7145c8c2486980422a0242cca3d0ab6292a41dc00103d120b64fc8dc312ed04964d8804913c5046e092811b18e920a600089808faf275451487d71471048e51e89d9145a43bc4c2882d0146135c2b381228faf147c5a447a78f4e29da3eac95914de29c400089bb130227547f48a0320ce28a2002c7771ede1d843b2869f07be00123d6c4d90f591e0e7b983ed15991e063ba875d07d20f9c566475d8eea1d943b186a110051ce65318a6113a227fc512905f1bde3ea2370c8b51499175e45984848a13442c8774167a1d2059a143ce4b050e1f52282d23b19e627c207ec0fd00a513be0bf84e90b611216654898e883b0f3c76288c70726366c2168b1b164e3cb487b4417890a10bc2168127049a010a1e2c5871aa10d5646f8b0e86570cc43bb83db05da1d943b18ceb09263ac2000c00114b90c9617f841684e709cc74941f785fe0ad42eb414192820f943ba87650ec615dc2ba8eb081ab1c7c4564001865605040008a6f0f0207da000c3251406050406a8a710e2a1bb411a82bd06aa1bac529800110361422000c81d06fa0af45148a7104aa267c9068305032a00041698a39096e159c4238bc311850c960a0832b0f1e07de52384d50789050637680d5083a07dc523832515ce21e4429885714e2095405c8a290dde26ec6c48af3190a2324571871518d614a4590826b1d5e16340a08e46883b0c9442b832b01aa1e3c3c08a6f1fae1bb437783559452280c46480d514e209544dd8a8706fa18c44238a3900021bac4f68c2912490c9611a86ed06560c943c18a6f0f1e291c72b8a28864b0c941aa433384aa43f2192c3c5097212fc03d8d890a2a12d42dd8a03057a))) (q (ReplayFast.packedGroup 6 0x12b486c475d846a02f4376877500161d7472090791f0e248c6d688c912052d2e3ba87648e6b1bbc39a4aad8c823d02481ca35144a3ed44ff47358eea2fcc39a8bd9187e1bb411a8f87127a1d8c3b085591006284c1ee800b124602f40d587e91c7e2134457886d11922034413881912062894556851f09ed240e1b987750c1232fc42a91391512240c5a58828987f1dd454c4bd98eea2fcc5ec8f9a97e71d8c3b083e710052f6639a814122f602f254cc761239e200a39ac73515312e4681d8e1d239e263a54cc7750ec2200c2e98bd917e51cd639a85d30be617d44c8488985f608d239ac2350dd21c0c2e985df0bda06ac7208f5d1a060d4a0d5cb910356002c51987350dde26d45c4877507620f541ee83db07be3e6c4e7898f111215c40bf8c6f12f522260d583dd10061dd43b0457587ba0f7c4c788030eea3e720d5c77503562e441f588030ec206ac5c883eb07da263c40186ef136a050405e82b70eea1d740058a330e6a2e2434a86a3091a16bc28a86e914ae3d740e2c93d1f2d05063ba83e5028215ec3b1831f0aee200c2ba8279185906ae0e288890356344434a9212911307143ba8a99149e17b457f827b18211cd668187270f022bba0e2cff914a61bbc4da89fd139e0be40058a330eea1c6485f8c3f017a293c72081c521922224464891317ce17d47138734987f278c5274b9195d6293a5c4c6ef23862e443ba8b8907d60fb44018b1f131d2e268e18e411a0630fc27382350e16271c62882fd1711327e4c28c6f85fa0e2a628c4e709d625ca5c4cf9b01462e2261fc4e713c6284a616d27f1fd5302e28f8a0c97232bac8e14b898e061b9c6168c9e95d71dd44f24ae592ee01fc50f41ab8eea06ac57549e5a0022baa4f1c7750b430acc2d0880293bf02f411a86ff00910cce3a3833291a32f544688100934f232446b8cc70f6d25fe72d8764924b28444c889f5178e26b243ac3c110e9036e1e0926a8117022c06d48bd8f220aa4384c4ad1ec51b2e2a68b888597129467d41cf839e071452741cfa1aa071639481c50d9624940e7868f0d721c046db85ed05961c2445e89a712fe35c43768c8c934f1ca40e286cb1b6e1c2445e86ef13c60ad44d388d7103a0b2c0f289df1b7a27945728c6f032a2fba384c9a70e5236dc16581e51b7a24940e7868f0d7207143658709187e278a4f2c7290dda36da4d3c2cb0e5207143658925039e1a3c35c86791b6e2a2c469c0bd0f471bb40c642cb8e5207143658db7124a19f437789e3056a073c34786b90e0219e4681884d04df235408041cf8e5236dc37687291b6e2494137878b17221e3445e81c50d96073c35c870115ca1bbc64689a70cfa1e8c461426f8e52071436581cf0d721c044928db70bda18c436b828304de0b2c37789e30baa06c44f28713066222f4837837d11a527963948ca91b6d0b2e39486b91b6e27944bf8b910e52071436587011b6e1bb45728c8d0346302c73c426f8e5236dc49285ed0c6231420e7c9250e5236dc2f686310ee61b541378b911a32073c16582349a331dcc159848b1a2909be49287291b6e17b431887730dae09bc6334d118ef23154633c8030ec11b260bb87910d9212ac5ba4c5198a21b5247fc57718cd182e14a851f0d590716492860b038a1a4468341c5924a182c2f781c50d263e9c4c741c591fe071401187290e12278c6888db7124a23f40e782cb1721344649285ef17960f8c26147098e521bbc6db41c5924a17bc5e58d11038a022418882ef219e2d420e2c9251a220714394870905de0c7c6db470993d623fc49285ef0e520ec454e8d1922462e445a883ed0d721bfc590807d11aa2bf43844b518d2635620e2c1c516a20bba0e2c5ef1796071417a81c905d3130c4c741c585d20f8c0e24d198e5224946db878b063e12ea688c9250bde2f2c00b89250d26341a47fc9250e521fcc18e8db68fe707047f98c7b0fe6055c4c7869311fd33ee3bd916099bf1b5c64786b085971ca467d89df1b7a0af42c38d110016337c165867c9a231ca435c8cfb057a161c7754cfb8e52344467d86b89a231ca41b982b7067a344438186cb103624f2688c729001619f457088c913d61fa267dc58718161bfc67d85290dda2b9267dc9250c0a0dcc31886ad1f5e19e445e878d1e3d0b2e5c8851913c60dcc15b833d13c627ac8b482ca99bf2494644c5ed168d06be2f6877317b21a3c6088aff0daa0fb424581ae97d32fa45a94c6f8e521b2c3058c6f21062b9449286ef13c62e4439482cf12fe322473c4ca989da182a653ccbd1425323600586ef031a00e403e80bc991315846a6800b0d71314649284ad0c1523b63c8869311da3142637c9251f4a182a633c3df20313146349898f05421b5a257c47d095d30a634986d897232e445204c0f8c7e18dc9144c0b8ac242145c8c63714892c3e2748ea293db15b47a649e799d6086a4efc9ed13be279c7ae8db7059e182a572ca270c6e288a305c60b142927b64f389df1eba27b46db4abd838e45f254ec3d707b2263a4f6c2cf1435279e4f389a3140e0c144ee8db693cf36f44f689e713f927b66de86371402279e1828db713cb1bbc4f149df93be25fc6de8309046a36da4f1d1bf1369277e4d189851b6e0c244eec6ef137d25fe4bf863712f5270e3c8839f085e10b40be89a9854e010a4c6c8030ecd25be2f784a30da9) (q (ReplayFast.packedGroup 6 0x269437586ed01a62964517818d1ae2065451f89871936147c41087a9196d06ae2b389f881a7034c24b899d02821ba411283ed03561e8c7ec821519421bfc37482350dda11045378a03145228e41be851f08f111063748fd9046a1bac376844116b22d5c2d6837d095239a43058e28895322cc23cc5670d5911067ec84411226115c2548479140d12a63208c8b18fe0df42e64457947a27e44ca86411d1111067ec86bf11462b8c3a682950ace38dc51e8e6913f10fb637482350dd61bb404b8a2512fa3f644ff8a6106fa0cd44cf8a53147206544238b2b11cd08964ce81410dd208d437586ed0002089404b8a611fb227fc19ac6a1149d08964ce800109ce1c4c18f81410dd21bac37786ed044a034c253849718e20cd43d18fd9042a0fb41b288bf08ae02842b881cf2192322c22088c315922d6222bc4a10026263c8a0815504f641b444343ed828226742738713063e31c419a84570bb2062c44343358dd208d437583ec844b034c25384e70e2626740a08631044a0c7c37686e90dd608d433b824704a60cd463883ed08af0d6c39f8c8307ed0cd604b8738844b18c406984a1094e139c38982f7133a050437686ef0dd21bac11a83350cee091c1298225012e25f45128fd900fe113c05e8a61056e12a2227c35b082b0f8c1f0898e844b1ba406984a1133a05040d5835b07c608920d5c50513be0852069c4e70e26034c2db841508ad034e22784e70e2626740a08c3900463c4406985b9200a06ac37586ed0dd208d4638899b031a0fb605e804907d9266e11b86ed117e274a0d5c6e9133a050453081ab0ade3f6437589d1136e1bb434f899b13fd06ae37681ab012e22fc2aa8cd5024209dc4c7444f89ce26e422749d382823f644ce8215046a31c42c2804919aa02f24dcc03f09ce1c4c240905923ce37124cec99d11fb139c301878b0e2626e470c80d311f926e67d086eb21b5267601188fc93370ef451a8dd9144913260c68fd88883274c50084c91372267438084408a6b31c48cb4405880a232c44a8a6b14e2028468186eb1e362962202c535080a29ac53886350e5212d4681872b0a3e28fc0c686ef167d24f637789c08e631bac0f240d181a23eea35ace69046915fe068901683d318d465940a18cf202842e981e8842b1bac34f823483d33e1c35a8a630282290c00586790e52275451a81e91bca1bbc57580bd13a208544648b410afe110c4be457f8d6a298c05081e90eee0cc465341e993fe07a435a8a630282290c00589d51a06296c51a8635127a25f40b584d90ab61eb42c689d110f22bf4425857f0e6213ec4f4836501c22c8a49ec1e914b618d435a8a630282290c00589d5014219e4681823513361bb45128a1309da008449e8e051f2e27a415a89d1152e09824cdc99b03d227fc35a8a630282002c4ea86791a062e2c1f788c3076220dc0058a350ed2156427b49d59486146451a49ad97163ef468041e98d6a299453886ef0cf21ba40058a390282291c414800103d213642ad8de5017a2bac5d689d48d6b43cc0508ca08bff1bfc4328adb1cdd136e26d85610dfe23bc2c686b51c7623247b24359942e26445088a7f138e26b4381835281431ba41ac4011814200421acca5d13c628542ff8358942b17fc50a4a5d8bfe28542ff8a1b1632050452e85e70bfe177c6818a17141a283c5348a10963317fc1ac85ff1439297650985ff8be617fc52e4aeb87b63b3a2ffc5ff0be6298487985df1a06298c527800b028228d45218a698a323cba4f1c00b14c617cc50e497f950630f2491c6870c51240e5c68a628f7b1c7433d8f1a8f0317dc5b942ad87b60c5c0bf8bb3085e092c1568ec1239d1dd62a087c088f737c423d475f8ab6158458c475d8bee2c9239ac5a3186e1b622d0c76f0b411cce401897e8d4b063405e46a19cd2266a34fca77141229645388e69134915d653b8a5913b627048528a7087db0fb4538457194ee27643808b8287db29dc5048a5913b63db44d241aba14602f489d8a6282831bac37781ab0e6a2e243ba81410d1e1a943518aeb100615c44c7414183561cd400586ed046a3e1c49e83ed10061d7c35082791a06073c228814111921ccc6058a0a8283340c0d587e9056e0ad405e8141138d0fb649e8f87046a06ac39a8b890eea1d9413f83ed0ae2263c34f848d1a06073c2d785151f2e0adc15a80bd07ca27422b8c05b1cbd0fb639a827f17121dd434a8b4d0aea263c68181cf029a0fb41f485b31f36448c28a8c4083571cd40d588030d421a9468182790d2e1d7c2ac800b0dda1ba411a8f87127a3d74228872d1192230c3f48837056e0ad405e814106c6272c4e480e10a3e13ea228c36506e60d6c05e41ab8e6a06ac3ba8b891c26002c37686e90eca439c13f898f094215c42d784ff02fa008c2aa848108a106ae39a867917121dd40058b4b04fe1bb437482350356278c3c083e91f0e340c4c784a10d2a15c42d78181024e32fc00085550902113c2ef89ff039e4a320d5c735169609fc1d88b890eea1d740d5868f0d46263c0a683ed0b6614543de86e91eba08d405e82b70dde1dd449191231205248e68182350dd21bbc5dc8a69193e32fc6e949039a060adc62041ab8eba340c11a80bd056e1bb437486ef0e6a2d2c13f81ab17121dd40058f87127a073c89188af11861ccc28a88ad0b6616bc544814d0942) (ReplayFast.packedGroup 6 0x16d428a88bf085e0ec409183731ecd059e2ec81bb0ba61a6c4c7817702ce0a8c21a8fed0405095640d8cbb00c217d465086e90dda31c4264823504aa063405e842511aa228c90c4425951603e43a642559afa132469381a30e9a235c42b84b91415077e2128201040606ec7f640698bea174c33c85d90362206c65d86e90dde1bb46cc8255099208d4375806118e201a403188d515fa36ec0ef44478f4e048a034cc71035a13240308255088e19e42ea81b1098a1e8c03488c910ae2f9c5a081ab006e20fc4ec44c598e202f439e8c4f0ae2281c4ec8985098a28b22b8c0291146209c89c8953138a31944b6444784aa31c4264857100c6235457e88a30d4a019a0efcc710dd21bb426486ef046a1bac034818d017a1cf450d88a307e2209c4fe8e93139d01a60338a3d140e276415a82f9121d019e03288ad151224d2032cb451879018e32c818d088d011e460927d0c51011638189c6805b00a43bf801e80572a8c014c02b005200b402280471b1a257403186ef1261018e031892d12ba1cfc4ae86ed00ca24ec402896100ce018c496895d0bea250c0348947031a24e445183730786235457c8b53125235c44a4406980ca24ec15a880512c2019c37f871500c624b44ae85f500d2147c5a489291ae225246978ebc80cb019c402896112ba01941de82f92066210c420885515c624e467281de80cf2574033896512ba018c49685f5168e2564431895d12ca05044a487191042250c4d286411bad261e3c884310dba05dc252898e9017152440547338ef2344462a86950e65255e010832d02fe2dac791815902ae1b2c15182b092ab22f44ab866b074503c60788042929b0c54346493f8382371a453c71d0ea11b862fe8b2c80c70114023802b005200b46c6895d00c6019e374896080c71b8449880671292018c681802b005a011c014804512aa261c4dc4067805600b40238029008a018c4aa89871a06267c49d81d300ce01a449f895901421af4453888510ae39b44a685e71ae21bb44948e5d128526e671289a589aa14a472991a6927f267449f499f86fa0c1473091d0930f011c022802d00521bac60746e18dde2572031c06312b9077e3d1894680c71bbc402896100ce011c022802d005201a4015898712b2267c91486410bc21b04498898712b200ac0168045008e00a44cf9229032a1784370806700c6229c3ff8cab03bd267e375895c93372bc43ee49878dc2366249ec65312452016374895c891306c464044738d0e195431486270dae1b5422d826d091211cc155898f0746010c3a28121154e15aa370c95d0be624fa213c8df1891101612e829086530c8c6e641e780c229d2057c21706c1018653180af143a139c376806110fe28243748a77127a0df41948a2f084e28fc42388c903ce261c304851f080a1324281881b090a276c0ba8b3b00f62012194c0af00c21e2c19440af8dda01840578427149a336c51f8a2f0dc229c437586e914b229dc6fb8a90884f025c2fa84268dc324f437680af00c21ba437084c90006282453b8b8b1192215c37686e9216502be6ba8a1d0dd21b8427684d30dde298c4e080611036276c5af80af1a4d25fe26e8ea28b9b0c542e642d182fe37342528c8f0dba325409e82d092b7005c4c747399146256c85b873892b72bf438d837311ce228c397800b16ba013453686411c35252e3be869907b9244e3bc8dc091cf2bf4026871b06e61cbc00588a316ba239c37b81ce91cf239c3bc8912926b288c28f8a3287bb1d8c3b083dd1005244e3448a9911461c6c15b8337109923fe47f88ec90131de440448e78016228c57e871b06e63494397462b82821dcc5a686890ec60ec40ad9179040a18ac2478e0891471bb4079c0f310aa2bf41b988a3147e211c51743298c0a0ca438948a381e62bf4394814103463032079c6eb10aa2bf400580f311ce228c52c48e7801601840f288b38bea3662079c85501e5228e1f88a7090d71bb404b427b846e09ea42ac2b70e361bfc42648218dda2572404d0e7045a3dbc63347d78be23c7a39fc81b12691ce638d8d2a8d730a843c8817f1b9a10cc09e8f0e8d43010401e855483530b6437c81a8815f002c4e086e914ee06344f98373015e261c17e8c988d3f004c4c7409b813645f4177460b8abe21aa2e6c1c103f516b689b911b05dd15d61de8ce4835706ac42a4295852a2ed22b8cc71099228b450389850f4e27643a780a309ae235c0038be7147a202435245058c82308226cc64b12fe463a108c1a311aa2bf446b8857097a08445168a1f1522288a264cfd9031a1412254c7d7105111e65a78fca8883129c21c8458842b2aa451040d39dd602f2030c6eb14c61bbc4e080d30dd229dc4d28a59032a085468186b9179e018210aca1d0be6366437480d30dde270410a8a7681a728744d28a590dde27040ca80d308820b3c37486ed14e229dc37083ed0bc219046194441934a296437789c1032a034c52689870612136437486ed14ee28bc4ad8ea90dc602bc15a8853031a276c5798a3f06322c0c59343ed899233ca069c0d3143908960bb8b7481a7298c375899d09ce17cc3748a77046a034c0eb82158d3e33cc3d18fd881a7269452c8235057a267453885e10dd2034c2ba80bc81a7267437489db01a61e3c3758a0914e229dc4d28a59032a19042f08b7b1295034e2f986e914ee)))) (q (q (ReplayFast.packedGroup 6 0x3451c80b70c8628c2006c00d0dfe0182006c6b3001a018400186ef02490a1e33f828680d70b3c506400d80d628f400689f9000626543758a33016e28c419786ef136239a4416400d92720d9400189950dd628cc37789b1032a01ac51e8061001a28e45ac86411091003649c8fff016e28c421a8657083e00324f1c5ed146900360068a0c8caf195c3c789e3146924e64f48939086a1a1c51a49e99272385451a4225a12e12942558225131d278e2f686870dad24e637789b100d628f405b8a31065e000c4ca86eb146628e473489f90f1e24e44cdc319164e0f3c4cd90289273000c21a8a3512720ec464b8a0d0be6221a4e8c78f02fe3d8249cc06b147a1bbc4d88003132a1bac5198a390c822d644e580b714620cbc73489f90f1e28d449c89771ae205fc19885f3085e249c1e9923c927306543548f05104d2446320828f1cd510d64e98a37016e28c421a882d9472190e001899d141910d63758a3300c2000c4ca83ed9cda220444787bc865f1ba47ec41f78dde3baa06bc70103ed02de21a806b09aa161c69384b5147a0fb40d18061016e272c3808003132a1bbc4d889111cf224e205bc0610dfe13542c384b500061bbc11a86e9147a068c1f6807d017a0cbc18c8b27013a32144308ae715fa213406b80b6865f48fc4fc40038dd21bb419781a3000621fc506400393a627e4376832f034605040018a3500c228f450f86eb06fa206c03489cb0c8602843808a80800728d42fa86ed065e068c0a08061147a287c37586ef0d5e26c44bb800309ce29f42d589cb1e9227e2001ca350dde26c4376832f03461abc0a08061147a206c00189cb13a227e2197c32f086b1bb450f432f865e25dc21a8cbf141910d63748a3d086a28c44168a390f1a1dcc4fc80610dde48fc4d8482d946a1ba451e86eb1466190440d823500d2272c68182b50e063e5a21ac6e9065e25dc3578a390282018427586eb146628f43208a35086a206c3c780691396190c050870124e50cbe19782348f4b2e042b8432f89ae0af405c86eb146612d43748a3d105a1e941b28373017a498c464832f028221fc1f685ab205a28e2197c32f13c61ddc1ea91b3085d278e1978a3d0dd628cc25a806107da30f42b886310c8228e430282a90f1a3c7c21683d304591e963d282fd1396206c51a47a58dd228f403f87a51192495c6ee482d80fe02e44fc87a511923abc030814114622e2c372882c93b70f2472249d584d627b445642738e0209ca4e9c6ef136127464608976938b0f943b18493226233a40ac81551eed27064e08c34817f1d8c05f8626938309ec47d49b980ba01640d249a78e4635144de4355986a23ec1ea91f5091e0d524d2c3a31add267e6ce898e93330c9c825498d87ca2eac591498b834a263c870876492db1a3c2be43eb87d62ada4b2d1a513812586048812e92bb059441f40578142015a4accf1704ed015e02b8a66929329cc5d78a54928f18fc31e875e92872924840855b001628ea49dc9a123f2275a284c87b0a1124e62d484b8926b2e4c4b94931886619641b1492d8a0a293a3bacfff085900a60148774925300a44d3491d80522a6a41ec029107907de01481f684e700a4139429980520a62488c0291ce10c4e0148312882700a4209468580521a123e8c0290fa1243e0148ef0834300a40d048c180522442082c029020922ce0148dca86eb00a41ba438980520e22456c029188d0646014819090c700a4923483f80522fc2410c0291aed0e1e0148386900b00a47734111805204423e4c029201108f6014823c821700a408547c58052364a3e0c0291acd1eee0148a848f7300a43e247b780521f023d0c0290f41012e014804a8f6b00a43e447a780521eea019c02900651e0e01487b88eff00a4550475f80521ed239fc0290f6d1cf63af89fa86d300a44da89cf123a27f44cc836914ad0bc61788bfd05d91c1e3448f730f062632352c56717bd111622289ee8baf17dc2eb41a98086023c0d4465984da2c6a2b8c1cf0e5514261358c6b1315141628f87150a09140e48682dd19c913160bf8b0e88e736ac2db44358bea36e2138c5ef16ce09c457f44279a7226ca12ac21f00a5059e02c805b089e0fda091c6e914be048c3748a1882471a1c3c385ef0caa3c7c239406b8dd228ea034ccbb0a0617d437586e9046a1bbc376881b00d2048c24288b304aa1c1c650887f18e213240308427031a059c9128f7f1f0601aa213c87f00b631c426480610bea349c3a688d711aa215c21380210965109e0d18ed723e109563748069024621fc65d88b3103631c437684c90dde08d437580610bea32fc83f85d30cf2059c3d1801b1a4e068c0f8874d11ae2354108885716822bf45728a9f23ba2a4414a4167817a109446b88d517ce228c28441238bea36642fa8069065e09543c78d71004a32ec40d8c710dd21bb437782350dd60184281842702ce02f40918739086a209c4ba89c9222e1aa2091d10b0245109e2138069065e17d412a8d710f1e1c4c2698cbb10361ba4376823500c21e8c00d843513b226145eb8e5c886b283428f89c7169225ca213ccbb00c2109c3d18d8a884f1564034832f0bea1bbc37582551ae200942ec81bb0f1e32ec40d8c710dda08d437480610a0602f40b38cc9086a1a6c0fa8426886b263c0bb8ca1086a417421783b102460dcc54044358962) (q (ReplayFast.packedGroup 6 0x273418c8d0705de0f6434941c59bca1ddc18c857b04722c9c2498f7481ab000c6ec8ba707820ef41df8861115a2432042c5671eb500e63748007838a29dc3768a1b000e298437780d5010a23f44ce881b18e200e4223408581aa281c0e286ed14c21bbc4df84c914ee0794042881b05a507960e2908a810b079406a81c514ee292c50386ed0dde26fc2648a2d0dfe02144f8818d034608aa169c8b113b108ae37f84d517b637d413589ed16861f420f2c0d5038a292c50386ed0dde26fc51682fb0346207c74840d5838a001c37686ef137e286c2648a2d0dd6295c53b82cf0f1a261403f86ff1f4a292c84581e5134643fc184821113b20c646f082b713e2063459380d5013a21844b1421189ae2f7c1c441e59436298400381c51f4a422c52582cf130a1bb437789bf145a1bac034881b03ca27640d18e7881ab071453b8b1714f20b4c4f88365133500e637680970dd600e2003c6ed000e071453b86eb001b063422889de800f29843768a1b0dde26fc516849f130a01fc53780d50be632843768a2d09ae071453b822b001a1bfc50d84c90dd61d3400382110146139c0eb89d8893f1bb450d81c501aa29dc0068a2d14c217cc6b88a4b034637d4650810081ab29840e28a770456281c24f88d70ffe003437f86ef137e12ec40d80d513b112ee50d86ef137e17cc5038a6f0dd6295c4d190ff060a32ac66e449f838a003453b8a1b020229842f98ca08917014c1ae445791aa212c46b88570a4212f408384fa88a3025c01cc0690071109e213816e836719fc0d98866886f1f243af44358f6e4652213c04b0fe110965f48d6c878b126c019885085f7281c0e28a77145a063488180bc838b29846f4800b02821bbc4df86ed034628b40e280d11976276468182b514961cec3f587a918bd071637586ef05f61ddc3b98de91abe0712195c2750ac50bee0a08a4b00161bb40d18a2d10b20cac4c282fb13b21bbc4df8e91140e0c6457583db0d4635e43b2432b9bd2286c65f86eb09761bbc2e983310d321a3c0e242fb8282292c73c89dc838b028430740f98f3e10ba02fc05907d223aa002c6eb000a0bec07c83c50c6a02843768d0300be01840058cc1157e304a07cc6ed000a03e43a38d270dd61bfc64640f98ab20714030405f800a03e484240058dda156406980051a4e017c01d80d30ab200140308d27031a017c03489de81f30f143a38d2705f6079421a86ef07da109a069c0f91a4e1094069832b0d3235aa0dcc8070f75034e0dc843501a603e46938773078a35340018719158203e46a680f9000633040dc84350e32034c6938773078a1cf473486fb084d109606980f91a4e1dcc1e281b9086a000c38c873d01420bec31a86eb1a9a109463c43c5878a291a212d171114906e60dc832a8563047c3ee41b98dde034c07c8d2719760bec3b980a100061c6439e87291076109c31a8abf135903e6069873d0e52002c3cc80610e2a1e8c05e81b901f231c4158860510d61bbc21388a3104e235401b8425036219e4640904903c90ac63d180bd0372002c63886ef00f906e60dc800b00c21e8c05e86ef084e080637f80848373002c06987290f3218143768a7d00bd034e2ac82b101a60bec5a68d2711a6034c17d82b10ab22d34030820103721a1c35342018ab22d340308d270dde3bac499886a83731cf4158855901a60bec5a68061037203e463886ef084e0be4353833d1902116c0d88ddf12a6248c41386311e4d034e2ac82b101a6349c0e2cc110655034e06986ef084d034e0e282bd0dda002c0c680d300c1071630987310562156469381c5040202f20e2c5590562349c21b86ef067a3e6c38b86130dda1bac6088cc1039e071221bcf9d07d61d9221ac249132d0ac621b8613014210d405e82b10e7a1c6c55f8f40886f0bec1248559086e018461a8a42886f10d4158873d0dfe02f47dc8679148606e42e944358f46156469382b30657092452142fb84922912158c2491b22291a124c5610ab601840058002837306e4124856100c109260dc800b0ab6000a0dcc73d1c0206e2100c7650ec20fa434a898a8373291c5218d650bea179c4cb86b5148105261ef82b0818f024419680c6827305240a880dc824b02b4434408b80420c6c0928043026e06e48be808a826f07fc1248200824b10dc24f8458816f348c05481a5029e0372035c5ef0d1e09c480d40039a7a274c00681410e521bb40d18a1f016e01ac51c8003132a1bac5198125017a245485882fb12ee0cac4e54125824a003405b8d491bc902de376800d02821ca40d180b713f201ac51c86eb146619044648139046902de0358a390dd628cc32080b7000626547078234824b08d403580a1146e340c51c86eb146600340a08729016e000c4ca82bd1cda115c4408ac3111e232c63e8137198a08141ea845080d702dc00189950dd628cc3748a3d0dde26c403589f9024a340c33e8bc6824b000c4ca86ef136201ac4fc86eb14661ba451e800d0ee602dc3448b4d024a02f462a8d150916278c80d4125860a1c6c4848bc7103218c4418862a80d71bbc4d886e9147a00343b986b307f601ac4bb8125146e21bc2718689017a1d8c47383b11c79049637789b100062654035897706121bac51981950dd228f400680b71986222c4118ad9017a01c451a40b78dd6000c5ac8a39001a177c5a38a34801b) (ReplayFast.packedGroup 6 0xa094c629186e1b6a068c175015a037204dc78b09d635c40bf833101ba026c06891e902b210cc369905a81a30cc40bf878b133e48f204dc4eb02fe0cc406e8ec70f16016c252923d0b7204ac601917c8003026c04b800100ca0354493800d09d61bac0a080d1030248f43c7817f066247a409c89308137041c04b800100ca0354493800d0dd6050403084b5063e277c0c08239079e274476381c70722026a06ac065142600340a08061096a1bac2288003012e1abc00081ab0c823f2c4618ae30e5213242fa8d7100d1025e3758065142212d4375809708a2000c11a80650e5200340a084c900c203540948fcb1186284c40d8cb9138d04a625a86eb08a2000c28f8c310dd6190425a8451000608d4032800d064a285c2d589f481ab01940944097846a019439484b5001a050426480610356025c001851f01aa21b4464806d19de30347e5864b0ebe1f7c09f409780ca25cc0d58097035e232204bc4b5031a02f404b82350dd600340a0806107e201341998631039e1e2c2f6814e835f08d425a818d017a0dcc15b8065103a39344c841ab8dd60194508414f8ad6248a083c0651425035642b893480cb1bac00684e70282018425a8065017a035447e878b0c061c4c11a80f310c23e944ce831d19fe11440018dd90355035611a8729096a00340a0806501aa018405e84c901e6034446a8069012e31b46f7911481ab00340a0806510fe03464ef806080cb003425a8729031a03540328107046a053c022c87f0f1e139c0eb80450be603420a7c00d0282000c28f8729096a132403084a9029e232461e8641139e2d244bd414f96820a542b3851f0c823eaa083c00d00ca1ca425a814101aa063400180611ae200042f98def1259019639484b5001a050406a86ef031a000c28f84c900c2041c0a7806511862b8c41b80691bde13da034c061103601a463880a100c5053e006814100c226ec000898114062e4c5948eae820f00340a08729096a0354377818d0006147c264814f136e27fc19a8001020d053e0068729096a0354377818d0006147c0a78181020f26ec0838a02830300340a08061096a0634001851f0e5213240328bc91185053e006814100c21ca425a80d50dde0634001851f0992000403288c315c6053c006814100c21bfc18f85f30e5212d400680d5031a000c28f8141099201842b38ce5020208541d886791ef616b402d8484829f147c3948c7106d2049e2b38504820f00340a080611d5e232442b8b93105225a4121897a81ab063427388fd095a1e2c3778fa501aa16bc2db81810d42461c093814d1d4d035627388fd0f16180c38980d50dde06340a0858519aa053c36788bf1c310356256805b0302325444e8d2281a30c641e7899b05de0bb41c887dd20da33d40e6404586320f3c4cd82ef05da0e3c1c887dd06c609d4600400d8dde0114083800b0006003437580d124662a4452740d181a20354000804514260b3c4ff40d1808a26dc00681070016034400140f7919231ac3248d3e81a3135406840d5808a26dc06a84b520fe03dc0228005020e002c001800d1ebe40fa06ac97d008b1bac02281071abe0792022c6ef0dd606bc25a907f000a03dc083800b0006003429487290bda17cc0f889c7008a25cc73c80d481a30df406841e5835e12d483f800b00061c6400685290f4906be0068107035e17cc6af800b00061c6429486eb246615c20d7c1af01ee041c00580030e32003437786eb000a0acc0f285df0bea1c1447d835885671dcc57f41e58e32174c34c81e4835f041c0d7875b16ed06be0d786eb0dde03dc083800b00061c6400682d30bea32ec13d81cf05663e6c2bc89c685a706bc25a8d7d000a08d407b81070016000c38c800d0a52249c169870d0e1647a44c58f230d46057c5ee8bf7017a0df46f289f485a71bac377800b00061c6413d85d3182230d45688b69039e0f7c49241af8dd6041c00580030e32003429484b50be6357c0e78df7170903de07b800d0a52041c1698b65097606bc0058003108e1ca441d8a910dd642fa0d7c00b00061c643958631035d12ee0068529000a041c0058ed50005034629480d085a7041c5b280050016000c38c800d0a5208d42e182d2893f1d9448d8db4888f1dcc4e2857a820f00340308729096a13242948107017a0634001855d178a214c62f42fb97fe3aba169cbff108d041e11a800d00c212d43948f0911861bfc11a82b7099222ba073c10701cd08ae3209240842b02845fc857083d72b8c41b8ed283cb073c62d40d5925626d2006c6eb001903465c08846801b283c5588a4301aa291c5208641141e359425a800d1982034427689790dde26cc9178b9281a3003400180d5148e290400280d10a0a0182068ca4101aa291c6b281e50dde03444d989971cd227ec18c87770e25079652084b5001a330406a8a470c8227343818d650dde49044d9400d81aa002c03084b5001903565218005141e180c25a822b1982035483e86ef059e26cc4fd837d168e018437f8f470d59035650780d5149a180c5a340d583ca27ec1158003096a359437789b303d603520f2c4b5045633040018005141e0b3c3778a9f042a027c4e688531dfa2bcc03081e5121908ae25a8005141e002c0c680610dde02f437f89b301e6218446a822b059e41fc26881e5813a0792115cd0f13f50796167897910be))) (q (ReplayFast.packedGroup 6 0x21fc4ce86ef21b9025e376800100c2006c05e8a2116a6235439c823480cf1ce446a8ba2805b006c05e806703121bbc0fb8335012e074c05289ab0e7a082c0d68971005a1bb44fb42498e722182016c0a30e062f4c73c807f0a4e0dbc1b8802d1925082e05286ef135607dc19a8189003602f4105806116a6235439c80388417025c05289f5197e1bb43b583df13ed029600d81f7066a029438186ef1f3606e43f440a58312006c05e80a503ce002c001823506ce23245708038814b07dc19a8189046a0be400d80bd012e074c3778f9b037209245f68b5311ba1eac17c836704ce1094052890e8373006c05e87270e4207e204bc6ed007206e40058003000227dc0fb8335003602f41d98727012e1bbc0c480010a3228a44d783ef132507e6001800b03cd07de37681e5012e006c40d86e9000e000471a41b9803602f4030806703ed025e04b85ed168e018437480070002006c05e871b0dde062437689af13ee1ce41dc81f88347002c001418d82d225720c4c6e900ce001c0008e2080d303941a64067807200043768067031200e4376801b017a1c6c0a08061012e215446a80690072006c05e814100c2215442188270312000437689f70cfa1abc19a8f1912ea35b40d080bb1749062601c80010dda006c05e89f713261bbc4d7814100c221544218da5088e28a2069c8d712522e8a050c189051901160dc820a8037025c376801a8077157462d401b866600e400d89f70076289c0c680031a06011419a872904e60b3c0a08a21034632240508a290c6a07a463f88cb1416125c57485f317aa264c0698755129e25d2167c045066a006c4fb8061077a1c0401d818d0dde1bac4d781cf06fa33249414273803627dc02283350dde26bc13980610e02218a139c2730bbe2d1a139c045066a1bbc4d782b5003627dc01d8a2714523ef4461803b1a06011419a8703115d019e37789ae803700ec0c68d03008a0cd43818a0b0dde26bc15a801b1f4a0b3c69b907f1962375200dc045066a006c37789af056a1c0c4c9803b144e340c5148dc91c5100ee375803900021bb45128045066a0b5c0a0806100720004376803b003627dc1de8701031a0cbc37485f50dde26bc13981b11fa219e4640874f1452235457e806680771bb40c682d700720004512803b05f619e4511899314521784320814100c2000c08088d70dde221445c85be85f7011437680390002289417d821f043a123217dc03900021bb451286290c5e34d431042d78dda06343748007000219ac51282fb00c2310c02283350e022884001871905ae492415988d485af1bb437480070002289433582d705f71a646f242d78dda1ba40038001144a0114335801b05ae01640e5818d1442000c0d18061141617cc2ea867905f50b5e374800700021bb450585f3090a0874009862105ad19ae374800700021bb44fb818d00061c640d18045066a1c0c3778edf135d123676d85d2875f124c24685b0808b1bb4022412d825a0eba22ac18b056222a217dc55d0e3e2b2a159c84b08a9071638f8519178901160c686e9000e000415989f7008a0634374800700020acc4fb81c500c238a466480030e32068c5108bc511862a443978a2906ca1e344cd42b38cd61ba400380011c52264c0c680030e3208d47348a290566001c0308001031a000c38c89931cd228a466482fb088f267450542fb80061c640d182fa85670f941598446808b0114505466b8dd219aa33ec81b012d19ae003800110362892334c2b701ca1fa48fb440782ca0f04203446986ca3ff4206846902d21d7a001c0031475195e1d88b948c87070476c462b8ee23b2c58f8de28c0b1e1c1c983d50c0a3ad2307c3930ee20f5493286058ec634cc0aa8ab88bcf189c38786d88b871f2454545ab823e002202fc15500bd16163b68afe85e70f6c3b882f302b20c7a2bcc1cf1e81158e256877900d5156e0ca8cdc8aa3113c158c2b106c5075613982b503a9141618b85ac84ff1b1436387910cd62c4c1d1855102fa10c42da827f02b6124c4c743f982b60fe2279c79119a62692276c2a90dc111763c8845d0746153c255866b0b6a108c36d445d8f22095422e8b130d9a20aa22ec4ab0f2209944d286d3219909563c880d50e8a315c58940f1843a085c12a898f08ba03c2275c3d117d5138e323802a82e3192c3bf4133826605c2259c77d166e439c1ee86a3131d049672587b706e901ce27280c7024a01cc010808b096501ce272860700e504960b9812489af0aa46e644c990061e72089c113070d12ee158835a8953104c2de447990220a4a228ceb5158a0faa1efc001000d067e0cf85eb1f590da634386d886b308744c743358dda2724199c001007108f638a887b1192235c635858b0e561cbc557846d04790c7e6da8b60863b19c41064319841200aa169c7271afd0a563478146842b24f4343873483e3297c04bc0970071079651280011f0d06be45e841b09e506ae1538b7483030ad448b4073811601cc4c7414f8a3a13da083c32d19ad03ce18684ab094a2a744e140d59156318204dc2a92345025e3768001144901961de827280031bbc000406388f23392006c0410cd1000600081070bda174c0068141012e00043c584eb020e17b4389831f18e212d403286eb01aa249c04d82350e52132403086790d0e018c0e788d515fa03cc7e580bd031a) (q (ReplayFast.packedGroup 6 0x45ad4135800204d21dec0010da10ebe0008db6872f00048fa4371800217e21b7c00122790d5e00088c4867700042e543398002103a19bc001216d0cd60008e7a866700048564331800239d2197c0011de50c06000833685f700045db41ef800207ba17cc0011cb1009e000802685af000458442d580022462167c00106750ae60008794856300044d0428d8002292213ec001140909ce000879a84c3000427842498002299a122c001067108de00089d6846b0004536423180021e4a10cc0010f2d082e00086fc83ef00043ce41ed800229ea0f4c00114550796000898283af000452a41b98002184207fc1fd065a009205fc001149229cc51585290016079c05a90b714f6250c7d782e3017e000c0c480ff007e117c45a8a5e835b21d413587b6831314a43978bf71192230c0b5816516822b8c2688b4304d622b207fc00107f644f48cd83b116221d4205fc5290016079c48f87511786230c43b83fd0e5d002e00581f080bf0e040b48bf6801700040c4868901fe3da40788013017e017c05a800b0ba617c448081cb16460d945398d25012a2c1439740ff817e017c07f8001001629cc4f78d25012a2c144004189800202fc539863100be002c0018a49196a230c41b809481ff000450280ff14bd02fe32a876d00be1a2405f8aa481ff1dec02f868901fe2b3c6f581a480bf1de402f815195fe07c202fc73300021de4404805f03da297c096cc3502b63b72067c0e30ebd033600089d706022812064c00113ae27bc3ea8982818b000450c40958002002c0018943016a29cc69284f680bf1de43834053800229cc00080c900160f9406780c5012a03341028455025a014c0018a6714da05446fe81890eb2017a0c4c80323dd05460008a6d028244f433c8c048193002c1f280cf018a025422a81511281031606783e5001601742a882751282054400580cf07ca01742a8821922fa000402986fd0192002c06783e500ba154413c8261137216742cc82750efa03142658941131a0cec367843f03e217dc2d140c5818a11ea0a8c31105aa2632096c001019e297c39983e500161a3c13081591372069404a845522b1033e00083e505ea07c40e089a100a636dc52a8a7303920fcc47580e1001602d4067875914da0544130857b0cf206243be8a05025a31e437d88a516ba2bf42b84189800229b402987590016000c02f83970f39054600080b500a607c41f282f503920fcc47580e114e636dc0678a6d03821d640058003048a200c02f8d33072e0502067c0010016000c399868f149234941308cb50ab2399a064c05900ba0f940058c071fd609e42a8409591d6033c25d405f800202d45398a6714aa268452489bd03d22a0c66140538002014c6d183e5012a0bd413a88a91646038417780a5016a1bdc37c805f0e6606b418d8cfd221e44f4064405f8002297c00086f90dee014c59180e107ca025417a8da304ea02940058003016a017c4c786a304c205042ac88031d66330427d886d101e215c4668e49182629b202fc3e5012a0bd402988a90915014e1f2809505ea014c0c5827506ae23aa029c3e5012a0bbc17a81b900a605441f981c1039206240eb898f0df2017c94484210af5054602981b907ca0d8c04a82ef05ea25ac2e386f9251233f42108eb303ae30b2029c1b9012a014c0a8818987ca0bbc17a85d10392301c210814082a3000404a81b907ca014c79c836301c20bbc17a80a5001602d44b58189039a017413e85c91fd6119c13084210f3a15642cc859f090e1bdc78b815080a70f9404a82f500a607040f8405383720f941b180e1012a0bbc17a81d700a625ac7588feb04c210842ac80a5016a1be437b815080a70f9404a82f503ae0d8c1f981c900a6263a0ebc3e50016016c02e8189039a1a8c11b826083730d9405280b500021ccc1f2836301c21bdc53d80c8835b25b40e640c98016000c660872f1192230c42b8837097234dc27d409587ca002c04a82b106b5025600583e50192033c13a8001012a297a0a8c0010016000c5338a6d227a2d747338cc4825b00048218a66819f23ac111803d0fb903261f2800b019a086406440cda0ca0622064c6f9019a200c8f782610426002c1f284551282054405680c9019e04b44c74151819a1ccc40191ef04c20544000800b07ca11544a0902f0675054635580b0819b00041f2800b08aa250406682610af6297c000868f1fa61e740a88b06819b000400583e508aa25040ac898f1a6602c418b80cd019e050450c85fb1a4506261ad85ab06c504b61d7812d1be6002459140f18c5203c4313414180021d8c264876881f3000447d84c9209902f63d088a0816b000405a80030e3229ca05ac00b014a1c540f340a5800229ca04bc71f0a01018634b898e80731a3c54c402d89ca08c200dc2b91c562eea003c0f90865000637680010666282a000c02d00c205043bb800116aa0cd2002c3db093d000637786ed00c21bac00286030c120004374801a80031ba400388890002264a00dc01b012e001a002c02d0eee00e40024097800202d201cc02d066232f2002c6ef028200e483f801b017a00040028975135e092442f40618dda025c0f286ef005a1ba400380010be602945108d5d00c206e400d80bd135e01f439c81c111aa32bc5b740a5805a139c0eb40978dda00b400d833518e21ba40038001012e) (ReplayFast.packedGroup 6 0x75c14682c3080e07a48b1846e893b151c37e42d581fa000a0b5c05f00de03ac0eb828d0dca09f40f2844505aa1bc40b5446f8df23b8a0b5c1a302d6029428c87ad17ee08dc1b6805305c511b637a832e80bf017c20381e880bf12d40f6805e86fb0ad41718053046d017e02f82c381d63fe2090c46d08de12e459c88ee806700cc44c865080bf1114037827d0dc61b9414682490e5218d431f863d00be00cc3d388510f9e48d41718121056a0df411b818900a6079a090c5290dca017c05c8083097a2b9c43c849d0b1501be075806f05c60adc7fb406f81d60b0c20381e9024202e41fd86e30dca03ac1468317079e11140f6866b0346079c39280a50a520bbc0378b4110f6235c2b285088cd703ac0eb86f1080e07a409081ed088a0b6c05c86e30dca029402981e7174e218446a89d509a1101e07586f703ad04860758121058708dc15a8ff682c713dc5828b98824303ac0eb86f90242029407581d7051a0b540b18529057d058e0908ee3056e0b8c02981e7014a079407581d7051a09240b18d8f057f1bdc0f441638dc61b94146885315ce215c57188791192058c39f84450e9904ee2f281f082431c94075c28d049218c42dd83af0c1219ac0f3871d0d4e04ec17186d101d61e1c37a83930c3e3b8c28a82b5046e231c1e780e102420d6c08c831703ca32446c7843110a6090441b80431e26151208cc3cf06b608e46cd842d115220ba075c6d10dc604ec35382490cd6079c2dd8609075e18ec31c828d04fa1b4c38082b501d6235c46e885716821eac08c82c3057e020403f84070f4e1f4c0538c84823312d40f684be81d70af413e871d185621d43a886c50dd207c434081650aba1d7c3f087c50d9a02041bd80eb0232210a380c5bb0d6a0eba374c71d18561a0437446fd8a8a010a377c6f5075d1bb600480888dd70d8413b80a08dd321d43dd46e1888a1d420b3c0590142059a369c1e70d6a09f425a828d03da0f041df81650f6e012c3dd875f0fca1f14703808106f62b9c42b87bf10f203ac2ae8e828da304ec17185bb0d4e12d4124866b03ce1c7430483af0c7618e41468631088a07b419b87e9115e21ec46b88530da209f42cf8e83086e1d32368cd9f0c3d1b3e16782ec8d9b09f4771871d0e9e1b1433c868102ca1d7c34b91888d8b1c7443a87c90e9d1ab607d835c8c3f1e1c8c544af8f0e0e4c3678ea50e8a1a44257413b888a09242dd83af0cd61a9c36285ab02763b8c25a81e70e3a07b419b87eb101a134404e861f07620ee457a827c8c3f1c743f488d708f504ee25a81e70e3a18ec31c828d0d5a187c34081ed066e1fa471f88350f52203470384d10efe1f043dd813b06a1187e35681e70e3a0cdc3f488930c3d1ab625a81e70e3a18ec31c828d0d5a0cdc0f68e3f0f52381c3e046ad8c2a1ab40f345ab8d9a079a0d7c23707860cf413e81af0b551b3e3c387d68d9b24dc11b46c786120792362c2b70d6b1bd477146af8c422352356c3370d590d3e1a7834901c61f021a3c347012d1ab638e8f5a82d33b8c11b84671e9d05960b4816500551aae37983ae8d4f16ec1d786a18de607a234bcee306720be40a382b08d130d241a883130d111a5638e868109fa0394071802a8d1303943dd40698e3a185403487c88cd716ec1d786090c6219ac0f8467d8d1e07c2335c76d184616144dc815b131e198628980c48c431c8c60b46119c660312304c249046a18cc0eb46058ede2792301c2490c6a08d2096c6990ede40ec09688fa8bf70cac314862f0cc2123c23145f98a3e305a2face03108d0bfe11b82ff0561171e15b91088ad31aec23686be880b0c3c3f9417b82f614f42d84297880a0a5a02fc52f00bd08562f2821482c308a42b4401182c200422aac6ff0b8d03c67b480f0829f1c8c0a74553807a49e227ac4f50aa9144627a8552801313d4004446389ea118a001c5110005142e28580028a1b143400140fd81fa000a29fc53f0005150e2a180028a8f151c00145078a0e000a077c0ef000503d607a800281f703ec00145458a8a000a2b9c573000515be2b780028a7b14f4001453b8a76000a29cc539000514de29b800288c31184001445f88be000a210c729016a2a2213ac729016a332a0e6c729016a2e2a0c5cb27205210841ea8cfd05ea0d8c0c58275039a231c47d80528423158410845a58e2e16922f9c7230c2d034e38b80d2842b194c10a41b3879206ca2f6c4e512ad077e21081de80531c7401445e18dfe27b22b4c77915a501de2fb8076863f0f6c18f408b89ca022a008c56900210b463c882d08b9717bc4f345c9862e31720f9c63503e5171e26a92668b570cec63942b38e320aca0b3cc1d02cd150638f8540855b1df4156459f8dfe219204cc6010131024e2fb809287af0f5c485459d8e661812282ca9d0a09031e27280c6837b17bc0de457f8bee15fa01bc701006d15ee38089528aa30c3481045138d2225ba20bc13d082d13c63c4895489cf137445b44cb8c02487a264c68f1f990f763be83dc89771dbc5c842298eda08a2208c14d0821127e3498146890b00842fb8484891b144c001448583821e0409b8f0718f511ee3908750835f0d9c6ca4001800206ba233c00122591156000893a888f00043ac44458002250a21fc00112910d560008354884b00044d3440f800211121f7c00118a50886000822087bf))))) (q (q (q (ReplayFast.packedGroup 6 0x4860f480330242088e2a58224824307a409086310066088c4d282258dee0eba111c6f320b904fe0bb86928243038c01987911ffe0e3c2a486cb0241000602880331226000477183a1027d04ee3c885b506ae108c60c4001866e0d9402880330c6200041718fff07260ebc1eb82b104460794090807f061214542408b9310ba04ec41183ab0b9d088e28281f080030af40288a9d01c600cc3c882490c620cf415b81c310a620640008e5d03ca05fc18b8bb31b3a0a9c4c783ad015a2bc40ae4001896a0d943c883a30956153c2da85af02fe00040f28e4d0561038e0198051049218c411183af03ae08a431c863b03ce1c7437986f503d23b8c19b827906ca0e4c17182b71c7e1b9c3f4880f102e0894071898f19d6246c0f282f700fe171a071c71d0ab215bc1a7834701c509e63c8874518c2166c2cb80d5054e124c54e8430844b0e8c255835e84471bc409d80a50066014431881f111da09ec02c857302aa056457a83f31dc61bdc48d822311d633ac0f482f70bd60b8a111c6f719d60cc20b0c4ad01890486019879100a218c41e7861f075e058409086ad20520d6c07a822300860a9c1078225131e124c248850a84470f3c090835b20521e4402084ab04f2088a1ebc79109d90586318861f00a20ebc01981610243187c029879102423cec2fe82a907ae337a090cfff095604841afd11303e104867ff84ab0c3e014c3c8835f0b6a05dc211812086bf3ffc1e7879106be107c5938cf102b21794476435f89562cb436d844d0bca1ac213cc2a104f21b6a0b0c03300a218c430f83af079e40a41ad8161054e0a84111c22311522eaa0b0c3cf0f2210c40be817700120f3c3c8843102ee04840b0813b0dad058602e8eb104f20bd487b835e82431e44112898f0d2207c2084c07f12bd034e275842e810b0b844c7405180a200cc084808502421bc405286030c62034c29c853d1ffe010c153813b0f22323c36f84eb2199034e04280510066048437880a50c06034c318816107660b2e09d82ca87671e442b9835182ee0882170c4a50ade16d212dc1e502c31314062412180a2021408480330c620ebc304853b0c3d014612480850346079c38e8c7101a607a411b80330c6209f41b881211dc6119c15a8161075e075c304853b0c6618e431d87850e8a0d940288b011b5d014615a85870efe1fbc40987e9109a22bc422882710320b7c02882e082c308dc0908467010a068c1b8824903ce31c46c18ee3056a09f438e87e9022104fe37c83ae810b05840428d830c110216042827d0212058405280d303d2092439182370066161c35986f10e661bd40eb81e718e20dc477184670c7218ec15a884d115e209c4218819006e2ea46d7877f0fde204c09f836500a301448dd825a827f1ccc37a8c710de21e1419e86310e8a145411b81e904fa075c77184670e460ad445788190fd6203c31c863b056a36bc3af87df0e4604fa149c24105360fda12dc5830806096c14940858212058405280d303d209243918237006618c41c987890de21bd43a286091dc61454630859d06020ad415381e7115e214c042817f17260792042c2b519f210c411283b10cf20212132c78907261d1463082a704ca1b7c64786c90b4e0d2e67c898e859723b40f8420187921eda0b0c1cf02c2034c12481e70ace31c40f4851f0e4608dc37c8ee3056a13dc3918d4682c3180c084873300650426019863102c2066416583af021203ac0f8410998e2079c16580a5075e06640b0840f05c627ac11b8033049218c40f885e511da04c437387e9102e235c10083c306a20d2408485c3128d0cd617e81e48597058401981990f22103c17189eb046e092431886f103ae0cd418082cb034614ec0f3874506ca1b9c40b834918ee18540708f5b0ab21432165c2cb066b0ec41e188e903cd0b2e3f488d70dce205c31d86390c620cd41a88349021203941b2875f0596170c0f342cb8f221d1463082a705960e5c74e433584020c660f3823b896607c2100c7e911ae185454540e3906a038a0b0c161033318243018d8282c304842338ee3046e0b8c13e83b302c20ebc05285bb0e72210c0cc83010e72209c11b83b31d2606c426481f08333029413e823703ce31c4088881d03a90586171827d02423b8c1b38467046e103c4f580d303d209243948161034631c47fc86390c76066477185c705c506661718ee306ce0ecc040875f0fd21f7c41a801b16160cd20b0c1f10402074c171827d02423b8c1b38467046e0ecc20789eb006609240b08c7103861fa467b8819106a25141a4823b033218e4071420182423b8c37882b105c609f41b389eb046e075c180858282431be437740e386960d2407280e3063103ae2f288fe81a71bdc355403383e200cc0f380eb03ae3fe44b68602806703ac0198ff680bf34c45de403381d61594075820105c6034c15884070492017c01940cb891a143423b80ca80671d1c0f4828d066e07b4090863510a620647038c5f0d6618c428a8529014a00cc30f8d8504f918d638e88ae8403034c10045eb95ba07922b2c6031ff1142601080c481ff235c38e87e881a703ac0eb874703e20cdc37c8ee30bd6017c14682491ff229f411b871d0fd2034a02ac2a901fe0152161cb7f0519098e79d823682d71a4c2be406f840a3b0a022c2630089017e0b581e700be0794037827d01d6) (q (ReplayFast.packedGroup 6 0x2941b2882511923b8c05a8535046d084e57e87390e5a0b8c1b283d10855083e3a786791af607c208fc2371dc60bf40f2846702fe1bc4052803b046a31c40f382b5005a18c422a81d30262083c1098365104a23244618be715c6088c32e8e511ffe047c17183c308f6392c2ac87b902ba2b7c04e81b505cd088e01d86f103ce18c4052821306ca20944618ae304a604f411b8ee305fa0794233823518e209243398bd108fe156427780c48427119c11b802d1dc600ec0f38c71046a1bc4052820f0c62084c72882490446235457e83330d5a3f2c15f42239b2e0b8c45d86ac8427119c11b8ee3005a00ec0f38c71046a1bc405a80a5041e18c492d822111aa084c54581010d5a0b8a110c2371dc60bf40f2846702fe2bf439c8c3d05c6145407686ad12c23f2c0f44213820604c433f87bb0426235457e87390c9230f4171877f0a461ab2109c21307861d2c17192490915084e3a88ce50ab214f4077850c841f04c431883b109d60b8c39c8373208223549418eef1c9609240258e510fca040c44b403b8de2119c016839708aa0bdc01d82a90cce1dec21d403b88ce00b41cb82371dc60bf40f2863108aa0bdc01d828d014a068c28c80b5046e3b8c15a81d186023e5a01dc17f0efa10cc20b829d131e200c8a085b508fe12c2016c03b0059017e1518253234500ee06281f10d4638ca016c03b046e115423382f703ce31c40e882351dc60ad417e81e5018a0084300802d03d2083c32d82490e3a017a107c5870c6202d405282310a523d944618ae3014239440bc820f0ea216041d882e3072210ba107c587088907ee2b3851f184907461468467046e3b8c17e81e502fe016c22a82f70a123c8c27480c4820f0e94083403b8c6208dc22a846705ee0aa42fe86650ce2199c0e8803b1dc60a3417e82d103c900ee63881e708aa119c1548237016a0bdc77180a505fa07940bc803b03f607f61d883c308563ffc17141fb8b0e11143a8928311aa0d94163837315fa15541718c3d03d203d428a896083a31dec5b180c480c31dec1548f1f191e01820ccc13b02c711842b7850a829b117c285414b8f220e8c1d28393162638c42558dff1e1e344c27940dd81ba30bc2d9412188c2189a02ec607055201742518c2903a103ae3c48c610b71035607a80028143092411a80a5088a3092034c601004200b202cc56701a90046008819880a314ec285402981fa1432008c1f10c6200cc028800100d20ebc2f28011024215f413e80a501d60164050868f03ce19e402d85bb1fee113c01441218d26051c7d3898f094a353c36c401180d20ebc0b58069075e15f403480010d1e079c33c8631075e17942e7805b19ce1be477180a504fa0044014c2e30e72235419b8c1a802301a41d786f703d203ac052801119aa00a428540eb80d20ebc2f280a50002014437b81e90df20ea402981e702d601641f18bcb11d603ec014c51f005101a6008863100661e143a280510452000412480690732093c1d3824b05c61bc477181d701c60ac417d87090be207ec0fe831b0049038e13e890710320cdc0e1406980660584318801100661e1402880690db61b7c34985d11a4216d40ad8be080d318c401980010f0a00443a2806900a2038c14f898f01d6056c0ac8b3081d716d40a5814d1661038e318803300021e1406791da80d3017425286910db61b5412585f1055500460198631002201a43c2866103e1035638e83b90d5e1d5a034c011075e07c4348857c80230044028803303e201a411488030d1e0ebc0e48fcc80d309240198051000209f4008855900d21c8c0f885970b32145431881e7066e00a4630812105c60ee431088d50eae19e436a80cf8bde0312014c2490e46000413e8029014901a628a81a30a7604ec0f3833700d10046019801103ce01441f5867d01a9020e020803d09e9004607180110de2029405a85bb03d21454000827d0066092401485390276020c7578ff681070144000827d0dfe092405a80a5005201a42b688c91186215c04182e3038611ba041c4151c1603ec4c78257041e1edc22789471e2e3b8c04084c080d302943a38faf05c6105470580fb131e083c14d844f06ca0f7c33c81f103920a02014c6ff0ace01a41c08947183e09ac01440698ace058a008c0e303d21454000827d00a200cc12483af03ae08a429d8c610c7218ec0f383370e46159c075812105c60ee431082b711aa1d5c30a86810d2a21b44388857102e00441a68069019d00461b583130f061eec3e684c10022020a090c051082a0e641ad8213041e0ba2075c7231a85038e111803281ab1de43b34001800207a4019822300661e4400081e901c63bb4062400181c600cc3c88051096a000406a80eb0b6a129454e842f062e0882075c0010c6200cc3c880d50e8a0ebc0bb82ca81ab0004071803301aa03ac2d3825502ee1a4c0f840eb8066035463082a700a200043c8843102422a7206ac515000212d4019879100a218c405a83af014a07c406a85e501d623b454e81e702ee10c421782a705ee0c5c186813b03ca3b8c198856717262b7442982e3106e3b4427d413b8a7214f40214001896a038c01987910c620004252822502760d5c2da83af231a104421183a3165e11748868491090d0896000812183e2035601984a50f2218c434880d50daa17941d74001800207a409083a10449) (ReplayFast.packedGroup 6 0x1bdc0f48077184a2f4429488d5051a2bf40bf84e908820ccc79180431ffe0f4c1104069810e1454034855901a611540628467088a159c5b590610a19021e02080a5046a0cec05a8ee3046e021c11581d6810f01a406280d308aa119c17b807783e2024c22240698082029411a80d308aa0314010823708ce0bdc034817f09d22dac791815702b201dc28a91410b62129c04c81d703e219042fb81df23c2010c063822103d2235428f8581010e0b8a04cc0c501a6115423382f7013101de06280d300d2115417b84670082029411a80770c82075c04cc09303e101de020833b046e3b8c15a805e80d3010405282350676034c22a80c5004208dc77182b5005a119c17b828d00ee139403481d703e219042fb80ab016e017c28a85190242143409c898e80ef0a3402080a5046a0cec05a8ee301a602e411b846707f607a40f685290b5212f470382c717ee1cbc5a782288083034c22a80c5046e00b423382f704460a3402083a3013201dc3a2877103ce31c437981e902f211140f6819b03e2088c01085f70bae05cc0a983410005066e17b851717b607c428185d711ae05cc42b812e82f3119c0168041074601dc3a2877118e2079c22a80d3018a088c11a844501fd01de379804108ce1154069802d018a08dc77182b505ee05e403b81e682f30e8c11181a30ee214440bc812b085e338c59a83d509a602741718301088a1c9c6ea407783d2119c020845501a600b4062822305ee0cec0fe846708aa01042a3804305460cec1d180d3005a0314111823505ee111407f819b00ee07c2107cd1f041d01de01085f7015604848dc898f00ee309a0fec515051a14440bc812b19c62cd4269809d17b639ca04cc7291b05010637880d3018a11540f88467005a088c22285f701321dc463881e700820a340108235046e0bdc7a9842901fe1bcc0fe81e903da145c5ed812f1576140a07fc2371dc60ad412480ff17a107f602082bf08be0b2a04cc45501a60314010809908fa120416840998de6119c01687450726010401f845501a60314164809908ea07c40eb81e905c6119c22a80d3005a088c01082371dc60ad417b85f7060207b4165801113d638fc45787a9110207f425f42c98592115406980c500420b460f885f708a50b26379804103e2119c22a80d3005a03141118f810e8a0e4c01082f70bee0b24165cd170c5a377c0ff42c983d2034c22a80c508ce00b4111844506021d141c982e3051a092416481a30a2e1092164c4450b55088e3c482231c6235cc25383a2841f085c87884eb0a0e3fea0a9c15501de054c28591e1041d0afe1c9829f84ae004c34d803b89d600ea14ec46109d50a6e0528ee305c60dcc0d1833315c2252c146428191f2263c2b9850a84f311842a9819884af004c7b4862708c2117c275898f1ffe122a12ac67f0f7509464ed8cc70f75093e127858f163a21e443b867f15fa2b8c3248c3d198e138a127c2750a5e3832114c9db198e391a090c69b0241089610786268167008427491e91e45024e0bf84e901650176049805b00b9088e3c491a30e8a0a8c63042138c4e2414107c45f0085067e5b58f2302b2055c27380430bda077c8f040358f1214ec3a2402d81a6115423382f7005a00d4154819f018907f616485c4820f0aa45898787020d067e01086071ea6094410140d3846e0cd47714035806a031202fc0a5016a3e5a01ac0350346034c1248723005a19bc17b846708aa017c14682371dc60ad418084450fd222bc426887b10a621840cf815f0de607a40f685170b19067e0d186a1025f145c26a84d1097a02741bb40d388ce00d4097877101a504be17b846708aa00b401a805f02070a340d182371dc60ad411a81d7016a029454888c3060222ba069c35503e1017e010817f0efa13a402f80472412037201ac455004200b423382f7006a13a402380d303e1011e0bf87890e82037201ac46708aa08dc01681e718e2011c11a81030e3a1c8438f824905c62a4c01a811f82f2151c043410388aa11141468c7103ce08dc77182b508ce213443088d517a22c8412482dd1526321406381e8808f0a340108ee3056a18c417b80b5014a19bc0f885f7088a474c0f484e5109a23543a68b53164219e417183b11a3a011c10182a30cee11fc241845881a700840bf84e916d63c8c8f4815901a604f48f0920881a717dc2d985b103be129c8f08676810f03d463a8087025d02ce0108ce30166067c306403b8d5a263a016c02d046e115423382f71dc60ad417e81e50076079c63880d3055219943388667016a02940bc81fd03ca18c408184eb05c6380c026410382f20aa4318842b08360d94074c4452505034e01d8c7103ce08dc77182fd03ca00b4318845508ce0bdc11a86f1023e08c4069817302f2263c728829d049203a44618ae3020503a605280b50e5a0ccc1b284eb0859034e378803b023e08c405280b51dc600b4318846705ee03a446a8afd0e721cb4171836501a503a6378803b023e08c414680a5016a08d463881e7046e3b8c016846705ee331c074842f0dc20f0c17183911ca20924081c44517a103a631883b109d63bbc3a8874f05c609242ae867f0096410472887e5020603a208fc6f1014a00ec05a8c7103ce08dc77182fd03ca00b4318845508ce0bdc0bf811f131e0a7410988d5044610ac1d8820e844700ec37881e70c62))) (q (ReplayFast.packedGroup 6 0x398c683414fa04e298a087c10f0a762c4c3a180f504ee0b442864097801e079c1b880970de208dc37a8ee3056a07c4060c1d70dea3b8c32a827d0f0a1a1c094862905c60b24102856b06ce0d242ef85f1106a3c0c15840978de207c40eb81e704920dc437981e904fa31c40b4840f05c61c7411b884d115e1b9c3f588271032205c40780970dea3b8c0168367175200dc6d889070b820d24585820901821f8a04bc40f05c61c742b380cf029e1a04344820719da025c29080e5086d05a60f3823706e209f4638800f0dea00b437a8ee3056a075c124871d002204e442688271bf206c42ea86790d263d6c2b3810e82531a1c32a87850026241463087451ffa12ac5cd811d8be204a2087c53b021303ec2b9850c801f1bc40f38337018a003c164827d05c6042460d88d7021e11b449f81f08213003c1648337018a19e40f8810911ae0cdc132810f881e1fa2084c1f10cf2031408481b70d69042611a867f04fa0a8c3db87ed05c60ee433c81d70592161c14f823702d2042442086b70816043c08e816e853f07c406282658eba11b2084c2350cfe09f415187b705c6343c379810903d105a620788ae821308dc17183b905920424440885310820a7c267801a8213103c16488ae80a346ec205400f801e07c200fc33104c9003e19b81690dea0b1c46b8ee30de607a40eb801f018a161c028871f02120cdc142800e85bb09f4144c8b1046d0a1613e830706720be417481e4801f23743d588d915d2235c5a08be703d208d413e828507820eec007823703ca05e4158828f11a2043c176428584fa08d446c8ae911ba1eac14485670e3e235c5f388d503d20a1416e833085130efc144810f0d760bb632281e085bb09f43da88830ff6065415881b502f200dc11b428591b22ba446b88571caa115c14242c7803e040402881f083c315a416e41698de607a40eb8235067a0cdc00f80c50b0e19e433f81f100a21c7c0f088d70dea3b8c0db81690213042422341b786720be43ae82b082d307a446b8ee311ba1eac5a08be70ffe221411a81f10cfe19e413e816907820eec00782370eba0ac414781951b4e043c66e81910fea06da0b4cee311b22ba446a884b11ae207442b85670e3e08d40f881e904fa0b1c441837b08ae02040ca833102d20ba60bc82b0858f1c7c33f82550f6e1f84163851d0a02039c26041e18ace1c7c0f881d7046a09f42a08ce516861ed43db83b106e21fec3d786f50eba3b8c22382b1051e065418288830ffa078466e801d036202e436742d18ade263a00fc6f50de603140f8833704fa09240f3823503d2015c0eb8ee30e3a37ec158810911ae3bbc00f837102f20cc2084c8570fd20ad411b81791cba079200fc2b103ce1c7411a827d1dde106447883b106e21edc63d8b3102f21ebc17b809d03ca007c08442c7909e0b1a028c53b00a20b442b9856f0d8608944c7839b01ea09da168c69d0d360b44173c573131d0a16142883f0c8a0b761e286be80a314ec16886c300a10b4634e869b0597263c07d850c85931c8457742c78826126c41f86c0854715b42cf8d0f15dd0a7e08b84a8844b2a4c11240518a76014422f8ffd008600a407a8c74817b02f434142659cde0792120c679028d08b639380e51a0908860f28295044101ae03580c484570ed4604422182f203120dcc0110b7905964808699037606e42e9412f82ca164c2c8851b0efe04ba0fec71d0215077e07a835c833f117c00180b3816603ec116419b866e159c4b2417986361212096c12d03e10586223857f03e1056617f827c82a705fc270880a829705147a54149838e0bc2097c55f0f7504ae391812a82371c8c30980110fce22542f940cf846e1d1c63882e3081e3e8a02cc1f1019e058408d82e318c219b429d85150f0a1b7c36a82a70cf209f43a3833700b1046e0f88c610cda153c3c2871d0e8e184c0088ffd0de21bd40eb8ee3023631c411b82b50fd2224c097867902721b5c13282928273177c2f88353056104be38e812b8c26004430b411b98c219b43c2854f1ffa07c406285ef095a144c36f8241089d040e309823503ce015c5de8db311ae0b8c44287e91cda0ad415884df046d03fe230850a81630f3c0e382ed05ea0c5c05840f7894a343456b821f02360e442478e170b6903766868ad7007e118a069c51f1f2d02de1c6829e8077004c01d40b381ea343407e40878cf2015c12b81f080831ce41e188d508f500b622a8467008200b406980c500ba07c2030c2a90ef6052403085f103e101de0a5841a80d31ce4266404180820bdc233845501a6031403481e700ee021c14681a3014a07a428f80b5046a3b8c05c83fb060211140f680b3013e0b1c3978bf715fa057c430812e8167214c573885715e621e407b4087834600840bf84e90efa338c06e8f23025613d42bb84a709fd01de03481e7018a034c22a84670dee01dc3be85ec80ef01a40f38041020501a602080a5016a031411b8ee3056a034c22a846705ee0cec034805700ee07c404381e901320a346988ba28133139406385f7004205fc0cf408781a61154062804100ee07c42fb8069002209240528235067602d401082371dc60ad423382f703f6474c07f87e91f2e0a342ac88c90a2a05fc27480b30b660ccc79181df0d5901de03480110492010405282350676034c22a80c50042119c17b84cb0c02) (q (ReplayFast.packedGroup 6 0x18ac765877103461a6470e85fb22b2263a002c00d0ee20c54002416f801a0c5460a81c105e50596006862b1d9612cc3b886991382183c70e85f7131e0594684402f8b16163421a802f1c8d01ce2fb8072829b2a742d6412f801a0f3c762412b862e04a67598abd0471047e0e08721177d03fe0068393079e231c076cc9701f9035654982bf001903060068393023d00f600683930079029e38f8517198e09443f080a680df1c74777867b076201bc56a406b836a15ea01ec0ed00d61f6c04e8cd51a6600f43618224813b03fc165403d801a0e4c01e80f501aa0304230809c80d703b4006873715262ccc03580d508c2263a076c00d0a8e15145498043042e083a023c047001903ae00680e70d36128436180ea81cf00343c484eb199e3b1463080e6808f0084111832d008d024e1968092812f00343c48393079e10747628745062a196404b40e780d60d62057c71f05b60fec2b385e119ca09ac1d8883d172a012204bc82b152500de01b800c80d700341c983d30e8a0d740768a92806f15cc04b850d134a03bc549400d8de20032019c47508c5007628b803306ce0adc01b801c8067182c116883110ed00761158d1b116600740974031a332186200ec85708e1006e39182b51aa90036379801b03da07c4006827d0dea3b8c00e802d05f20c1c11082b0803b00340d1801b051a1bcc0f485170dea3b8c00e876d18461564018882710f2162c24b8033052a01aa019c00d0346002c12487230b0a0ec4347801b0066075c37a8ee3046e0ad418082df0272176a00ec1a3051a07a428b81d704fa00c43fe884310f202bc222852b1d22007406281e502f2111a00ec28d046a145c13e860b088a3a4475e858d018a079424c818d02f20ac40ca81e30322077400e87b704ce1ec41bc877e815f08d40d181e903ae09f41468517046e0ad401b860b0602111475e849918be214c42e88371046039c3af87df17c61c9c27c403781020dec6ee4031834600dc146401b801a006c01881f0803700340968249015e07c437a802d0de607a413e800d1dc6068c2d082e306ce1c8c11b82b50602006c2e384cf096e0b4a057c0af03e1039e0cb8379128902be37a802d001a068c37981e904fa3b8c30285a107620b8c1b382e304921c8c11b82b503ae0c0442688af0fce19a42e3882710a6206444a80811caa3114095819704d200aa04eccd5034900de5738b9e806312ec30286a307d50036379800d006e027437a827d03da07a419b81e70e3e3b8c14686b300620b8c57d8a8e8063145c5f285170e3e15742a0826b0ea22b1c42188790b1a162c0d68401086a00c472a885303d60ffc234409d813a00dc00680af03e2039c1718337029902be37981e903ce09f404e861318e20dc411b86f51dc600b415a8265015e0b8c390836708f606bc46b88d511ba207441987ab1b5e3bdc12c8c76815f00dc04e8129013a00dc32a80b3015e05bc8578b0c82df3ff41ae40af81663ff405780c0829b24cc37a807c81cf02cc07381298a8a067a073ccf51ffa0d741b083e3042e263c02184610a8e0352060c0970a1a151c02140a795ce030204ec6f103e21bcc00681ed066e0994124800d0066079c38e81d70de607a4006828d04fa00dc37a8ee301ce22c4094886111aa1784642874d114e09ac33c83b1009602743e980b9014d04a638e81b681cf3b8c0f3871d04fa0dc411b802d056a2134457884311aa214c40c8ef71a761b32060c84b097a039c27d409d990a02741778147059d00de01b81f0812f15140a640378de200340f3827d051a05bc46b8b41040e025c139812917f61bcc0f681e910ae1c7c39082e3190a027414288dd0f561bd4771802d046e2f9c01b80fb0182099c1b284bf18ea2a52060c00d04ca09f414682350de607a40b788db10fa07b404b81e7040e1c7c39082e304e604a446b828506e2207446e87ab0dea3b8c372802d1dee03045fd81310f6d081e132816f11aa212c37981e9001a0a34696826502de235437a827d012e079c19b82071dc608241428a7905c50a165fd869b01f61054142420985123b8a103c6f5040e09940b788d71dc6075c11a820903cd05be04b816f04fa003413981e704ca1d4c5bc83b105c60cdc3a6871f02521a7434d898f01f60a161ae83631ffa18942a2800284cb0034222416f83ae003433c86f5040e11140b788d7001a079c139809702523b8c11a82098ffe07c413e82dd0bba06c42ad82fa840f3b8c0f881df850a03120b7c00d03ce09cc04b867902523b8c222816e82531c7c39082e30d8604a20b7c097046a00340f3867f0cf21bcc13e8b4302de0ec41dc83c10e920b8c0ef828d03d2145c0f68e9117b61f420efc6c3044a0e6c0ef416f83ce0cdc3a8416984521632094c2250a8e0e6c07a80d522ea1d12071c5df164a111a060ce830ebe149c727409783ce092438e80570022460c11a8249001a0a345de81e6801f31c41b88c2a801b003c0f3800d03e21bd477186f104fa04a417183b9056e0302006c1f1001a0b8c00782490de2075c37a8ee3012e409c07182b0801b07c400786f51dc61ca47fc81e704921c7402c8011012e1e14813816f05621d147fe800d0bbe05a20dbcb1515ce21345d085c482df1d0c33686f51dc61ca47fc82490e3a004481382b102d2177c5e585d318c61a442274169832a16fc440888f018a) (ReplayFast.packedGroup 6 0x2b4045898e817b001c5798ae30ace04042f080bc825b17c431881cf0d0e3efa091c7910bde04642568e2f0a99047e4bf813f12a100f6252817d007902f613580bc82371a1c25685ef0e6a18a208cc5ef09ba131488f80230d2606f464382a1131d043e25685ef0da9035e0f680d6820f001400380a503d20a34294844503da03540b440ff800e030445740ef91ee108206dc00701b503ae0cb8de681cf001405284df04860ac2072c36f03d207b413e80d7800a001c0f3828d014a111419b818881ab0014052828d0a52111473c40c98d0e095a060c005056e0df205ac53109b1020600383850a6602041e640af8706065c42440a780b20312042c005046e079c04280a4812f38b4158408586e2035c13e4077800e2f8a02cc7790d1e002c2f784e9095a09c436e86d5100609345b685ae809300c4158403d8722064201bc7910d0e17bc2568c871736116c1508043027605f462b82e105cd00d6002820a80631e441548315035a127a006c0fb0766382c09d4007816a001637a86f103e200c401b81e5006a0014006803d0ee212cc7658301062e0f6c18f8173000d00f619b8030806f1a840188ee3000a0ac40eb8195006a111c5be8011006e00c4771800505620c24371828d1312068c19b4037806204b419b4035806207c419b8031001a0c041ed858480631bc437a86f3006200dc01a803d05c6039c0248c610e82085c68f4049801a0e4c0028789012e1d14549866302fa34a40f88245009213a4075404981ce1a6c006878907261d14549817d000a198c0f78d28807b00d40188037025a079c7718005009100de01a81d71dc600340188319046a001415883ed049100d60068123001a00c43c4800505623b8c0f481d700b214ec01b81f1007a00b4184803503ca0e8c3a1817f0956444c042403d806200f4171853b000a0ac412480770019016612481e91dc600141588031001a02bc0f38059014e0c2412d40af806208ec00640a784921c8c00880050562003401881f100b201dc171861f04fe029c11b81390ba5029e00683930f122c4c0be8cf904fe0f3c463812f08ba05540588ccc80ef065415b81c310322fbc12d40358a7600343c4803504fe2c4c0be82e1153a10c422e82a105cd0186275898f02ee10ba02ec0470b7e46b403740318dea1bcc0f686f1000a00c402e806102f207c2030c1a303ae3b8c0188237056a0014158801104921c8c6e48353046a177c5a381f080bb075c0f48ee3051a00141588031046e00340f3805d02460cbc10881e500c2030406a81f080c30ad4053405d83ce3b8c0188237000a01740f382490e3a0ac40eb82b51b9208d202ec031046e3b8c0eb824903e21c7400882b502720182018c6f50de2003401887871dc6075c02e81e707b6054202ec05d0062003409182490e3a0a343c3807705c6231c37980e103d2046428b8317167a0794490886c80ef01741468031001a048c124871d05b60adc53c8e3f10c2203c37981e90236145c0c68c850d022cf407288ac80c33284113405d80620034091806100ba0b8a030c00d0f0e0e4c1e788c7023203d407d83171626060c30f8431054e127202ec00d0062001415881950246092400081c3178100c637880050562003422381d700621dc460a86f51dc6065402e8011049216fc44083db0ec6124c18f80a9038605540c582e280bb003460a877107b61d8c24981a3051a00141588f730de617240f4860f03ca145c1718309056e2bb2018c6f51dc6079c0eb828d000a0ac411a803120e60922018c005065e03fc0f3871f001a231c0708ee3051a07c437981ed03d2145c5ed8b3d109623540574005801a0014180833703e212cc0b740058de20014006805d09e200c450e84b314250176002803100ba01dc077800d03ce1114124859d0de61c8c0f680c9020e0182077c00b120501de01881f880bb00c4002800d05520c540a7800d0f0e11441ed8ca5063d00f60068393021e00d201bc57301dd00c63a3800d000a1e1c09181d704921c7437981e9006e08dc01886f51dc60ad43f587a91cba07940bf8077013500c60f8823703d20014006812304921e1c146844503da00c433c87d7020e1bd40f28ee3175a0e22018c44503e20014006812304921c7400080cf0dea00c4083805d095d00de002800d062a1a340f840058de200140f84031846e3b8c0168030803705941244005806e006c006800503ce137c1718721088a00f437a8d2b1dc500f646a811e803700dc0eb80c5007a0924379801a82cb2ef4023c8d511221ef200dc237088a0a3400681e903da011c0f381a30dea006c771404783d20a3411a87470e3a358408180a31dc600640f2403d8de600dc0b281e7018a08dc222828d001a07a40f6804711c2079400c8ee3056a029c01e893705c5029e38f8d54808f07b40f48445051a08d44308b4111ae2d4c17180a7007900de01b8045927e031201bc037018a13a40234037846e1bd4016800d0966079c77180c5006e004412480570de600c638e81e5056a07a4198807f109a1b9c1c5803110c2208c0a583c3059a08bc022403783ca1bd47718237056a00b400684b303ce1bcc0f4833100fe175c02d80e705c623d41e188271cca2b9c2b38595006d04660068393023106b60bb83d908650646275843081df00340bb853b0a1a13cc0778b12831b145c6c04179801a)))) (q (q (ReplayFast.packedGroup 6 0x21244408365111e077410280c701370f3c1ad404d80f21e44771803501360aa42f8894d0fae0794656823703121aa47ff824707623aec4c340499dc6029415b8151009900f60f380791dc600d401e81f10092030404640c7851208da060c0a503ae08d406082b1032a0cf42b386410b7e2204571883719ca09ac08540c1814a075c11a8641015e0fec0e984df046e0ad402f85230a4a1dfc3fb809911ae23645f38ae903890266080820704a9023629b810902c62fec4c784eb1ef5012605281d71dc6079c01e823505c60adc0a883f0807b01e401a879103e202342b38099004e0b8c01e80418232031201ec6870f220aa42f887d70dba00f466840279dc602941b98041250608dc013804881330294318812d02460312046c0791dc6075c0528035006e0234171873906e6209c04c8849031e065415885f1129a01560d8805481331a1c0eb80a50c6204b431482b1040a24240138819106245e2046c53702c901e614680a50036068c28c80790132023404ec00b03e21a64071830081330a34052801b034614640eb8099011b023415f4099814a068c28c800b044e08d203cc1d7003601e411a80a5051a025e0d18095952202364618087906e025203cc28d014a006c0d185191dc6002c00880c10489006e19b81d7003601e40f8827d03ce029477182350842230c5718295088a07dc0f782370cf20bec2ee4079866e006c0d680a506de09f41468ee3006a07c403c81d703ce006c0d681f1014a09f4771844503ee343c0f7823705c619e40468213119222140a3809680f3235457e8739059205c40e682e3049218c428c8079010d02363188011010e24cc2f780c8810f1a1c0098627011a1c3c08e401b83ce0a3477181d7014a111419b801b013208d40f884470c8202ac17184df046e0ad404381030491021e0f880a503ae08d43208337088a079c1468251018e021c46a8afd02e230f41b28515013a33540d28bfb08c22b5c16a4087836e07bc12e83b1010d031e05281d7046a190428c805e810f19e462580870c46328c16a40ab814a0dcc02092830cae08da04cc337088a079c1468ee303ae029401a81f105da0b8c06381550492026446b88d5110a2bf405582c88133006c0f8833703ce111466c81ee8037079c1468ee303ae026411a81f10262006c05282350c820cdc22283fb03ce0a3407688c91196230c0758ae915c609ac07382370486081c3db8811056a190414b86c11a3614bc12240e781ce08d2076c0a5046a19041fd82190a5a09d40b88cb50ebe1dfc1b287f50386235c46c888517ce2ba40768237056a36840e2c813038a1aec3fc8290838b19fc12a81b507960b7a076c3cf01da40a20e1c0a5046a190465a817106ca086429682750efe093c12e823702df03f48144131866e11140f38ee3014a0b8c19787390082235411b864303dd026619b844503ce0a3477181d7014a00d40f882ed05c6031c0aa824901322324461888519860ac44a68237056a082a04cc1d71dc6029401a80c702aa0924164813111ae235444280991e6504c605281d70a5a3b8c01a80c702aa092432782750ebe32d4164836503de082439f8237026240a405880fc82ab0ba44618ae3036e0ec40e28154818f1acc0eb80a50c6e031c28c81c31096203c46a88cd04d607bc13a816f11350bb60f38ee3014a010403e894d046d0ba661e8cb50a2a059216ec2070f6d09460df869d07a2087475c42018f920802104c2090e7e080610081ea836308dc0d8857a800f001c4ed40d3800e034a114c0070451093e0038250819f001c0674083800e093a002c0050105028600280a080bf001402f41d1800e0742161c0070585040e00381028537001414d42d3800e17d2168c0070bf102fe00280be812b001404a4053800a014a0a0c005028103e600280f88367001c0d942cd800a490a165c0071a810b26002843e858f001c48842c1800e2fda15fc0070ae10a5e00382968573001c1c542ab800e1782151c0070bfd0a7e003859e853b001c20c416d800e05b214ac0071cd10a260038352850b001c5e3427f800e16a2139c00507dd09c600283de84d7001c135426d800e155a134c0070799099e0038ac084cb00141d7425d800e492212dc00723a50966002908680db001c0364253800e4322126c005089109160038f968217001c0854231800e39f2117c0071d59089e0038f2e844b001c12e4223800e3b920a1c0070285088600386488433001c6774213800e2a1a108c0051c71083e0038d308417001c4574209800e331a103c00718d107e60038b2083ef001c5a141ef800e1d320f5c0070e9d078e00282b883bb001c30e41c3800e13da0dbc0070ea106be0028230835b001410c40a5800a02920cfc00503ed06460028a2c831b001c27e418b800e0d220c4c0050ce9060e002867682f3001c3954177800e18620b8c0070e5905be326817082d3001c0e7917082cb02cc0aa829d000505560aa80b31ffe0d720aac53f033d026e3c8809b02a63ffa08cc4dd0bde12b408c81230a9a094c12686dd0d2605dc23941519192053e00387e88243048434f40f18212175a046c6d50e1e189a03cc6870a26084c0788f690a86143404680a900f104e629b812f8212127a064c62908b61b5c13682aa818f18c406481ce8157171404cc0070581022e01a832d018e2dac01080990156) (q (ReplayFast.packedGroup 6 0xcbc17181d30e72209c46a80311c961ed43fd8f3b00d608da020c00103ce029404680410492015c0b4826e808302340528001046a009c1de801b03ce07c477180c5127e08dc0eb85df0116079402082e3056a190402f85250a460264107810081330ad405286790d6e083c2b38641036e02641d8877f189608641c18197040a08fc467408d814a000411a8027077a00d400d81e703e23b8c062893f046e075c2ef808b03ca010417182b5011a09243de814f1125030e29c865d08be09e414040a184ee0122041c0a50a3e079c0f7827111aa0d94425902901c20632019c7b50f762054025829111962ba40f0401b866e07c400d8001035e0a340f382351dc602941fd80c303d214a4041832f0142031c5d18033046e0ad4127808100962fd408340c796220292019c3cf014a14a400082351dc619e46258659006607945c98b3909b500ce18b8eb319d600cc32e8c4c81070a3405280c303d214a40f8801b0002079c11a8ee307f611140f68067046e0ad406a82c30102083c1e483cb0452020c16083831a35030e37b801a80cf029426f844b05c619e403340c1856e0dcc13440af8efe0952056ccb502f2147c51040919ef6312c036c049042e04ea025c22104da01b43bf40498212058c4c7403980961ee43f887b30266030a018c56d078e11ea000c001005a07c401880a51dc609f434b82f9060e19e4343868f0d260ac417d81e50022079c345833707c63ee41714031807207c4000802d00620ac4024807d8d8e3b8a024c001005a07c401c80310f220bdc060817f006a367408c84e102a6249c06f80d101221a4c4c78043094a0a9c10685b9027a373201cc1f1000200b401c80a504fa0dbc34b8ee3060a0c1c343868f0d260ac417d81e50022079c34583b1066e03a201cc001005a07c477e81e7000207c4016894d05623b8c18481e5051a0bdc2b0833705da04a41714033879e1dd2000c001007225b40f84001866e079c000807d00923b8c0f48237056a159c052851f029e0b2a000c1f1007200cc05780011e760b3c2f28bcb04360f8c5b84001815e00cc0f88039000203142f28f3b095a085410d80ad07c60fcc26140af809200cc0f3807d015e0b8c024807d0336029413e81e907723762057c8d515fa02bc052851f225102be05789ae806700e400081f102d60f6401885e5018e00cc5e584c2818f00e40f880c1009201f419880c9018e0b8a064c3311bda354c12682b70416214a063cee303ca2b740f440c182d6016c282407d800200e40f885e5014a3b8c0f380c70192035c0b5827d03ca15cc460823700fa0302063cee3007207c400080e3018a0294171873910860dcc15b81e70bca12b437b81e901b6145409d885b03ca031c13e827307723bd433c82830465036e37b81e90ae6079c05280db03ca208413e879106a1038e01c816b03e1036e25680a50e72235442181e7018e13a413e83b91a1e40cc2ac889e81af03242f286f702d615cc07d80d70212123429e843d0ce2173c12c8d9902cd035e0ba80fb0ae6016c2f284ad09d205ec2d886710a7204ec70583e301ae0da4232848c81af092c14940c98dee036c064800d87a60032064c7910bca1a4c064817d01ad036e3c8817f0192042429c81ab027503263c885e50d26032406bc6710daa1b5c25589a881931e4429e839105c20d2a063c4ad0f22463426285730a7a04ec349831c80fb194c0598279227e10544c78e0b0276042202ac4391ffe45dc04d80f5224e03f2000c337014a012400080e4809b035c0f44001814a0a3402481e903ce00e40f8804d00fa0b8c0198001125d0136052828d03d214a47718039009a00047b288c917ce015426f8237056a096a02ac2a91dc6029401c85e505c604d4472807f031e079479885cd00a9030607d80ca80671794343893d0ca6095c31381a703ea00cc2e7404d85521a1c5ce85e50d0e0132057c1910e722782026c6530bcd012637b8038807b03f4475403980f200f402481f10ef200e41804049866e00f677180a500f200f402481f10e660b8c39c8827009a158c062404d8e660b8c347827d0ef217c401c82370bb63162024c03d047601e2020c739104e23d201ec1f1004e177c0f38ee303ae0294020827d009200f415881951b3200445e78212809302940f3827d046e0dc415a814f022100f605281d71dc6010413e86b306de00f417180791266012400882130ace230c571824103dd010603c8ee3014a00d4020812d129a08dc15a81d10a2a047c06240418f220102013cee303ae0294013827d009a021611a864101dd013601380a504fa079c77181d703e2013411b8371010a044415888850be206e4052848900c901360f880a503ae3b8c013827d00f2013415882850c62004408d80c4809b01e401380a503ae3b8c0f3827d06de1acc01e82e303e224cc00882490426169446188d5106e01242b38ce504d607f2024c139006900f615b87390772210c46a8ef503d60a6406d891d04be06540cb8478804f0fec0f38ee303ae029401e8011049202bc2d288a511aa009c11a805717a21aec2b682250f6e20441f68296804f3b8c03c81d7014a09242d288d5104e0044024856719ca0404135867903e2009c171804d0562330c44088370215012603c80351dc6075c05282490b4a209c008853703e2012417181090d26013415881951986) (ReplayFast.packedGroup 6 0x3d9493988cb0762225430d835a80bb029429885330efd00fe02e84ad01261e440408d73231a01840028493091e035c685803f018d02de14f87c8814303f4375406d81420d741ad80f5232101ae7bd80f88007000c04b806c8093017405b8049194604ec03584ea81af03dc06e40c9811a06ec8d8405d87a20874064400180ba0002037c06f000103560b08000816f02dc0004007800e08f2068c999000103267618000818f06a400040c393860002060c5510001006600c80008167061400040b1a36a0002056c007070d02ae82780008153405c00040a19e2e000204fc00705750276186800081372a34000409985b2000204bc3950001024e1c68000811f0e74000408d833a0002045c321000102261878000810b0c440004083864e0002040c3230001000e09d8003000101fe318811b039d01b6059827700da0d82001c0b3000501f65d3856711aa07da001c0030092117c4ac407980020c8c1c681a315ee0f5476188390cb20b64215808f02e61bb2039c19900d71a6c23088de80d30dd472582dc80cf00043c882a90be2006437d841b09ae0e7c2558cad23f61a4c0ad835680cb00040448fb301b1017e5c082be80b700042f8901720220fd40ab8b50802f000474f803900b6005a02ac0890001012e2ac817a808b0004079879102fe367402185b50a7204ec1cf82a70651010e2b782e680831d7c3e087c9185500f61b482a50d0e18a46ef8c808077101400040398bde1a4c4768c8704220a841538043131e120c2c440358002254409f87ca8067000474f85cb04c217bc15f81cf0a2a02b453e8023037a154447980a90a19005e00b8550805b0edc79b40278df2000200ec007108e044c04f401b88c2125200ac6fb0001001e15e8001800e3b8c00a81f10002077a00ac007014a0dbc01381e70346006c0f48ee3002a08dc15a830105a5006e37b80a5002a08dc003827d1dc6000411a81d70842232415a801a802b009c0f3801d002a07c200ec02d004e079c0d18001046a0294003836f04fa3b8c0f882e3056e1ce4421822b006607a4423851f0102232446180c1103a20c403f822d1e760ac41478d87081a00742c38426803b07a477180a505c61ce443c8843004e079c0d18001046a001c13e81f1033e390c146860303da0072019c6f7005b009c0f381a3000208d4052800704fa3b8c0f881d70c8210844658895005a00cc04e824919b217ca019c0a5000e3b8c0eb827d00020212016c00704fa000411a8ee3014a075c21088c303e20a5417d802703ce240407f4027800208d4052800706de09f477181f10e8e0cdc0138033005a0ac4197828f0dee07a4026803911aa237457e87ab04260c9477a840d0c62180c1d8815f024215cc01a4039800e09f4052836f0e8e00040198027005a1bdc026858703d208d4158828f066e0cbc771829f053a1eec02588c91186233c42b88370f563bd420683b102be00e42b3851f172604140c640398002001c11a8ee3014a09f414e829f0f76012c4658ae91192215c3d088510b0e1d1c0f181f1007207bc2ac80350c061af424b849b0b6e134c2354035806a2fec07d815d20da005a01cc0010cf200d402b4033804e16ec3a38337000208d4003827d1dc6029411b83710342044440e8be703aa0eec421884115fa2b8c10981cd04420a74019403591c63dec09d8048804f1d1c19b8001046a001c13e8ee3014a075c01382d70842177c4618ae3053e0a743dc8adf006a08dc0da8064806b0bec2ec81f08067191c08a802a802b0f940298699002900b679d81f0802b001c0008f7b0281001e0008007005a00cc0f88015172e0ac4156807c802b07c4003802d002a01f402282b0802b0cdc0008007005a07c417b801503e2001c022802c806703140f880350066001c01685e90072357c0294039800200cc01a81f10dee07a414680a524660a6a01ac033000e00b40f8828d00020bdc77181e7066e019c158832f025201f2019c28d000208d405281d7012e0294000823503ae1904003802d03e23b8c0f38337088a00cc03e82b109be02ac1714033818a0cdc01a8007005a07c400082f700e60056094832e800f001c0f884b30029006e180814e802b001c0d18001046a029414685190036092400a81e903da2e1a00dc00703e21a643088078802b1bdc03c4007866e00040f382351dc602940f88041000e017c2b3801b03d200e411b82b5002a00ca01cc1e70ace020c33c86108067083c0f74015856a0b4441388d5028600cc12a4007818a006c0f48007056207c4020800103ce00ec02b8069046a3b8c00a856d007a08dc15a81b3007100f62f483cf025600f40e485a3250100f61e785e9179600f200ac00703e2010400081e70076015c0348249046a3b8c0528bd111aa2bf4662836500aa005411b40558bd20f3c02a809b0d5a069c2d180b1199a173a00dc6f70081001e00d81f1008200040f3803b00ae01a412480a50c0608d477184df046e1bdc00380c480730ad405287bb006705440254007814a0ad40f4808103a616ec2c383fb01260794198807f0146088c1c180150ada001c46b87d917ce060401c4007814a001c1008033111a178a034c00103ce3b8c052832f05c601a4131403b808207c400d805f01863ffc0358279007501ae0618fff0cbe394409d80f50141017e02081f10002079c11a8ee3014a))) (q (ReplayFast.packedGroup 6 0x3d9400388c3119a215c5a08ae310fa12f464282ab0b1a02ec3e8401183e2004477480c48023009c06280a503ce0044006801503d23f2c4618ae3002e08dc00e857504f90076052800d1f9623245a08017046e00640f2856711c1005e0f880a5001a02a400a83b100c607a2008c0c5014a07c40f3800d127e08dc638801106e20074064801503d2007c93981eb0a2a235c0148b410ab2238400b81e4803f07c4002893f03ce31c40088371003a00540f4827d046e075c0e9867f004a2f9c5a08017003e079406687b501462b34172401783e224fc064801503d209f411b85f703ce0084041802f11862334571887d03ee005c2ac84e9005214e409d806d026e47a4831402f814a07c40068f6502f20a3428a80f0804b029400288c911ae08c48c9826d040e02ba00ec005014a07c4001801104fa24fc11b85f703ae0034171840f155a0db47dc8fb11192230c33c844517ce20c455a818b03ca08140108083016218bc55586290156117c02a80d1030500460f880a5127e08dc006801903ca028c0088049002a0a340f48f65193a3212008c1f1127e08dc1718015081e07a4007c14f000a029446488d700d1003600280a50c82009c0eb400b846e075c0d1828d018a0034005801903c9003600280a50006075c320823703460a3428c800b03a2079403c840e801700140528a91193a110a002c2350007009c052801503d2000c28f800504fa003c00e800d00161ccc00882e306da39fa006c0a5003a001413e800d046e000c00a81e900fa079a00ec00f002a07c419880a7014a00540f88331001e0014006800303d2079c1b88063018a259c03f400f814a001413e800d046e00540f480030a3e0a3405f801102f23d5c461808703cd00160f8800f000a079c34783dc800b031405280030ace00740068237002a07a428f800503ca2f6c4704005814a009400784ad03e2000c00e8791001a0c0400a81e90a3e020426280050d7201dc5b6840f0a26024c0304025814a07c42f780030ace00740078791001a08dc00a81e90a3e1a1c4a88c8705620a8401281e511c21a9443082e31096035c0c681cb01c23fcc275809a804b1e440f886870bde2e6c040918d04f6030a00ec00f0f22003400a800303e2134c198808102fe031475185ef231a0164002855903ce00745b688ed021e056c33c842f0126033a00ec01503e20cc4040800f018a12b4269817f1d461ae402c918d0bde019c3c8800d00061a1c01f8b9b07f2030a007c0a5001a0c0400a81e90006147c0f881ed001e01c42078076801f029400a81ed088a0a340068301001e0fec11b81e90006147c35981e700c62f6c159814b0792238443c802e801f0fec0f8863104ca1a1c0078791021e0312007c0a5001a09940058c7103ce075c325864d0c6e00540f480030a3e1acc146855d0596215c0f68033017a0cf4461801c801b03140068003001e029400a81e90a3e2e040bc400f802a0cc401b81ec801b07c401d82648007031401c81e5004a08dc051800d019a068c1b8827d03ce00540f8833103d20a8c19b803503ae17bc01e804105c6000c124800f00b61f24388400f86e208dc0f388c911862f9c57182e50f86003a020c0a5176223d201ec0a5006a12b40f885ef001a18c4132807f000600f2012c0a5002a068c0f3800d04fa00e4198833703ca07a41518035004a0ac418580450082092416d81d70096014402d88c9119e215c3d58117098e0a2c3af405b814a464c1188a510ebd01463e481eb11ae027c0a7404b808a0044006803500720094158827d03ca068c0f38015066207a415181d7077e012c464888510ae171425c87bb03260172025c0a5002a068c0f3800d04fa07a4022824903ae464c52888048083029412481e903ae15e41dc88c91196230c46788570f8e2b8c3d58117098e0102022c1f100773a7c0624025834607c42f8803b0382016c0448025026e04ec0974039818a029400a81a3066e02e401a8587001a075c0f88967056201fc01b8159007209240258045014a017c0f4404582b20ac400a81a30b0e0112025c0a504920dc411b833704fa079c0eb8045057e3ea446484cf0a1d01160528371046e0cdc13e81e90a6214cc02285bd0b8a07640c981db00ba1d7c3f7804b11ae23745f387ab00a20b92025c27d03ce02dc0074045814a0dc413e81e71102222c57187ab001e0a7c145868100ba1eea01cc0a503e2259c27484ad04fa068c0f3800302360b8c668804b1f6100de0f885ef09d202145e5821b02ea019201ac0a50346003413e801503d20a3405f8529057e008e46188cd15c621f400bc0a503d20a3429481e7088a01340f683fd03f1003606280db03ca00540228017046e068c0f381f1006e00d41588023060600e400682e3081e0f0c15c4035808a07c401b80db002a00d44a888bd011e1a4c5b683b281b701140628081095a463426286b90085011606280a5002a07a414685290346005c638823707f6079c02281e520fe11144708b41000d011605281f10bde00540f4828d0a52068c638823707f6079c05c8081003207b413f84bd00f600cc04980990bb2061c4434033846e0b8c207820f16a5005e0f8809d006601144a681490046005c0624033818a029400a81e9051a14a40d181f10066172c46488cd03ca41fc43e8445066e0cfa02dc05b03e1031e05281e90a52) (q (ReplayFast.packedGroup 5 0x2640ff8203012e06fc1574005800a0294004801503d2075c28f82268013068c000c005001202940f3801118e2000400781fb03d1003e37b80050012079c00081d7008e22ea000c027001200140088c7103ce075c000837110e5000600180a5001a0024002800f05c6075c0088c7103ce0fec00a81e900260ac422380b50002064c00b88cb11862254571806e802f00240038003014a075c5c782530a6602b2009c007001a000c004800f05c6024c0f3801118e2015c00a80c7051a0314003809300260234050401383e2001c04580190bee024c0598099008601d40654011804e001c0018009000a0294008827d03ae079c02b801503d20cdc00982b1088e0a3c67080b5045e07cc1df814506fe0e040154013800a00240f8833703ce075c05483b110e50046052800503e2075c00884df0562004c00a81e90a3e099a009c1f1013a004411c81c7012605ba008c2e3001f00540f48003000e00140528009001a079c02b8337068600c477781251192232c0a78895068a05da004c249000f009c0f880071202029400281f10006075c003800f129609f400882b1002e0ec400983e502b20b1c1b283e907ce1a640d1832b039618a41b082cd0011005e00181f1000e003c4a580130d3201aa009c0c5000607c4052800505c6001c3a381d70c82004422382b10c26003c4a5827d155a0db480a88cf0f56013c11b801303ca0c2c016822b0d09004e002800303e21a6400882b1129609f414784e9010a402c07c83b1081224045e6815f05d6015406c400f814a001400381a303ae02541464007818a0014052801503d2001c0f3812703ad001e00280a5000e075c00882b1002a003c13e8017003a0ec400d8159058e0d94009804307ee085c10f813b0051004e0f8869d03e2000c009821d04ee18bc07e845f1566060a00dc1f107c21054021869b0942006a00ec00303e20014052801105620a3c22381d7012219e45fd822f06ca1ab200bc0a5000a0054007827d03d2079c0eb8641051a008c7b2400f83e2001405281e9000e079c0eb864107f6012414685291eca232446188cd066e07b4222885716822b8c43e82ab04d607bc25e858d0f6e136c08687ed02d9001e0628005014a00540f481e703ae003c0938006801f000c00280a5002a0b8c0f381d70c82004422382b104fa078c1dc8aad06da0a3c46588cf058e2ba43d5830b187610240f2849702be0cdc0268fb109d20b12003c01503d20b8c0f38337000e08dc207800e800f0294002800303e20b8c008844703ae1904158828707f60b6c04e800700e62a740a680c1226e05244ad4007800a02940f481d70c820a340f684450a52) (ReplayFast.packedGroup 2 0x4e03140018001000e02940068009000a177c22380d5060200540f4851f01a60afc20788c90016221442b800e8017001c00081f100a612cc005400f814a003400481f1000607a40eb80c50a3e171425c84c1031e0cc403d80830042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476674 : (runProg 6 (evenMask 217) (s2476674,get4 s2476674 0) p2476674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h60 h64 h122 h125 h188
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476674 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z4097,Z1002,Z1002⟩,Z1595,Z2689⟩,⟨⟨Z440,Z3775,Z440,Z440⟩,Z1158,(R u70 Z1949 70),Z2821⟩,⟨⟨(R Z628 u69 69),(R Z3934 u60 60),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1381,(R (R Z2302 u37 37) u41 41),(R u57 Z3012 57)⟩,⟨⟨Z786,Z4028,Z786,Z786⟩,Z1497,(R Z2431 u107 107),Z3302⟩⟩,⟨⟨⟨Z187,Z3569,Z187,Z187⟩,⟨(R Z1051 u69 69),Z4115,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1626,Z2729⟩,⟨⟨(R u43 Z481 43),Z3825,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1198,Z2042,Z2847⟩,⟨⟨(R u70 Z668 70),Z3972,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,Z2336,(R u57 Z3118 57)⟩,⟨⟨Z882,(R Z4045 u60 60),Z882,Z882⟩,Z1520,Z2470,Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4140,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u97 97),Z2764⟩,⟨⟨Z552,Z3868,Z552,Z552⟩,Z1274,(R (R (R Z2142 u34 34) u41 41) u58 58),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z3992 u36 36),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,Z2361,(R u122 Z3201 122)⟩,⟨⟨Z933,Z4062,Z933,Z933⟩,Z1544,(R (R Z2564 u34 34) u49 49),Z3382⟩⟩,⟨⟨⟨Z315,Z3718,Z315,Z315⟩,⟨(R u7 Z1122 7),(R Z4156 u51 51),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1892,Z2787⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,Z1345,Z2262,(R u57 Z2919 57)⟩,⟨⟨Z745,Z4011,Z745,Z745⟩,(R (R Z1479 u89 89) u125 125),(R u43 Z2388 43),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z976,Z4079,Z976,Z976⟩,Z1571,Z2660,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4101,Z1019,Z1019⟩,(R Z1611 u64 64),Z2693⟩,⟨⟨Z450,Z3782,Z450,Z450⟩,Z1172,(R u71 Z1988 71),Z2834⟩,⟨⟨(R u6 Z641 6),Z3946,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,Z2317,(R u122 Z3091 122)⟩,⟨⟨(R u65 Z824 65),Z4032,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,Z2450,Z3306⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3575,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1056 u69 69),Z4119,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1633,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z501,Z3829,Z501,Z501⟩,Z1207,Z2049,Z2854⟩,⟨⟨(R u70 Z676 70),Z3979,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2341,Z3158⟩,⟨⟨Z894,Z4049,Z894,Z894⟩,Z1529,Z2477,Z3337⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3619,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),(R Z4144 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,Z2768⟩,⟨⟨Z559,Z3876,Z559,Z559⟩,Z1283,(R u122 Z2163 122),Z2895⟩,⟨⟨(R u71 Z714 71),Z3999,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1450,Z2366,Z3229⟩,⟨⟨Z942,Z4066,Z942,Z942⟩,Z1552,(R u122 Z2581 122),Z3388⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3733,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4160,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1905,Z2792⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3908,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1353,Z2267,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1483,(R u43 Z2395 43),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z982,(R Z4084 u51 51),Z982,Z982⟩,Z1576,Z2676,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1034,(R Z4106 u36 36),Z1034,Z1034⟩,Z1616,Z2699⟩,⟨⟨Z460,Z3803,Z460,Z460⟩,Z1184,(R u71 Z2000 71),Z2838⟩,⟨⟨(R u6 Z648 6),Z3954,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,(R (R Z2327 u105 105) u125 125),Z3096⟩,⟨⟨Z856,(R Z4036 u36 36),Z856,Z856⟩,Z1510,(R Z2460 u64 64),Z3310⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3589,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1067 6),Z4132,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1637,Z2753⟩,⟨⟨(R Z522 u107 107),Z3835,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1214,Z2060,Z2858⟩,⟨⟨Z686,Z3983,Z686,Z686⟩,Z1420,Z2346,(R Z3182 u64 64)⟩,⟨⟨Z898,Z4054,Z898,Z898⟩,Z1534,Z2483,Z3352⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3696,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4148,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1847 u99 99),Z2779⟩,⟨⟨Z564,Z3880,Z564,Z564⟩,(R Z1294 u58 58),(R u43 (R Z2193 u41 41) 43),Z2903⟩,⟨⟨(R u71 Z723 71),(R Z4003 u51 51),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1454,Z2371,(R Z3234 u64 64)⟩,⟨⟨Z950,(R Z4071 u51 51),Z950,Z950⟩,Z1562,Z2627,Z3425⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3741,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z4164,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1926 u34 34) u37 37),Z2801⟩,⟨⟨Z612,(R Z3916 u36 36),Z612,Z612⟩,(R (R Z1372 u89 89) u123 123),(R Z2272 u107 107),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z763,Z4019,Z763,Z763⟩,Z1487,Z2411,Z3294⟩,⟨⟨Z990,Z4088,Z990,Z990⟩,Z1582,Z2680,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R (R Z4110 u36 36) u60 60),Z1041,Z1041⟩,Z1620,(R Z2722 u49 49)⟩,⟨⟨Z472,Z3817,Z472,Z472⟩,Z1191,Z2025,Z2843⟩,⟨⟨Z656,Z3964,Z656,Z656⟩,Z1408,Z2332,(R u57 Z3111 57)⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4041,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1516,Z2464,Z3314⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3602,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1074 6),Z4136,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2759⟩,⟨⟨Z527,Z3841,Z527,Z527⟩,(R u57 Z1229 57),(R (R (R Z2138 u34 34) u41 41) u58 58),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3987,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1425,Z2357,(R u122 Z3196 122)⟩,⟨⟨Z926,Z4058,Z926,Z926⟩,Z1538,Z2487,Z3375⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3712,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4152,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1851,Z2783⟩,⟨⟨Z576,Z3884,Z576,Z576⟩,(R Z1316 u89 89),(R u43 Z2230 43),Z2908⟩,⟨⟨(R u71 Z730 71),Z4007,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2382,Z3245⟩,⟨⟨Z955,Z4075,Z955,Z955⟩,Z1566,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3434⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3759,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2806⟩,⟨⟨Z619,Z3926,Z619,Z619⟩,Z1376,(R (R Z2298 u37 37) u41 41),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,Z1492,Z2422,Z3298⟩,⟨⟨Z996,Z4093,Z996,Z996⟩,Z1586,Z2684,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z4098,Z1003,Z1003⟩,Z1608,Z2690⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3776,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1163,(R u70 Z1950 70),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨Z633,Z3936,Z633,Z633⟩,Z1383,Z2304,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z787,(R Z4029 u60 60),Z787,Z787⟩,Z1499,(R Z2433 u107 107),Z3303⟩⟩,⟨⟨⟨Z188,Z3570,Z188,Z188⟩,⟨(R Z1053 u69 69),Z4116,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1627,Z2736⟩,⟨⟨(R u43 Z484 43),Z3826,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1200,Z2043,Z2849⟩,⟨⟨(R u70 Z670 70),(R Z3974 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,Z2337,(R u57 Z3122 57)⟩,⟨⟨Z884,Z4046,Z884,Z884⟩,Z1522,Z2472,Z3331⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3615,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),(R Z4141 u51 51),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u97 97),Z2765⟩,⟨⟨Z553,Z3873,Z553,Z553⟩,Z1275,(R u122 Z2157 122),Z2887⟩,⟨⟨(R u7 Z704 7),Z3993,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1433,Z2362,(R u122 Z3202 122)⟩,⟨⟨Z935,Z4063,Z935,Z935⟩,Z1547,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3719,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4157 u51 51),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1900 u69 69) u97 97),Z2788⟩,⟨⟨Z590,Z3902,Z590,Z590⟩,Z1346,Z2263,(R u57 Z2922 57)⟩,⟨⟨Z746,Z4012,Z746,Z746⟩,(R (R Z1480 u89 89) u125 125),(R u43 Z2389 43),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z977,Z4081,Z977,Z977⟩,Z1572,(R (R (R Z2671 u36 36) u51 51) u60 60),Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3524,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1025 u5 5) u17 17),(R Z4102 u36 36),(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R Z1612 u64 64),Z2694⟩,⟨⟨Z451,Z3783,Z451,Z451⟩,Z1174,(R u71 Z1993 71),Z2835⟩,⟨⟨(R u6 Z642 6),Z3948,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,(R (R Z2323 u105 105) u125 125),(R u122 Z3092 122)⟩,⟨⟨(R u65 Z830 65),Z4033,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R Z2456 u64 64),Z3307⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3577,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,(R Z4120 u60 60),Z1057,Z1057⟩,Z1634,(R Z2750 u125 125)⟩,⟨⟨Z503,Z3830,Z503,Z503⟩,Z1210,Z2051,Z2855⟩,⟨⟨(R u70 Z677 70),Z3980,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2342,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z895,Z4050,Z895,Z895⟩,Z1530,Z2479,Z3339⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3620,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,⟨(R u70 Z1097 70),Z4145,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1839,Z2770⟩,⟨⟨Z560,Z3877,Z560,Z560⟩,(R Z1291 u58 58),(R Z2165 u105 105),Z2896⟩,⟨⟨(R u71 Z717 71),Z4000,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1451,Z2367,Z3231⟩,⟨⟨Z945,Z4068,Z945,Z945⟩,Z1553,Z2583,Z3390⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3735,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4161,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2793⟩,⟨⟨(R (R Z606 u5 5) u9 9),Z3910,(R (R Z606 u5 5) u9 9),(R (R Z606 u5 5) u9 9)⟩,Z1365,Z2268,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1484,Z2398,Z3291⟩,⟨⟨Z983,Z4085,Z983,Z983⟩,Z1578,Z2677,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,(R (R Z4107 u36 36) u51 51),Z1035,Z1035⟩,Z1617,Z2700⟩,⟨⟨Z463,Z3805,Z463,Z463⟩,Z1186,(R u71 Z2004 71),Z2839⟩,⟨⟨(R u6 Z650 6),(R Z3956 u36 36),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,(R (R Z2328 u105 105) u125 125),(R Z3103 u123 123)⟩,⟨⟨Z858,Z4037,Z858,Z858⟩,Z1511,(R Z2461 u64 64),Z3311⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3591,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨(R u6 Z1069 6),Z4133,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,Z2754⟩,⟨⟨(R Z524 u107 107),Z3837,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1215,Z2061,Z2859⟩,⟨⟨(R u7 Z688 7),Z3984,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,Z2348,(R Z3183 u58 58)⟩,⟨⟨Z903,Z4055,Z903,Z903⟩,Z1535,Z2484,Z3353⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3707,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4149,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1848 u99 99),Z2780⟩,⟨⟨Z570,Z3881,Z570,Z570⟩,(R Z1295 u58 58),Z2223,Z2904⟩,⟨⟨(R u71 Z726 71),(R Z4004 u51 51),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,Z2377,(R Z3235 u64 64)⟩,⟨⟨Z951,Z4072,Z951,Z951⟩,Z1563,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3427⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3746,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),(R Z4165 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1935 70),Z2803⟩,⟨⟨Z613,Z3918,Z613,Z613⟩,(R Z1373 u123 123),(R Z2273 u107 107),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z771,(R Z4020 u36 36),Z771,Z771⟩,Z1488,Z2412,Z3295⟩,⟨⟨Z992,Z4089,Z992,Z992⟩,Z1583,Z2681,Z3488⟩⟩⟩,⟨⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z1043,(R Z4111 u36 36),Z1043,Z1043⟩,Z1622,(R (R Z2723 u37 37) u49 49)⟩,⟨⟨Z473,Z3820,Z473,Z473⟩,Z1193,(R (R Z2033 u36 36) u39 39),Z2844⟩,⟨⟨(R u70 Z661 70),Z3966,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,Z2333,(R u57 Z3112 57)⟩,⟨⟨Z872,(R Z4042 u51 51),Z872,Z872⟩,Z1517,Z2465,Z3315⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3606,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1076 6),(R Z4137 u60 60),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2760⟩,⟨⟨Z528,Z3854,Z528,Z528⟩,(R (R Z1237 u9 9) u17 17),(R (R Z2139 u34 34) u41 41),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3989,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1427,Z2358,(R u122 Z3197 122)⟩,⟨⟨Z928,Z4059,Z928,Z928⟩,Z1540,Z2541,Z3376⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3713,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),(R Z4153 u51 51),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1880,Z2784⟩,⟨⟨Z577,Z3885,Z577,Z577⟩,Z1322,Z2236,Z2909⟩,⟨⟨(R u71 Z732 71),Z4008,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),(R u43 Z2383 43),Z3246⟩,⟨⟨Z964,Z4076,Z964,Z964⟩,Z1567,(R (R Z2645 u99 99) u123 123),Z3437⟩⟩,⟨⟨⟨Z421,Z3760,Z421,Z421⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2808⟩,⟨⟨Z622,(R Z3928 u51 51),Z622,Z622⟩,Z1377,(R Z2299 u41 41),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z778,Z4025,Z778,Z778⟩,Z1493,Z2424,Z3299⟩,⟨⟨Z999,Z4094,Z999,Z999⟩,Z1587,Z2685,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z4099 u60 60),Z1004,Z1004⟩,(R Z1609 u64 64),Z2691⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3778,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1168,(R u70 Z1951 70),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨(R u6 Z635 6),Z3938,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1386,Z2306,(R u122 Z3089 122)⟩,⟨⟨Z789,Z4030,Z789,Z789⟩,Z1500,(R Z2434 u107 107),Z3304⟩⟩,⟨⟨⟨Z189,Z3572,Z189,Z189⟩,⟨(R Z1054 u69 69),(R Z4117 u51 51),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1628,Z2742⟩,⟨⟨(R u43 Z493 43),Z3827,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1202,Z2045,Z2850⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,Z2339,(R u57 Z3123 57)⟩,⟨⟨Z886,Z4047,Z886,Z886⟩,Z1523,Z2475,Z3333⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3616,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,Z2766⟩,⟨⟨Z556,Z3874,Z556,Z556⟩,Z1277,(R u122 Z2159 122),Z2888⟩,⟨⟨(R u7 Z706 7),Z3994,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,Z2363,(R Z3208 u125 125)⟩,⟨⟨Z937,Z4064,Z937,Z937⟩,Z1549,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3722,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),Z4158,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1901 u69 69) u97 97),Z2790⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,Z1347,Z2264,(R u57 Z2925 57)⟩,⟨⟨Z749,Z4013,Z749,Z749⟩,Z1481,Z2392,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z978,Z4082,Z978,Z978⟩,Z1573,Z2674,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3531,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1027 u5 5) u17 17),(R Z4104 u36 36),(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R Z1613 u64 64),Z2695⟩,⟨⟨Z454,Z3793,Z454,Z454⟩,Z1178,(R u71 Z1994 71),Z2836⟩,⟨⟨(R u6 Z644 6),Z3950,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1402,(R (R Z2325 u105 105) u125 125),(R u122 Z3093 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4034,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,(R Z2458 u64 64),Z3308⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3578,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z4121,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z506,Z3832,Z506,Z506⟩,Z1212,Z2054,Z2856⟩,⟨⟨(R u70 Z679 70),Z3981,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,Z2343,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z896,(R Z4051 u36 36),Z896,Z896⟩,Z1532,Z2480,Z3341⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3674,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4146,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1841,Z2771⟩,⟨⟨Z561,Z3878,Z561,Z561⟩,(R Z1292 u58 58),(R u43 (R u35 Z2175 35) 43),Z2901⟩,⟨⟨(R u71 Z720 71),Z4001,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1452,Z2368,(R Z3232 u64 64)⟩,⟨⟨Z947,Z4069,Z947,Z947⟩,Z1555,(R u122 Z2584 122),Z3415⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3737,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4162 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2794⟩,⟨⟨Z609,Z3912,Z609,Z609⟩,(R (R Z1370 u89 89) u123 123),Z2269,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z760,Z4017,Z760,Z760⟩,Z1485,(R u43 Z2401 43),Z3292⟩,⟨⟨Z984,Z4086,Z984,Z984⟩,Z1579,Z2678,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1037,(R Z4108 u36 36),Z1037,Z1037⟩,Z1618,Z2704⟩,⟨⟨Z468,Z3806,Z468,Z468⟩,Z1187,(R Z2005 u99 99),Z2840⟩,⟨⟨(R u6 Z651 6),Z3958,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1406,Z2329,(R u57 Z3106 57)⟩,⟨⟨Z860,Z4039,Z860,Z860⟩,Z1512,Z2462,Z3312⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3593,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1071 6),(R Z4134 u51 51),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1639,Z2755⟩,⟨⟨(R Z525 u107 107),Z3839,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u57 Z1220 57),Z2117,Z2862⟩,⟨⟨(R u7 Z691 7),Z3985,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1422,Z2351,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z4056,(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,Z1536,Z2485,Z3372⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3708,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,(R Z4150 u60 60),Z1105,Z1105⟩,(R Z1849 u99 99),Z2781⟩,⟨⟨Z574,Z3882,Z574,Z574⟩,(R u122 Z1308 122),(R u43 Z2224 43),Z2906⟩,⟨⟨(R u71 Z727 71),Z4005,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,Z2380,(R Z3236 u64 64)⟩,⟨⟨Z952,Z4073,Z952,Z952⟩,Z1564,(R (R Z2642 u113 113) u123 123),Z3432⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),(R Z4166 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1938 70),Z2804⟩,⟨⟨Z616,Z3922,Z616,Z616⟩,(R (R Z1374 u89 89) u123 123),Z2276,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z772,Z4021,Z772,Z772⟩,Z1490,Z2416,Z3296⟩,⟨⟨Z994,(R Z4090 u36 36),Z994,Z994⟩,Z1584,Z2682,Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3566,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z1045,(R Z4112 u36 36),Z1045,Z1045⟩,Z1623,(R (R Z2725 u37 37) u49 49)⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,Z1194,(R (R Z2034 u36 36) u39 39),Z2845⟩,⟨⟨(R u70 Z664 70),(R Z3968 u51 51),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,Z2334,(R u57 Z3116 57)⟩,⟨⟨Z873,Z4043,Z873,Z873⟩,Z1518,Z2467,Z3316⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3610,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u97 97),Z2761⟩,⟨⟨Z550,Z3861,Z550,Z550⟩,Z1269,(R (R Z2140 u41 41) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3990,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2359,Z3198⟩,⟨⟨Z929,(R Z4060 u60 60),Z929,Z929⟩,Z1541,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3378⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3715,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),(R Z4154 u51 51),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1881,Z2785⟩,⟨⟨Z578,Z3886,Z578,Z578⟩,Z1328,Z2260,Z2910⟩,⟨⟨Z735,(R Z4009 u60 60),Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),Z2385,Z3247⟩,⟨⟨Z973,Z4077,Z973,Z973⟩,Z1569,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3439⟩⟩,⟨⟨⟨Z433,Z3762,Z433,Z433⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2810⟩,⟨⟨Z625,Z3930,Z625,Z625⟩,Z1378,(R Z2300 u37 37),(R u122 Z2998 122)⟩,⟨⟨Z781,(R Z4026 u51 51),Z781,Z781⟩,Z1494,(R Z2429 u107 107),Z3300⟩,⟨⟨Z1000,Z4095,Z1000,Z1000⟩,Z1590,Z2686,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1013,Z4100,Z1013,Z1013⟩,(R Z1610 u64 64),Z2692⟩,⟨⟨Z448,Z3780,Z448,Z448⟩,Z1170,Z1952,Z2833⟩,⟨⟨(R u6 Z638 6),Z3944,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,Z2311,(R u122 Z3090 122)⟩,⟨⟨(R u65 Z821 65),Z4031,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,Z2435,Z3305⟩⟩,⟨⟨⟨Z190,Z3574,Z190,Z190⟩,⟨(R Z1055 u69 69),Z4118,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1632,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3828,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1204,Z2048,Z2853⟩,⟨⟨(R u70 Z674 70),Z3978,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2340,(R u57 Z3124 57)⟩,⟨⟨Z892,Z4048,Z892,Z892⟩,Z1525,Z2476,Z3335⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3618,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4143,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1836,Z2767⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,Z1281,(R u122 Z2160 122),Z2889⟩,⟨⟨Z709,Z3997,Z709,Z709⟩,Z1442,Z2365,Z3211⟩,⟨⟨Z939,(R Z4065 u36 36),Z939,Z939⟩,Z1550,(R u122 Z2578 122),Z3386⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3724,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),(R Z4159 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1904 u69 69) u97 97),Z2791⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3906,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1348,Z2266,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨Z752,Z4014,Z752,Z752⟩,Z1482,(R u43 Z2394 43),(R Z3261 u125 125)⟩,⟨⟨Z979,Z4083,Z979,Z979⟩,Z1575,Z2675,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3534,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,(R Z4105 u36 36),Z1032,Z1032⟩,Z1615,Z2696⟩,⟨⟨Z459,Z3801,Z459,Z459⟩,Z1181,(R u71 Z1999 71),Z2837⟩,⟨⟨(R u6 Z647 6),Z3952,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,(R Z2326 u125 125),(R u122 Z3094 122)⟩,⟨⟨Z845,Z4035,Z845,Z845⟩,Z1509,(R Z2459 u64 64),Z3309⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3579,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1065 6),Z4122,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1636,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,Z1213,Z2059,Z2857⟩,⟨⟨Z682,Z3982,Z682,Z682⟩,Z1419,Z2345,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z897,Z4052,Z897,Z897⟩,Z1533,Z2482,Z3351⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3689,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),(R Z4147 u51 51),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1846 u99 99),Z2776⟩,⟨⟨Z563,Z3879,Z563,Z563⟩,(R Z1293 u58 58),(R u43 Z2177 43),Z2902⟩,⟨⟨(R u71 Z721 71),Z4002,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1453,Z2369,(R Z3233 u64 64)⟩,⟨⟨Z949,Z4070,Z949,Z949⟩,Z1561,(R Z2590 u113 113),Z3417⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3739,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),Z4163,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1925 6),Z2800⟩,⟨⟨Z610,Z3914,Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),(R Z2271 u107 107),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z761,Z4018,Z761,Z761⟩,Z1486,Z2410,Z3293⟩,⟨⟨Z986,(R Z4087 u60 60),Z986,Z986⟩,Z1581,Z2679,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3553,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1039,(R Z4109 u36 36),Z1039,Z1039⟩,Z1619,(R (R Z2721 u37 37) u49 49)⟩,⟨⟨Z469,Z3816,Z469,Z469⟩,Z1189,Z2011,Z2841⟩,⟨⟨(R u6 Z653 6),Z3962,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,Z2330,(R u57 Z3110 57)⟩,⟨⟨Z863,Z4040,Z863,Z863⟩,Z1513,Z2463,Z3313⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3596,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),Z4135,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2758⟩,⟨⟨(R Z526 u107 107),Z3840,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1223 57),Z2130,Z2866⟩,⟨⟨(R u7 Z694 7),Z3986,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1423,Z2356,(R u122 Z3195 122)⟩,⟨⟨(R (R (R Z924 u3 3) u17 17) u51 51),(R Z4057 u51 51),(R (R (R Z924 u3 3) u17 17) u51 51),(R (R (R Z924 u3 3) u17 17) u51 51)⟩,Z1537,Z2486,Z3373⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3710,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4151,Z1110,Z1110⟩,(R Z1850 u99 99),Z2782⟩,⟨⟨Z575,Z3883,Z575,Z575⟩,(R u122 Z1313 122),(R u43 Z2227 43),Z2907⟩,⟨⟨(R u71 Z729 71),Z4006,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2381,Z3237⟩,⟨⟨Z954,(R Z4074 u60 60),Z954,Z954⟩,Z1565,(R (R Z2643 u99 99) u113 113),Z3433⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3758,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1940 70),Z2805⟩,⟨⟨Z618,Z3924,Z618,Z618⟩,Z1375,(R (R Z2297 u37 37) u41 41),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z775,Z4023,Z775,Z775⟩,Z1491,Z2418,Z3297⟩,⟨⟨Z995,Z4091,Z995,Z995⟩,Z1585,Z2683,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3568,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1048,Z4114,Z1048,Z1048⟩,Z1624,(R (R Z2726 u37 37) u49 49)⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,Z1196,Z2038,Z2846⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,Z2335,(R u57 Z3117 57)⟩,⟨⟨Z875,Z4044,Z875,Z875⟩,Z1519,Z2469,Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1079,Z4139,Z1079,Z1079⟩,(R Z1742 u97 97),Z2762⟩,⟨⟨Z551,Z3866,Z551,Z551⟩,Z1272,(R (R (R Z2141 u34 34) u41 41) u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z701 7),(R Z3991 u36 36),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1429,Z2360,Z3200⟩,⟨⟨Z931,Z4061,Z931,Z931⟩,Z1543,(R (R Z2563 u49 49) u58 58),Z3380⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3716,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),(R (R Z4155 u51 51) u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,Z2786⟩,⟨⟨Z579,Z3898,Z579,Z579⟩,Z1344,Z2261,Z2911⟩,⟨⟨Z739,(R Z4010 u60 60),Z739,Z739⟩,(R Z1478 u125 125),Z2386,Z3257⟩,⟨⟨Z974,(R Z4078 u36 36),Z974,Z974⟩,Z1570,Z2647,Z3441⟩⟩,⟨⟨⟨Z437,Z3763,Z437,Z437⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2815⟩,⟨⟨(R Z627 u69 69),Z3932,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1380,(R (R Z2301 u37 37) u41 41),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z784,Z4027,Z784,Z784⟩,Z1496,(R Z2430 u107 107),Z3301⟩,⟨⟨Z1001,(R Z4096 u51 51),Z1001,Z1001⟩,Z1593,Z2687,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476674 ok2476674)
