import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 129204361715875) (lf 14362083414) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 136904835915945)) (node (node (lf 270353) (lf 1187845) (lf 270353) (lf 270353)) (lf 31339638464533) (lf 14027448519) (lf 132507192090831)) (node (node (lf 7969822186296669536392) (lf 12483436602) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 48934106505241) (lf 16980484285)) (node (node (lf 29139809902627) (lf 131953475846196) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 6510321745) (lf 3408153))) (node (node (node (lf 565253) (lf 3506533) (lf 565253) (lf 565253)) (node (lf 15906250925) (lf 15301640288) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485861384) (lf 61030211084331)) (node (node (lf 46730922074131) (lf 786437) (lf 46730922074131) (lf 46730922074131)) (lf 105015777091735) (lf 132505178595533) (lf 8855513644349823500462)) (node (node (lf 2214830107) (lf 16644186232) (lf 2214830107) (lf 2214830107)) (lf 1548349) (lf 136903761928345) (lf 8523849825)) (node (node (lf 56627600613411) (lf 138550679928886) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 13134568226422340206660) (lf 3375401))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 129206509478091) (lf 59930565189677)) (node (node (lf 47832447000599) (lf 1187975) (lf 47832447000599) (lf 47832447000599)) (lf 31339772715033) (lf 46734814781461) (lf 1007699)) (node (node (lf 4228128799) (lf 128653061865496) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 68725987057749) (lf 8120967233)) (node (node (lf 127005338427555) (lf 116561118134336) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 131407143297191) (lf 3424567))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (lf 106114751766697) (lf 13758980293) (lf 139104396091565)) (node (node (lf 7896026205551422750854) (lf 1106016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 119311441649815) (lf 2039929)) (node (node (lf 53330676293657) (lf 128654135607336) (lf 53330676293657) (lf 53330676293657)) (lf 34638576148527) (lf 69825498701903) (lf 3178761)) (node (node (lf 8560081976655523119240) (lf 126457259802696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412634141899923931268) (lf 57731273269289) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 132506789388457)) (node (node (lf 1319057) (lf 11275378728) (lf 1319057) (lf 1319057)) (lf 11363464594523139899412) (lf 14966972619) (lf 132507192058031)) (node (node (lf 32437673631771) (lf 14227767313) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665754) (lf 66526426865737) (lf 2089087)) (node (node (lf 55528357437477) (lf 102266795671606) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 6913040483) (lf 3195163))) (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 16643981408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035269) (lf 130307900137643)) (node (node (lf 46732801155093) (lf 15435874309) (lf 46732801155093) (lf 46732801155093)) (lf 104465954168982) (lf 1080978823360118928) (lf 62129856946225)) (node (node (lf 10805813403) (lf 17046839422) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 1117012018828214424) (lf 8523817025)) (node (node (lf 56628540137507) (lf 116560715481146) (lf 56628540137507) (lf 56628540137507)) (lf 869299194305118384) (lf 13134568226422339960868) (lf 3195179))) (node (node (node (lf 6198790635083801870468) (lf 3391859) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 138554169589866) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 84023517438318590189256710) (lf 12214919222) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953542169) (lf 12544200348022960848916) (lf 679987)) (node (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 12839492374438441746460) (lf 3195139)) (node (node (lf 8486285992611741450374) (lf 125357211287616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412128323) (lf 127558852591782) (lf 3211577))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (lf 7084346957107568115856) (lf 14832771277) (lf 62129856929895)) (node (node (lf 84628054252196339615170568) (lf 16107233392) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297241) (lf 118761685827734) (lf 16711884985)) (node (node (lf 106113677893785) (lf 139649252048936) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 140202699612375) (lf 3244301)) (node (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 66527500738633) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 4094042157) (lf 1785952) (lf 4094042157) (lf 4094042157)) (lf 7896134315035445444742) (lf 136905372803241)) (node (node (lf 1543675923) (lf 12483338298) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 16040845519) (lf 131407411994831)) (node (node (lf 102814874558611) (lf 1786001) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 53332287234073) (lf 140203773386943)) (node (node (lf 95119098552483) (lf 117659958689846) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751483038) (lf 7181492323) (lf 3277089))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 128658162139236) (lf 4228243499) (lf 4228243499)) (lf 7969930299079227113608) (lf 1071986469458493610)) (node (node (lf 117110136316053) (lf 16643981317) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 5704933395) (lf 132507057856689)) (node (node (lf 10805813397) (lf 102264782405656) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 122610245001371) (lf 8389599345)) (node (node (lf 88859811120685952352403462) (lf 125356808634426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 869298094524989600) (lf 1892455) (lf 3375413))) (node (node (node (lf 1286289) (lf 3539315) (lf 1286289) (lf 1286289)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 100615985504407) (lf 12886007872) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119897) (lf 47834326425623) (lf 2040021)) (node (node (lf 10671579287) (lf 105564391079976) (lf 10671579287) (lf 10671579287)) (lf 7084401006900703232156) (lf 139103053766861) (lf 3326211)) (node (node (lf 1384489) (lf 136352327729216) (lf 1384489) (lf 1384489)) (lf 112713432342723) (lf 66527500755045) (lf 3473723))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 3959857203) (lf 15906611405) (lf 69826438324327)) (node (node (lf 101715631349911) (lf 16912539772) (lf 101715631349911) (lf 101715631349911)) (lf 101716973658265) (lf 53332287348821) (lf 8389615675)) (node (node (lf 2885984291) (lf 109963242962996) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 140202699579599) (lf 3162383)) (node (node (lf 58827831861283) (lf 125358553464916) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 66527500509225) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 11879686315) (lf 16107913328) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 9150666052579048063144)) (node (node (lf 10403094675) (lf 14228168788) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947542) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 120409073901723) (lf 15436226662) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 119311441666201) (lf 140203706269886)) (node (node (lf 8412526040113556504708) (lf 126456051843126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260913) (lf 59930430971973) (lf 3522851))) (node (node (node (lf 1368199) (lf 3539307) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 62129722712165)) (node (node (lf 30238247673875) (lf 17046683653) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136309) (lf 48933972369477) (lf 1085498367919390896)) (node (node (lf 14832345237) (lf 117657945423896) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 120960977551514) (lf 8389533761)) (node (node (lf 100617059377319) (lf 136351925076026) (lf 100617059377319) (lf 100617059377319)) (lf 6644342851) (lf 13208337187768711561254) (lf 3506485))) (node (node (node (lf 1417349) (lf 3424633) (lf 1417349) (lf 1417349)) (lf 132503030849709) (lf 6241755211) (lf 139104396091621)) (node (node (lf 118209782210711) (lf 14362402902) (lf 118209782210711) (lf 118209782210711)) (lf 94300641436780481776779288) (lf 12617996333166656798742) (lf 2072757)) (node (node (lf 14966579351) (lf 14631108648) (lf 14966579351) (lf 14966579351)) (lf 35738356244535) (lf 1826911) (lf 3482023)) (node (node (lf 89464347826477860678565896) (lf 117661166649416) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377182403) (lf 62129454243913) (lf 3277119))) (node (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 6375989319) (lf 69826438291535)) (node (node (lf 119309428007061) (lf 11275477032) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 53332287348809) (lf 2072701)) (node (node (lf 11476967587) (lf 12080382004) (lf 11476967587) (lf 11476967587)) (lf 106115691372703) (lf 1144036915261587614) (lf 3293455)) (node (node (lf 102815948431523) (lf 136353669906516) (lf 102815948431523) (lf 102815948431523)) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3391829))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408215) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 128108608430249)) (node (node (lf 401425) (lf 1089553) (lf 401425) (lf 401425)) (lf 11363464596172608782372) (lf 14966989007) (lf 132507192090799)) (node (node (lf 7969822190145161576584) (lf 12885426193) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399019) (lf 53332287332425) (lf 16980353213)) (node (node (lf 55528088969251) (lf 136351522422836) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 53332555735073) (lf 3490073))) (node (node (node (lf 1122437) (lf 3539301) (lf 1122437) (lf 1122437)) (node (lf 12684992677) (lf 15435874400) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 109412288176133265261609034)) (node (node (lf 46732801122323) (lf 1089632) (lf 46732801122323) (lf 46732801122323)) (lf 101717107859607) (lf 132505178595529) (lf 9372026984762097385646)) (node (node (lf 4093878293) (lf 16912449553) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 1117012018962530504) (lf 8523849793)) (node (node (lf 30239724216359) (lf 139650191573046) (lf 30239724216359) (lf 30239724216359)) (lf 106115691323553) (lf 13134568226422340206628) (lf 3408169))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 68727060930661)) (node (node (lf 47830836371475) (lf 10201653272) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136297) (lf 12544200349672429731908) (lf 1007667)) (node (node (lf 2080595991) (lf 131951596797976) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 53332555767837) (lf 7584096321)) (node (node (lf 127005875298467) (lf 117660629778496) (lf 127005875298467) (lf 127005875298467)) (lf 111063963566275) (lf 130857454854342) (lf 3473719))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030833321) (lf 14832738507) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 15301927012) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 122609976533143) (lf 1693419987324829752)) (node (node (lf 87045020344130017658339344) (lf 131952670539816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576148511) (lf 69825498701855) (lf 3227913)) (node (node (lf 8560118005452542083208) (lf 131954818023496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670170696942895236) (lf 66528037642341) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 136904835899593)) (node (node (lf 1450129) (lf 12080021509) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 16040714443) (lf 140203907735759)) (node (node (lf 32437539397651) (lf 14228267092) (lf 32437539397651) (lf 32437539397651)) (lf 94905178115550791936065562) (lf 48933972287513) (lf 8523735135)) (node (node (lf 55528894308389) (lf 105565330604086) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 7181475939) (lf 3277083))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 16912449632) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 131407411765419)) (node (node (lf 46732801187861) (lf 15436128358) (lf 46732801187861) (lf 46732801187861)) (lf 101167352037526) (lf 1080978823225868432) (lf 111225344864161882050265136)) (node (node (lf 10537361557) (lf 92369177608216) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 122610379350219) (lf 8523751521)) (node (node (lf 56628540203047) (lf 117660227125306) (lf 56628540203047) (lf 56628540203047)) (lf 869299194305118368) (lf 15638241477) (lf 3244331))) (node (node (node (lf 7379382255801213173892) (lf 3424627) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 139653681234026) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 110016824881924623630434348)) (node (node (lf 87421443301523) (lf 12482723847) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023605) (lf 12544200349672429617172) (lf 1666398938913718322)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (lf 139101174472885) (lf 121510733455565) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 126456722931776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55531042021443) (lf 130857387475110) (lf 3359035))) (node (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (lf 8855234388183685070992) (lf 15906513101) (lf 69826572574823)) (node (node (lf 84628054252200188107210760) (lf 16643981319) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288703145) (lf 999917878962077846) (lf 136904768684216)) (node (node (lf 725166411895472272) (lf 100067638165556) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216672799) (lf 122610245099679) (lf 3260685)) (node (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 56629748359235) (lf 66527500738601) (lf 3457353)))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 4094009381) (lf 15302606948) (lf 4094009381) (lf 4094009381)) (lf 8486430125394151096454) (lf 132506789159081)) (node (node (lf 1812111379) (lf 12885426181) (lf 1812111379) (lf 1812111379)) (lf 34638441930775) (lf 8781650092566125297862) (lf 131407411994799)) (node (node (lf 120409073885339) (lf 786449) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 66526963769369) (lf 17114710238)) (node (node (lf 99517145063587) (lf 14631223350) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588483047582) (lf 6913024035) (lf 3359011))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 129758144315562)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953558581) (lf 5839151171) (lf 1085498367919587536)) (node (node (lf 12684894365) (lf 105563317338136) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 122060556427466) (lf 8389599329)) (node (node (lf 96218610196643) (lf 126456320278586) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 61029942616135) (lf 3391797))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 91882494649641645491191824) (lf 138555109113976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1679437) (lf 132507057873069)) (node (node (lf 118208171548823) (lf 13422878792) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023593) (lf 12617996333166656897094) (lf 2039989)) (node (node (lf 12819095707) (lf 109962437656616) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 139103053766813) (lf 3350935)) (node (node (lf 89464347826477860678582308) (lf 138551351017536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111478853827) (lf 57731273498697) (lf 3522875))) (node (node (node (lf 1695879) (lf 3408255) (lf 1695879) (lf 1695879)) (lf 3557187619) (lf 8707854109071898132676) (lf 61030076833839)) (node (node (lf 119307817394327) (lf 17046683655) (lf 119307817394327) (lf 119307817394327)) (lf 106115288604825) (lf 48934106603593) (lf 8523833451)) (node (node (lf 2886000675) (lf 116560312827956) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 140202699579551) (lf 3211535)) (node (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834057990211) (lf 132506789404901) (lf 3342667)))) (node (node (node (node (lf 73733) (lf 3391845) (lf 73733) (lf 73733)) (node (lf 11611234469) (lf 16644784248) (lf 11611234469) (lf 11611234469)) (lf 99135754527527676485877828) (lf 8855486620552901755048)) (node (node (lf 10403111059) (lf 14362386518) (lf 10403111059) (lf 10403111059)) (lf 11437233557518980268054) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 15704662122) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 136903762043033) (lf 140203706269886)) (node (node (lf 8412526040113757855876) (lf 128655075131446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421881) (lf 59930430971941) (lf 3309861))) (node (node (node (lf 1630343) (lf 3178861) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 68727060930667)) (node (node (lf 47830433718291) (lf 17046741118) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558569) (lf 48933972369429) (lf 1085498367650955440)) (node (node (lf 14832607389) (lf 14630977560) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 122060489179290) (lf 8389402689)) (node (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 13208364209366475784230) (lf 3522869))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (lf 106114751783081) (lf 7315497035) (lf 132507057823949)) (node (node (lf 6715326495144419672198) (lf 1785863) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719541) (lf 12617996332616565440534) (lf 1876181)) (node (node (lf 14966841503) (lf 11275075624) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 53332690001999) (lf 3514795)) (node (node (lf 128104447402149) (lf 14631370824) (lf 128104447402149) (lf 128104447402149)) (lf 117111747322053) (lf 62129454243881) (lf 3309887))) (node (node (node (lf 927837191354318982) (lf 1105925) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 7449731143) (lf 69826438291503)) (node (node (lf 119307817394313) (lf 12080783412) (lf 119307817394313) (lf 119307817394313)) (lf 9150449853405433594024) (lf 66526963769431) (lf 8389501021)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 140200686117047) (lf 6510338141) (lf 3326223)) (node (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3424597))))) (node (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 136905372803301)) (node (node (lf 663569) (lf 1187973) (lf 663569) (lf 663569)) (lf 11363464596172608782356) (lf 16040730831) (lf 140203907735783)) (node (node (lf 7969822190145161560200) (lf 12886089792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576050203) (lf 66526963769429) (lf 139104127525053)) (node (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 6510223393) (lf 3522841))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 15906218149) (lf 15704342624) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 109412288176133265261609002)) (node (node (lf 29139004497941) (lf 15301640197) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 132505178579145) (lf 9372022478413690945710)) (node (node (lf 6241624093) (lf 16912621692) (lf 6241624093) (lf 6241624093)) (lf 68723839311931) (lf 977398781112287384) (lf 8523817073)) (node (node (lf 56628003282983) (lf 105565599039546) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171377) (lf 13134550210374361710628) (lf 3457321))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (lf 129206375243971) (lf 62129722662957)) (node (node (lf 47832446984211) (lf 11275395112) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136281) (lf 12544200349672429731860) (lf 811091)) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 68725718556749) (lf 3162371)) (node (node (lf 127005875364007) (lf 14631305280) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 130857454854310) (lf 3506487))) (node (node (node (lf 647199) (lf 3375485) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 15906480331) (lf 9298240007367613317292)) (node (node (lf 84628054144109948558278664) (lf 15436144742) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717107875993) (lf 122060287959238) (lf 16712016089)) (node (node (lf 87046201075363972919820304) (lf 136350717116456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823216705591) (lf 69825364418591) (lf 3178765)) (node (node (lf 8560118009301034123400) (lf 136352864600136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172895966150788) (lf 62129454227529) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (node (lf 3288703019) (lf 138552827412566) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 128108474212521)) (node (node (lf 1712273) (lf 12080685108) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 14966972615) (lf 140203907735727)) (node (node (lf 1270031589472165906) (lf 14362484822) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 94905178124557991190806554) (lf 66526426865689) (lf 8523604031)) (node (node (lf 55528894341157) (lf 109963377180726) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 6778806339) (lf 3440925))) (node (node (node (lf 73735) (lf 3506535) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 17046683744) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 130857723322570)) (node (node (lf 99516071190675) (lf 15704563818) (lf 99516071190675) (lf 99516071190675)) (lf 855785096552431766) (lf 5839167571) (lf 132507192107241)) (node (node (lf 12684861595) (lf 98966247473176) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 122610379350171) (lf 8523751489)) (node (node (lf 88858040197222780681601030) (lf 14631256122) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 869299194305052832) (lf 128108474179749) (lf 3178801))) (node (node (node (lf 7379454313395251101828) (lf 3473779) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 132507057873125)) (node (node (lf 100615582834835) (lf 12483354682) (lf 100615582834835) (lf 100615582834835)) (lf 31339638497305) (lf 14832804037) (lf 2072825)) (node (node (lf 12819112095) (lf 100066832859176) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 139103053766869) (lf 3227907)) (node (node (lf 8486322024707362447494) (lf 128655746220096) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042054213) (lf 1908841) (lf 3391803))) (node (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (lf 8855301943827497287824) (lf 14832738501) (lf 62129856897103)) (node (node (lf 84628054252200188107194376) (lf 16644104312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288703129) (lf 122060220711062) (lf 8523849851)) (node (node (lf 864779649745649808) (lf 102266661453876) (lf 864779649745649808) (lf 864779649745649808)) (lf 96114251527134608856825886) (lf 140202699612367) (lf 3293453)) (node (node (lf 58827026554915) (lf 14631469140) (lf 58827026554915) (lf 58827026554915)) (lf 47834058006599) (lf 57731139051561) (lf 3490121)))) (node (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 7315234853) (lf 15436824678) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 136904835670185)) (node (node (lf 1812127763) (lf 12885991488) (lf 1812127763) (lf 1812127763)) (lf 31339772698647) (lf 1712209) (lf 140203773485263)) (node (node (lf 102815008776339) (lf 1187936) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 66526426767385) (lf 17114710206)) (node (node (lf 99517413531813) (lf 12214599734) (lf 99517413531813) (lf 99517413531813)) (lf 9371806279240076607646) (lf 7181459523) (lf 3424547))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 130857655943338)) (node (node (lf 7822230220957885309060) (lf 16912449541) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339772813353) (lf 5839151123) (lf 1085498367919587504)) (node (node (lf 14832378013) (lf 109961363914776) (lf 14832378013) (lf 14832378013)) (lf 95509714830349899919622172) (lf 999920078253801626) (lf 8389599297)) (node (node (lf 100616656707747) (lf 128655343566906) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 13208364209916567371846) (lf 3424565))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (node (lf 97318524526761) (lf 139654620758136) (lf 97318524526761) (lf 97318524526761)) (lf 5436448843) (lf 139104127639757)) (node (node (lf 118209782161559) (lf 14227767303) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023577) (lf 12617996333166656897046) (lf 2072805)) (node (node (lf 14966579355) (lf 116559507521576) (lf 14966579355) (lf 14966579355)) (lf 9298023808193998979228) (lf 995415378645057692) (lf 3416479)) (node (node (lf 89464347826474012186542088) (lf 139650862661696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111747289283) (lf 57731273498665) (lf 3178813))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 3557187603) (lf 5436465223) (lf 69826438324303)) (node (node (lf 101715631349909) (lf 17046757502) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184553) (lf 66526426882133) (lf 8523833403)) (node (node (lf 87650737709102135901454371) (lf 117659824472116) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200686117051) (lf 1004422578034032798) (lf 3244303)) (node (node (lf 102816082665643) (lf 128657088397396) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 136904835916005) (lf 3178833)))) (node (node (node (node (lf 172037) (lf 3424613) (lf 172037) (lf 172037)) (node (lf 12684992683) (lf 16913219708) (lf 12684992683) (lf 12684992683)) (lf 99135754527523827993837576) (lf 9150634525732254580904)) (node (node (lf 84672462880915) (lf 1785861) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579666835849238) (lf 101553901350691461298487312) (lf 9372026984762366017742)) (node (node (lf 837756402579759250) (lf 16107315312) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 119311307448473) (lf 8523849849)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 57731139018789) (lf 3326245))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 1486230763086635074) (lf 68726792478821)) (node (node (lf 30238650343447) (lf 1187847) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558553) (lf 51132995625029) (lf 1085497268139327664)) (node (node (lf 1302559) (lf 10201333784) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 1810525) (lf 8121098337)) (node (node (lf 127005875314855) (lf 139650460008506) (lf 127005875314855) (lf 127005875314855)) (lf 13356277955) (lf 131407277777063) (lf 3359031))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 7315628109) (lf 132507057823917)) (node (node (lf 7895918115861830975622) (lf 1785991) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974297) (lf 122610110881991) (lf 1876149)) (node (node (lf 53328528793625) (lf 125355600674856) (lf 53328528793625) (lf 53328528793625)) (lf 35738356211743) (lf 69825498701911) (lf 3547567)) (node (node (lf 6789194545579406164104) (lf 13422559304) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 66527500755017) (lf 3350935))) (node (node (node (lf 1187857) (lf 1089543) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 7449862223) (lf 132507192090855)) (node (node (lf 6789122479188201341064) (lf 12215001142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150418326558640242840) (lf 53332287348761) (lf 14020088513050138345532)) (node (node (lf 93469629776035) (lf 126455917625396) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117039) (lf 6510338137) (lf 3211543)) (node (node (lf 129205167038635) (lf 139652204838996) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 132506789404841) (lf 3473749))))) (node (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 132506789388489)) (node (node (lf 1187977) (lf 10201636888) (lf 1187977) (lf 1187977)) (lf 11363446580124630417428) (lf 13893198023) (lf 132507192058063)) (node (node (lf 1269787) (lf 13422960712) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665770) (lf 53332287332377) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 139650057355316) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 106389051217826615441096736) (lf 3162395))) (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (node (lf 15906349229) (lf 16107044960) (lf 15906349229) (lf 15906349229)) (lf 128107668906183) (lf 109412288176132714901618730)) (node (node (lf 46731190542357) (lf 15301910628) (lf 46731190542357) (lf 46731190542357)) (lf 104465954168998) (lf 941365585509941392) (lf 1974385)) (node (node (lf 85837127663781805736280084) (lf 17046683665) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504365) (lf 1117012018962530456) (lf 8523817057)) (node (node (lf 56628540153895) (lf 109963645616186) (lf 56628540153895) (lf 56628540153895)) (lf 7121298999747529801888) (lf 13134568224772871192612) (lf 3522857))) (node (node (node (lf 110512261243017) (lf 3359091) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 47832447049751) (lf 12080701492) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542185) (lf 12544182333624451366932) (lf 811059)) (node (node (lf 6375858207) (lf 138548666662936) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 68725718556701) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 12885688384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530236715075) (lf 1071984270166769830) (lf 3522871))) (node (node (node (lf 9961593105864873607174) (lf 3391869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 14027432133) (lf 1957999)) (node (node (lf 84628054252200188107210772) (lf 15704580202) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297257) (lf 122060287959190) (lf 16712016057)) (node (node (lf 106113677910169) (lf 138549740404776) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705583) (lf 122610245099727) (lf 3195149)) (node (node (lf 8560118009301034107016) (lf 138551887888456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670172896167501956) (lf 62129454227497) (lf 3375433)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 4094009387) (lf 139652339056726) (lf 4094009387) (lf 4094009387)) (lf 127008023109831) (lf 136905372803273)) (node (node (lf 1204243) (lf 12214902838) (lf 1204243) (lf 1204243)) (lf 846777897163456660) (lf 16040714439) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 1785873) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559979) (lf 66526963769417) (lf 14093884496544365527102)) (node (node (lf 88253503491431971867082756) (lf 116560447045686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084410014100092207262) (lf 6778806307) (lf 3211553))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769540) (lf 130857723322538)) (node (node (lf 99516339658901) (lf 16107217008) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 5704933443) (lf 132507192074417)) (node (node (lf 14832345243) (lf 100065759117336) (lf 14832345243) (lf 14832345243)) (lf 68723839311925) (lf 121510733373595) (lf 8523620417)) (node (node (lf 88859811084653856798556166) (lf 12483035194) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194036617376) (lf 1062977070777794724) (lf 3211569))) (node (node (node (lf 9887797121271134814212) (lf 3506547) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 129207314768067) (lf 139104396091627)) (node (node (lf 118207768879251) (lf 12885426183) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119913) (lf 1761367) (lf 2040037)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 121510733455517) (lf 3293443)) (node (node (lf 8486322024707295297670) (lf 131954281152576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042086981) (lf 62129454243941) (lf 3440955))) (node (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 3691421747) (lf 15906480325) (lf 62129856897071)) (node (node (lf 88520954929301) (lf 16912449543) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184565) (lf 1777753) (lf 8389615723)) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 140202699612319) (lf 3326221)) (node (node (lf 58827831894059) (lf 14227865684) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 66528037642313) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315365933) (lf 15705260138) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 9150666052579048063176)) (node (node (lf 10134659219) (lf 13422862408) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947558) (lf 53331750412361) (lf 140203773485231)) (node (node (lf 120407194820755) (lf 15302008932) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 136903762043081) (lf 17114579134)) (node (node (lf 8412526037914533249156) (lf 125356540198966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1581121) (lf 1876069) (lf 3457315))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 12684861589) (lf 116558433779736) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 122060556427418) (lf 8389533793)) (node (node (lf 127004935774371) (lf 131953878499386) (lf 127004935774371) (lf 127004935774371)) (lf 5570601027) (lf 13208364209916567371814) (lf 3473717))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (node (lf 106114751783085) (lf 139654889193596) (lf 106114751783085) (lf 106114751783085)) (lf 5167996997) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 14228185172) (lf 118209782145171) (lf 118209782145171)) (lf 66524279021593) (lf 12617969311018801217558) (lf 2072789)) (node (node (lf 12819095703) (lf 117659019165736) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 1135028616360984732) (lf 3449251)) (node (node (lf 89464347826477860678582280) (lf 116561655005256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840311491) (lf 66528037642343) (lf 3277117))) (node (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (lf 3959873587) (lf 5302214727) (lf 69826438324271)) (node (node (lf 119307817394325) (lf 10201735192) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184537) (lf 48934106603545) (lf 8255266875)) (node (node (lf 11208532131) (lf 14631206964) (lf 11208532131) (lf 11208532131)) (lf 106115691372719) (lf 1144036915530023070) (lf 3260687)) (node (node (lf 129204361732267) (lf 131955623329876) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 128108608659657) (lf 3375445)))) (node (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (node (lf 15906218155) (lf 17047437438) (lf 15906218155) (lf 15906218155)) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 1220629) (lf 1785989) (lf 1220629) (lf 1220629)) (lf 11437260579116744491030) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 1286173) (lf 16643981329) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 136903762026649) (lf 8523849841)) (node (node (lf 30239321546787) (lf 136351656640566) (lf 30239321546787) (lf 30239321546787)) (lf 106115691421857) (lf 59930162274341) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 59930565189709)) (node (node (lf 47830836387863) (lf 1105937) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023607) (lf 51132995624981) (lf 1007715)) (node (node (lf 2214846487) (lf 125354526933016) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 53332555767885) (lf 8121098305)) (node (node (lf 100617059360931) (lf 109964048269376) (lf 100617059360931) (lf 100617059360931)) (lf 13624713411) (lf 128108608413863) (lf 3408183))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 132504104607919) (lf 14027432139) (lf 139104396091597)) (node (node (lf 7896026205551489900678) (lf 786439) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719529) (lf 122610110881943) (lf 1745077)) (node (node (lf 53328528777241) (lf 126455112319016) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 53332690001951) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 125357748158536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7822338331541218279556) (lf 66527500754985) (lf 3547567))) (node (node (node (lf 139273) (lf 1106053) (lf 139273) (lf 139273)) (lf 29140480991253) (lf 14027448523) (lf 140203907735787)) (node (node (lf 7969714099905612644488) (lf 12482723857) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405299277976) (lf 66526426882121) (lf 16980484317)) (node (node (lf 1351717) (lf 128654940913716) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 6510338129) (lf 3375385)) (node (node (lf 102816082649251) (lf 14631485526) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 136904835915977) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ea5b3c015081a170c2e48689038d2d964ee851714012d8e23683e496c3014c02a808d0cc61af25afc9e90bda28e2076c2cd007e03b25aec5d30baa254a5adc53b0a6613b404d855302392d66273842509d92d5e0a5815707592a4e2a98a9296ab122c23f86ba96a71a2c25186ba96a30dec38b4b4f880a170a55ccab90dc52d362fd85c49697099c1d44b498366078a3f5c8450fd52d1e34385c2968b0fa42e54b4395ce215a5a0cae709952cfe0ce82aa967b19fc389480590b6201256ec871100122a65658818914b22a456e88a48fb31ddc42087d8960b0fc42da42eb85d62c3a3bdc2eb16091d4e03387530ef52cee19583089673209443887e6966f1b2426347a782360c7a32dc65b00c51d763ae87a6966b21bc40c4b33880e13a256ec021003e2b72598c65f0d792c6e32f8b1a960f0dec5834b2f94de1fea596c5890b692cae2c485b896530dbc1544b27837a1712592c4070b852c8e123807a8fab1f5419a4b2190d21eca58fc5dd0dc5222e00f801d11152c76434881a963719840314783902e1e0a42cc6710b751d5e3ab8858963314f429b478990c61e223d2c4ad098d1d663ac87a4962f159c226853a962b0cf418c4b138d0a1c52588c2df05512c3e13383ae90cf21a44334b0d837a0aaa585c6570f612c263aa8826960f0b6c1544b0584ce0ec2581c32107612c0617382aa95ff113c29d47bb8eba1eea57ec2f504ce079257dc6850e252be61a6806295ef131c57ac75b0ffd2bce1f484e895e3131c40fc81f108a1ff2577c28715db1ffc575c8170f712ba63f48ae790d21fe2572caa90f6d21be438886e95c72b2c42a4ae195761b8a56fc56909d92b762c485a495b70c1c3e5c75f0f95222e14386d311151fb63ad87ec8f0f1d1c3c3810c88fb0fdc269847d0b691f8e3ba88530fc52b6616d8ad295af17ec56ac6850d752b4e1a583b095a309c41958282959f09bc15a81a7050e16e4566c7b1159721c44124ac9879a1692563c5890b452a7e2478a9e958b162c31c8624958719f431a4abd8b1618f43114ab790e220c254fc24b00f529d62c58626861f0c3c51286f3145a29d4389830f144a1bcc51688e1122a284454f838714ea1c523d0c2b30b9e1afc12881a7031616dc0e9882510e21e8253ac30f144a1bbc51586f3145a29d438888e1122a284454f8245062e0cf44e3868d156d29d653a830f144a1bcc5168a11122a23845618abd091614ca561c30f144a1bcc38b8a2c957b0e241c3807a94eb0c3c51286ef145628442a889151146154c031834311c22af418b831903ea046453a807a957b0c3c5128a11122a1bcc51688e106ea0e241c389c700f62a7c55e4ac18d321c4a55fc68b0e252af63778a2b0de628b4389868b156f289c3668ab69577206c55cc86910ad2ade39f8a28956b031c0628aaa956724f4054897895630a5c2db8aaf8f862ab6422882a955706a40d58a7394e6000a3b9c48b0e2511961c485730e350c3e18784650ee62aac5568a2a95571dcc2328203040a07f448a88e111461bb45168a11089e1134223801700f6018c555811b071204ec18c4aad83fa2454451846300c6154c5084aab8ee611941018205122a238445186ed145a28442278a9f002e2a5608d85368c530dcc18c430f88ca1dcc315862904062a54515830f0e0d2a5648a88e10dda28b45088a9f0e250c3e101891511c20c3c54a8a2d0e362a7c5084aa98eb2207a553c0c105312a960d38296954724f429089dc953b13542628a97953a20023b9c465040607f448a88e111462a5c3b98a2d0dda28ac5088119022601ec32a80630c5a154424885328ee72a5c232820303fa245447088a3142204640898a9f0ee6018c29984710c592a5e54b853b14212a8627784e514b52a5e232820303fa284448a88e1114614e454f8a2d0dda28ac54b855300c52a7e2b7856d00f52a763af87f69507000c0c68a82952f154429c4a938aa2018a232c8e1122a2a4c5168a970ee618d42328a11089a01ec54dc387063d2a5e5498a2d08ca0e2418f4a9388ca245445186ed14562a4c18e8a958dda28ac1a28a94952718cc32a83450639119648a88e111462a4c0968a110232089c3b98a2d0dda2a5451586550c65089e3178635044e11940314a9395262a5a54cc51909d12a5e45188e1122a0c5c0a98a970c5e18d42328a99002e2844089844d00c601ec112824702f92a662278a10952f054c48a88e11146092c03d8695091628b431986ed145628440898654952b245445186ed145628441a1844700c52a4e08d8a108ee71a5c34a807a8ecf1dcc3a5c04f0e961d9a548c6690b6d2a3e3a380a3151b1d140014a8b889e18ca544c73f138d2a1e0558a8580062a0e027874510c21d92540c8550caf21c43de46558cae19540314a7f889a29f62b6853294f7101c2724a79879a277253bc71f0e4a28ac3668a2894eb1bcc5168a110ada1c4c245853b062a1c5a539c0670e92218c3b94a718ee6019a537c75710d529b6423887110a929ae1df862c94d30fa42dc4a6781aa13a2532c2cb1315298e5318a010a1e2762531c4fb09fe2772530ca5f13160b2c4b54a5f85720afc4b745d78bae28d451f85cf1499175e52f8a2f0bae28ca52fc5d10bc628f252eca0309f6288252dca5b14ba27ac27d89ee94bb141427a8a0094b727e450584f11451296608e800500c5) (q (ReplayFast.packedGroup 6 0x2306045808915b11f1602a80510aad014e036806900a615e23afc71d1241014e02a80510aae245402982fd0d9a2f4c490875b8e7a24723aac809102e1f123a3c80310d22122382c1a711f119663a1891c8be312b41f883cd09a62a5c26145ef8db223ea26dc6bb0d7a1a1432c89190ba2245a029c90b121a136c49084f500a612b42ac853d00da01a402a8051122a15e42ab8741120a17bc47b87050be2215442b875f0eaa20043fc8bd7178a23f40548b0711f51c16045808905620b145c245f1811a022c04486e30b9a1cf448e86bb0d7a1c4438283ac8bdf13d4256808d0112021c08180ff05e60ac404f88f9178a1fdc3fc875f0eaa200442b84d30dc60fa42e685f117a9136e02a805101bf1b342ab4053816e242c48684ad0ab214f4046808b0112021c06f88fb00a6248427a84d517b2200404f80a90ebe23dc3fb8855020a130c15883c50dc6173421c89070be217bc2ee88f9123a246417986bb120a1a143a34053921614f42ac80df11f602dc48684ad00a623dc27b80a91539014e47d8089010e01444428053019a0ba4059810480a702dc485890d095a0234044808700d2230402a888511fa038413780110026025c04d810505620be417b88f9120a014c3e2875b1012135426d84f307d2241c21b860b07ca10c2029c06b00a60a6c14c81a706ae0d7c1ac89191252240438a831f0d1e082206fcbdb01be0b76369892081bf02dc48684ad011a02240438069118213d426a88010ebe1fdc42a84c3078a0b7406f810505620bc45ee42dd878a243427a82dd0026033447b8b93120e0f3436e891697270234043806d118210e421885cd082a2e4c3714bdd8dc623e42e685f10872241a16ec089010e01a446080dd01c20b740824bdb816e243404f86d3124213d45ecc4ad15392f5e06084d497ab10dc4834bc997920a125e9c08d011619fc32786b897a30f342614bcf895a130a5e6c6670b692f2e045808705ce2dba5e4cadd0f612f1e3338712972b2e544904bc5895a1312536c6cb14da1b8a5e1c1c30b912f06228853a977f1bbc37e4bbd8ce216d2597c4ad0a82131459786fc977703045dcc277053129be37e8a6f10392ede33885b6976b0b6c1d84bb38c7a1bf25d7c0c1175b0d6414c4bab834e16e25d2c543174712bc2588a849707162c31f83cf0b411dfe3de88710efd029e046808b0c6e18e45c140a1917a220403e80a1014e2a125cec5f904fd2e2637b82770d952b5639b89249063162c31c85e30b411d2643187488ecf1d9c033445b8c4e189422d843c904b022c04482cb05722e1448247a581521e9240dc74112090bf65ce86cd12420bf448287b38e8224520f0c6cd12421b5448b81e10b9a178c48e874704ff02340458ad483c31b5448b86d712161b6447d86cd12420b2c48d858b0116021c371885510ae1d7c3aa87bd0ff2206c3d9817f031609fc47c882503c217f4301891d120e18e45c8482580d6014c0ce81b7037a082447e829706ae0d6418b89008f67162c046808b0b4618dc31c891d175e1af213fc26f11fa1b24045808702fe062c13f88f9098e06f40f083cd0c06241a3a3c72912511d162b4891085fb2e7436b890b0daa245c36c88fb0d9a2484277891b117a2204046808b00fa01b403582fd06421c0c380833d12021bdc1388ba3104a24a43a282cf11f21c9448e86bd0d7217f435247458b161b8c42a88570ebe1d5442387b310361b2c1428283096212bc26080ab030a063400185a10e8a18fc3a387658eca013a412c6f70b16209438a837b174a23f442382b90ebe21545c4482584e2022c0448bab10ae1d543d9882506ae20c25d5cbab06f62e2415c88fc9757022c04483af05621b8a5d1c08d011617342f18b82904b09c437b808b01121ecc3e68309020e2094418c3af05620a1414180a9031623dc17988f8904b1c4429b891085fb246c5ce86d5122e162c36b890b0db223ec366892109de022c0448ba306ae2dec1d882b1175a1d7c3de8825108e2eac42b875517620dd41bd8ba5120223f4333871104e20a6417e86cb016e20c425683e909da24325d8c6cd175224825d7c5cd0bf617f448388f903162b225d5c6d5122e1b345d58920975b0ac4277885517572e245d4c929174f1c9c48a4b89811a022c37185cd0ba2178c5c44b7b8de61bdc5bd8928974b0dd4389890104e21b2c48884ad0ad22432418c58b011a022c31b8639123a1af434285cd0b6a246217ec81b0f66248447e858b108e23ec480827112221b2c256890d10621ef4045808700d2188c5c8843b120e146447b80a9056e0a5c143819d02fe0bf40f0842716b52e8e045808907592e863688ba0973b24544928b9d0d9e2e863998920973f0dd41d64b9d922a2494046808b00aa014c3318b9712421b9435e873712392e6e2568b99815213125cbc925172b1ccc48a4b938c060b5c47c4b918bd22e3e1e685a0971b09d45464b8b95e216825c4c91d15aa2462546c74715192e1e1f884d2970b2df447e4b7f96fe217a5c1c6bd12392e062f1891c96ff2bd42624b7d86f60eba5bdc37512012de6054828496ef0f342d0881f09852dd61df846107c92dce2c4858b147e19f45234b71850e0a241588b0296df06f40f24af9869e2be25b6c689038217125b5c2df054d2da6389871706fe2a7a5a3c40f168d2d9e2068b670b8613b4344868701b2) (ReplayFast.packedGroup 6 0x49e3c6812680cf1de403347698eee019a027c76f009d1d463b4804e8e9f1dac02740038ea2000a3a6c74f000519b63a680028cd719ac3364ad38bda2b4a415c58910552dde2e98b7696cf003c5b34ab5805e2ad2555c03115552f2e2ec8bfa96d300ec5b44b6181162d8242cc59110b104ae17c812a957b00ec60a455585c2304224ec5d50aa9032601780c884a7020c12941638102058a0b2c08102c9063e00f818e835f00c40d741ad806206b20d8c03103610fe601983f887f700cc1fd40438036010a020c01b00810216042849c808b006c022421b8dde2af20bcc21b02f12d8e0468c0e895718045e5402980522d8a20ac03b0829104601d8410882700ec20943e380520f8a026c035009912a604684aa894f023425340b3811a12a2012c025016509ae045826a84d3022c134426d811609b253bc72b14ed012601a8048809700d4025416b811205aa54fc03b153d036e01b80da81bb00dc06e41cd807207320e3c039038d038601b80e087bf00a41ef40b5804a02d20cdc027033505b6044816c839700e40e541cf8072073a0e4c03903910f9601483e487c300a41f043e780520f9a0ccc0270331065e0138196984302246104099804a026254ec46115392dd60148b7486ab04ec2ab806106a9314e023810298a311342994c49889a18ca199c33306ea27f44f787270e423122627c1690761313624884830d75312e35a84850d7931264fc86cd13f5311e22686910c59311615b8aa6906f211441b4c43808e04123dac85b0f6920ce4348832988304a41d54c3f82920c62613c15506313036328865300c51dc63b88066866727bc60689f912161cf439989f713f6099c19e83a905e6309a11bc237046a0a5a052c0a506660a123b6c04f101e1db261ec6c50b41303636689fb181a30e64fe8c358e4227ba235c6b508d61aea606cc3905ea235c38a87170dd6124461a89f704ce303461dc14f075d30e63088c3793ee30d636689fb0e6e27ba619c72713dd1d263a48002984f309c1d64c3184060c5a617c73713ed04ae30a85210dd5026604c812b016505e60bc8198985b011c07e4c2b82f60c5a614c66707d2170a3ecc1a90b2616da336c66d0cde019c3ec836c984f308418c4c25840a0c5a611c3ff09d130860a4812902d5307e30a85170dd530762b887168cbb02dc1564227863e0c5c09682268cb7197432d4c1b837a0a9a60cc27706ca0c2260bc1c3055d30561c18a9e86a3017c0308350982713c45e74c1186f203441544c0f88d6129a606c67f0d1a0bf403d4b778b122dda15dc2bb04ee302e1ac8296909321243654ab18b222ac2591c0391645302634683870e29301e2b88abe980b097434686ba9807237403d4bed871a1c5a5dcc27104de26225d4c38d0ae61c5a5bec18b16fa15525c4c8ed00f521862c4858b14751d1e5c4874717ad1dc6430877096fb2b941414a9d877e1142415c5b5115216823a2c6cb0e8e134a176c6851239014e415892100a6245417689190e4e1cf44948afb12390bb63a289110a9a133c4158a5b122a2484029853d05da2484393873d125224745e982fc900309c414142bf85620afc5be88fc8ff3130c40f85a485db245c2e8890b095a022c044808700d2014444280550e4e24a43a08905153a23dc3fc82ed17720f945ba80130a7604741ba833d07590bb617680b709ad1fe6401880110d221c43fc8855098a2fb437142ed8b12022404380ff0206027c17082ed05e623f447d8ba911f130061c282ae97ff2abc14b4ae98b9e0f3420d8ae909852f9e195886b0df92ee6046808707d20fc45f3482b80a20154366882a8ff7216c3fd4b978d1e1c4a40ec85b10391d163a289210d9a2e5a5d4c18b159d2e5e3a2892100a20154415c6d10aad1f1e2c8867116fd1d16486874517511ef63ef87c68e8b2fd448e891100a62e5c2a684db15f624544858713123214143a2881b0e26199c38b837b11fa0afc371885d10aa2114438882b0f7a16d45dc83e9016e13b25fec73312492fee2c48643171d2fe61e684ca97ef0bcc1d34bf58e7a24525dcc717057e0d5c1ba8bb897e7134c2da8bf1955a201a382c5cd0c221c125f7c08d011618dc31e86b70cfa246a5f6c09f05620412382c7050b6d2bae1f8849b08351ffe3ff8aeb05092ae655c87f897d718e45ddc58b0b45209614c8ab5052d0afe1588825057e23ea3bac77500cd2a76460808b01122a7437188fb10aa0d2c43883ad0f7a0d5c1bd837511fa2eec4804be987e2135a460c2d5058a0b4448288fd118223ea26dc08d0116173426d4815902e20525f3c431120d2f9635f85b897c7022c044837b05c60eba5dccbb912012f8648d867f0d71014e029892517c22e525eec17b04111d16342867f1232164448d40538e8a014c03680690a9a15d25d5c6d112411d7e2c48baa8e8b1d144948bdd124a1d7c5f0c6d100a52f7e1b7890097bb014c03680690a9a15da5bec08b01122df25e6c6690b2216d25d8c26f05051f161f48bcc8aab062c563405380aa014402987c50ad215523e2cbb10f892f6e0c585a497b31b344904bd58bea1a8a3f1c7e300cd2e4e0468087080e17fc28b8436970b02a41434b7f834e16da584c1a70d9616dc58488488f83216c3e04ad990ea20a642d882895a7062c1418ae515912a7628680a916fe1b8a15fc08b01120ac415f8ad31209))) (q (q (ReplayFast.packedGroup 6 0x16da68bc4f71735345618c821d063d19ae13785cf0b12127443d81a710320cbc56586570b6e0a6c14b81450cd5344e117817303e534462c58ce517d5343e36382829a1b33942d04d0b8de2342618789ae9a0f2454006800b109d341629b853b0276118c0314a83830a2a0a681c58f04e61f4a67ec0330e9633f2680cb6909c92bb61428aed098933fe0a880da99fb11e40a38a7084670a64119829a952316445484cfb801a003c01b4cf98cfa171267bc265075933d613286b899e72bd43ca4b7985922de2678c4ad12a933be21183bd07c133b62f38bea99d70c844004beb83162faa674c2cd1709339e57684c68d531aa40e94ce595521de2671c5910fa532d6138832919692a3e1388187191e0a1c5478764858f0b3c16389d099c302a42634cdf8b6a1b1426945938b2606842db4cdd877e11841f04cdb8ec61d4266accd50835336604880c899af0b345bc4cd595ba1f9a669c4ad09a51da63b485328f23291c2c58a348ed3055429c416382c61da43c841bf837e0a9a540ca8118b5334663e8a70999f06041434ccd89de141452d8c7112890d9e1b4836714e10fb624b83ed083d332e0a7857890fb192443e4c6984ee31a2664c45f094d331e47d800b001e00344224cc589f6283a661c54113d933061708326812b050c04a810c997f16242ea85a4997b00344044cbb801a213265cc2650d7932de3388a3e95b72b6c3d84cb581560a22659c51b18e132c625880a3098932be5568778995b162456943c98ee20f245384cab8bf62c921e4c76507921d22654c55d1925329e3388a24994b181c35a4ca3895e12c43a445838f721e0c57a87b70fd62aa40548507007e0f3464b80ed0b061082650c17b040d16fe17b851b0dd6155406a84e709d20aa415585670b7e0ddc00681c8805b00b40ea4c9f895a283a64ec78d1032168a64dc0d5166714645994c998386103c6444c97879a17b426186c5159108d6116823503a50ee61dc87d2879312bc1e484c2992b050c14c4595895e16543c94c93895a1352648c4ad0f25323e1388329191b02ac1424c8b829e0eb2644c00f001600e2643c499190b00fc2104c83831616a2640c489153931fe33e85c298fb150c29f874a98f70b3c0c3c271030d130614386c509821692585cb0b11052bbe0548aef173131e625784b1151931de2f68ac89733141c5cc4c758c9631ce027883e8aef12342aa857698e303542734c6f834a0684539432781aa0aa20c3c327030e0a0a636cc6d13de13cc4ee4c6d89e213e44eb4c6b87e22fca634c3650531300e1b483670ecd24464888c0298cf16242c58a150d1e285a632c2710fa50fee019847707f6000c3f24c638a7e0f3c2614c618b121f4a169cc6105a60b2c4a54c6192a20b3c4b74c5f98be0b0c167896a98bf252c15c894c91070c8c4414c5d943e28442ae89fe98b709dc14b4c598906123421b4c57840a089a62ac0c109b130564cd863d132d076616b803f03b1304651c85eb12d1303e0a7816a97f70914124817c976f07042e54b7d840a30343174b2f981a18b258ac079091218d410f820691eb17ec2e148f18de21bbc4da48ed807600dc27448e98dde285a473c591176d237646e88e5949618f451c48e38cd2188a470c1550239237652588d314712366430863d0b41235e424880f11a7162c2d0463b8c76291431e8a328ebf28e44b48a430ebe268a468c0750af12336039806f0af1232637886ed1379231e0ac80dc918b0564070404b810e012a0bac1750f8518ee31d86431461230e4cb888712d522fe06b82a8916f1bc44d648ab843218ba44fc97912ea13ec4c1489b80be0472448c03b0072172a268c7d30b72134414d488783162b42441c271058e062c141487f889e0f0a10fc62d043e18d243ec189158d21ee2ea8b7c90e313c459745f189e617c200bc8af002d21a644d887a90c72264438485b912a21a2429c88f10c5214645b885a909f228c429484d91662142425c8bb109d2126456884c908f225c4254845911a2122420c887108d205e4558844901f229c42048099112205a3f7c891101d1f7644f880882f30dbc58a407b910a01ea03fc8830fdd00d60118034805721f4015401980321f72026c02702f1012e011804c8093008c02440458046012a016c07f0059010603f8040808701fc022402d805a010a020c02d00810116016804480f721fc03d400f801e01ea006c00d00f5002e005807a802f23a400b487b91b2005a438c8d7002d21a6468801690c7232400b485b91e2005a429c8e1002d21464768016909f23d400b484d91ce005a425c8d3002d21264638016908f230c00b484591ca005a420c8e3002d205e4628016901f233400b480991ba005a3f7c8bf002d01c6038801680df01bc00b403b8076005a01cc039002d00d601a8016805700ac00b47dd90f6005a039c073002d00de01b8016809f1f7402740038fba000a3cec7dd0f39019e40780668e9b203c3a6476990821da23a7c8410e9d19b6429866c8ec7214c3b147df90c61fba3d4c8630f511e4e42d87928eef216c3bb47d390d221223e6c8690f991e36438878c8ed721c43b5476f8fbe1dba3ccc7df0fa51e163ef87848f2f205c4044175908a05d2365c8510d951e5642786ca8f27212c365478d908e1b2a3bcc84d0d9505d63cb81748eef1e540ba476f8f3205d23b5c79302e9) (ReplayFast.packedGroup 6 0x25c0704d1b886e346c21c4d5784ce1ad2016c8550cae1b0c14d80c501820a5c0a286bf10ba2ab43ac85b707e208dc690877103061d840164bd18d8214245e84d498556355c1544341840a18ca19fc33f0682018a66fcacb15ba337a6a2c525009210ca280c50118d52e3e31c8b8e9a7f17f40dd85c49a4f15cc02b4d058d360df438a4cfb91fa0034005800f10a5326613386bc991b32244e9872914ad322638e873513a9302e4e989bb1816268262bcd270a6d303647b800d001e002c4204b8184de0acc14b44db89b62e02002c0051a092df60028cfa9687001464c4b2f800a322258dc00516f92be60028c5680e3001403848cd800a2332578c005165d01be002806e806f001401b4073800a01ca01cc005007123b600288ec8077001401d4891800a224232dc0050cb5089e0028226952700146064a83800a2c6a45dc00515f122ce0028a9280c700140314655800a1952335c2b50cd522be39e8016914f04b408e48a38e4a212a444c13502d51a661e783cb150511e626b847909a908d60d282350b6d01ee16f836f1835008e0028039006e09bc138885318021fba004c18504e60a1a003c2df0559001600380050012008c45d86991111008e0118009000e001403d88a30d3221346af8741115e352442d407b804632342678009000e00144518699109a357c3a0807b115e216c17082df16a20dec4638715055e1a340e448959686131a03dc009000e00143a0872700f51a66366869880f7216c03d88ba8d330024003800510a21a6444a873b11451f760548af08d330014003800910a21f74451802306f60014003800910a21ccc39b88b3115e0b8c45382a70d320aa2646c0230012001c0028869114635dc4578c8d10a21ccc39d87211166216c45d82e306f635d46a28714991b228c69f8c8d112934fe0028009000e21a46bb88af1146008c366884d0e4e22ec5a885731a8a34fa6bbc8a30046002400380050e7a1d0c39588b310b622ec171807a9aeb008c1bc80d90551354630886ea8d271a4c6a84d738d1e1c526b8c15101b935be2fe8b2695e317b41e68af1115935b620984ec8d331c5438b81590d312e6e5cd81c880f7008c1bd8b5100f60564154407b80460dec5a882a70e2a092403d4b9b84922e6a456c18b115a1b1c5644d5582c2039a34cc0070d32355203dc49100f535ae1e68d698a822f3a6b3c731002d359629984910c59358e34a856d0e35358617080d51651357e39e88a29aaf091c0e44d55849207226a3c1c9055d34d61bd87149a6709e425887d299c71bbc671488589ee2f5a011c023112a228c3a088b30012001c002873b110934962fe85c49a33080c18f4c8d8e82323234cc6991aa9323636688b2973709043174a9b840618d2406c20315350d7613782b306ba031c14c432d865a32322a4c74f101a15223ffc0a909ee1ffc5cd4bf98a162fe22c1c0a90b0534463078d3c99cf069c68c4a598c1e1baa456c18b0bda339a453c6111a8d22660e385c4912f19d43b8488f86d602f414c488d8f2a1b2c3e98af50f76215c26382870b3a1b8a421c3350e9e1f5a011c02311760024003800510862226444884c88bb11742d448898e4e228a421c005000e002442188858d9a2142421c0230fbb22ec39088a2876b0ed421e402380461f740048007000a1c541be837f1a6601ea3eec0230e2518ae06384d480b7046402d853a8bb715bc299424f8ade1c5a02dc62b063d01662f38d108047008c69a805786fe1c5a011c0570d1a093c01140278bb6357a011c88f00ae1a34122837d0d3608fc1248697115a210c01380590cce008a013c009000e001437786f710a21aac3f74023911e00240038005002e229c40b85cf0b22008c013805b1abe1f4c426888910ae1f740ee86d705620bcc44c86e30a1a2102421c009000a001c38b884310c61b4436b87dd1099210e0048007000a12b469247dd8012001c0028d57002d093e0048007000a093c00b46ab86ea106619e8316849f00240038005049e1b54428424f8e621b3c45940598012001c002827700b20dd43f7405b8c72173c2c88023004e357c3c987d31a1a2224421882705ea16d40f1861503ba225c12784190d55015e03d849100ae1c5a02cc009000e001413b826f0fde223419b831680af01ec02d805909161244442805706ea29640048007000a1f726afc6690b222c22135c23f04d5357627a8bc49ab706146514d5985e6303a692cd2510d1355e39888509aab1a6c03d4d5383720ddc1564d51840618ba6a7c5eb0975353633e8caa9a970a1c2cf84ca9a930dec58944bb859e062c2c585a31032208c554878d0f76217414384bb0dc5351e011802704ce079a3eec53b0fb93516346868b00f534d60048007000a34d26a1c58d0b1e2a322c1c18b0b060a1a6a0c743002d339e1e68ac9050e1b14673425184a2074a69fc7150ae615c41be807a9a7b1c7c00b4be5834e2f9269dc3f117992f2625684f701522f245eb4d398c9e18b269bc3cd03161fe269ac56f0fb934ce2b687dc9a630dd438b4d2f8c86005a696c0ab150b0f3c1e58a849a571cdc00b4d2989e212b45eb8a971731349e24485389a4b15a43ee4bbb831a2eea691c05f00ba198a5f8c4d717e216e2690c3f507ee29ca68fc7bd0d95338625684f719c1347608985389a370ef420a4c5589fa156c62a4d19904e)) (q (ReplayFast.packedGroup 6 0x24545fe8921122a014c3ad408795ce2c740ec4067836a0a9a02ac2f10a3a02c46214053974e24a448a808d011601ac034806d17a6246c029891904fe1a142fd85fd0d721c5448388f90c6e143c36b86d90e02242c66381e1120a2f7c5bd84ba80a7245402985051b45014e033885710ba215458e8aad15ba028448385b10dae242c5d3892917a6246c2c5859700a60234045808700d601a403680550db20bf466380a707d2024c1ff85b507ca199c21c86b90c2618dc0c440a7811a021c21b84310c260f145ed88f88143019c42b8b1d174e24a45e9891b0b1600fc47b891500d601a403686d70db20bf44858cc700a22b240c588f905e6206a033cba71252245437182bf103500fe033891904a200fc2e685cf00fb083448e403f974e24a448a80671232029c12889250e662484411875d1032195c56585890e6e1cec48e8905041a2f8c308860f11fa23e448382c11aee1c1401f85b90cce11ec0eb81d507d608b40c1807d01410b565d389290c862f8448e429d8c8619aa128c0a7155221740338919122a1b3449085130ba2230437140a784a224940538ba112290a2e33f827986ea1c52128c6d7014f165c1288053122a242c28382db123a2e9c494825100ce24642c486cd124223042e886e310ae2c845e9808d010e09e448380a70b420bf41e284390c2623e424e85ee814f2e9c4948bd3123601ac034806d0c6e029c38386130db20c8447c8cc703160a2a13cc9151216141c128806712321624366892111821744371885716422b9c035806900da2e441e686370e0e1b641908cc701522cdc142425192160b6c48e8067123216245d38929124a2e545f0820d0b9a183c6c385a0841b2e9c4948597011a022c35d867f16c1062624e88f88127243425683e900d601a4036890d082a134c1e08d8280cf245403389210126241c106818883b330f4261418980ce24840c48093120e2e9c49480e30b2e24540ec86850eb5028638a83570539019e2b289150312242c2838093120e019c5d3892901421a3c13c8921172617fc48685c3095a094447c84ab11fa0b74060826f05361d545fa4251974e24a4050868f0126241c13c89210bfe170c1f48b9d123a2e4c48687b30312242c03382cd0316179c16a86c704de168c47e882317c61d74128890485ab12b405489150a0e0a1c3d88add09a615643894279974e24a4050868f03122454049890701c6165c37081d9041b17ec3ad41d9811a021c02a85c3164a100429383e5087102860c48093120e2e9c49489151236076449080a111f2180c13f875a83b3165c046808700aa17fc17e8d9d0871028616689150312242c2838093120e17ac57080a08313024c4838ba712522454046808b0da2248439e8ad7123902860c5858b174e24a4046808b17d6168c48e86370d0a17ec35b40938126247448a80a115a905763d880eb8cae316a050cbd9122a1d6c049cba712522e744908685012624542888067011a022c35d86b90bfa18dc47c82d7007e2b84371885710ba2b9c3ac87eb03aa0624075890b17220f3464380a081d7062c36f88fa81272e9c49485e90bca24845ce891c80cf2e9c494819d1756241c03385cd0bca0bb42e2406785aa23f416e89151756241c288819d011a022c32c85cb0b8a0fa42c285fd0bf223e4490819f034600fc371885d10be1fac3c1841f083a125c24c83c700fa03ac03386370d7101f645e807d110202f405c8a7280cf245428886e310be1e0c42a865710ba1d6442b87cd163a00fc5d388bd00fa22040b0815d02be29c4033874b0e921f6c0c480b904f207642d180e90532084410686bf01260c2c1b647b397de368232ccba712521a142c2c91d05b7245439e87371b42248216ac915174e24a416a892117c6241416d86850cb10b6e16a8921174e24a45f18905122a06742e285f90cb10b565d389290f6624141bd8bab120e367c01f82d50bd22454288819d055e02dc16d87810fd203ac39e8585123a107c3428b4485b7367c036806b00d21ecc482819d174e24a41bd82a705b6331c0c582d51756241c2f48b1d164236944808b9f06420cf46878b13124a36142d14b9f974e2e7c4944da5922a09c44438583124a368e36b890a9b3f23e40ce8ba712521ecc482837b16d50b5615882d705aa23e4482837b18352fd61f4840709ae243216ec2b7058a0b7447d4bab833a2eac6cf8bf51241367e5d389290b2e023404380550bfe17142e4868f08020f9417e843897572eac5facba712522d345fa891c969b1a145a64ba79b3e2e9c4904c4584de31126cfcd9f1b431b344924d9f8e4224526cec437077a0f926a4c0dd1a91366e2c485b69b33066c0be4bef8c8624742fc8bee995313c46544d978782104a6cac26f050902260a284d480a302240438051020a040c04b80248acb1b4c47d428b81520a2a05fc0bf0aca13526c9c2df18350286362858d0b1e02842634d91889e14ca6c7c2070c69363636a89169b17046c18e4d898c7a168a6c3c3cd120d3616321891c9b0715646c14c6b895a31aa5c7c5e5171d360e29989109b03046c29c4d7f95ba2e1a5f0c08d011618dc31e8be0973f022c0448b9e9afb0ad443d4d7b87e20f3426985a1163a200a6bcc7d30f7e2a9a6bbc08b010e06740d388f905ea18440f24bdf84de09c45ef88fc9aeb0fa463f4ccf84e6333a6afc1050206) (ReplayFast.packedGroup 6 0x86c21d853b12ed230e4b6827712d523062318450917b0acc5d648ad936e26c44a789b311fe2624465829c910326c40c5894e90fb230c4a648258a7614cc097811c90371394400c7c309cd1fae02e85568fb7026c08e47c3807e1c5c2f787128f671cec4b7475b807e002c5be469f9986284234ec4af030a2a1a34cc6990a7614cc09784690aad1a6623f845f0165178e5ba853b0a6604bc23685568bb30f2c41245cf995e2f32280c1b9054d089e05482c91aa9058601f8203044d022e3668a4102c2022c38a871709221a343ad429385ce0c7c0bd81c881171b34369898501161ecc14989d306fa1402149c7b3064626ec1c3850081171b4c36689850dc21b3c51b85891456173c0eb826f06ae1b444fd85d914920a4c389866704961a2c337813d06fe055c1c4815313a626ec15986f70116283427384ed0a36145c1f4894713ce02a42e98285159a16d2045c2b304de162449188ef116a12b427885e50d961e542ad87bb0f7a2bd450e808b065a0a1414b8537030a063405181ab0a7a0f22149c58902b6178c149866e8bc715641378357124623bc45a8c0906fa26ec4e986f70566178c2f2c4ad09e21d1436583f707ea1ef441245d98dc21b3c3668a370b9e075c36989850da227ec59e815b0bca19bc604837d0bb2274a2f2c6cd0525176659e815b0ab219fc137839705660e3c03c82430c5e18dc43d89670c2230145b185d90bc5173e366838d07161406337868b0e260a4e2b68a1c82c31b3451586d3130a290452781610526268434f85cf0a020dec1c2869c8a031b345208a2b149e058414989a10d3e173c19087550bca1b4c4c287150e2e199c34a85010cde07240ac8c2b055226ec17186988d3f0b9c34f87150e2e0a9c154869502b2159234fc6cd0d3d173e3668a411456293c0b0829313421a7c36786cd146e1b4c4c28967031605845208a2b149e0a4c4d087550bca173c38a87170cce1a54280866f033a07240ac81551b3605ec1548827063e0ac4590880113751d561c586a88bcb1e842f287150d2e1d523d9c37f07121a764e9832313751a6619189d285271b343678a370da227ec3698985052628343d086990d2e1c541be869c8d331b3434c87548f4315c434a87128eab1b3438b8c1d0ae619ba354c6970e290a4e14987170e26092c34a86998cde0dfc34e429389e212b413785cf0b12156417e89e70eaa0fdc1fa86a90f6e1f0c40387790d322f5c64983570526251c38a812b0cce1a5c34a89670cde062c3d0814f0506274c19082f707551aa62ac82fd13ce13c425685cf0b12248c45a8aa90eb22ab43d98bd71926251c55a812b0b6e259c15a818b0d5212723d9c80b0f7a1a641ab87150d2e1a543adc66f0ade287234cc26f124623bc45a8825188a0ad434c475584de2fcc3a284d30cce201c4058715155a1ef41ab8be5188a1a6634c896685fb13c425685cf07e20f3424d8cd5170d058636786cd146e290452785cf1456162436989850da227ec3708a490cd218e40b087150e2e156424886a1048a092411f82fd141a140425684f103ae2fcc3aa83f10bb2279a3aac6d10d9a27ec25686d3130a0c8418b89bb06461d1c4e9894705ee0ea22ecc26f02c6251c0958d7d12cd0bf62ec871682c31b3c3668a37149e29245208a2b0da6261436889fb0dc21a7c0eb8161141a0bf434e470584961a8235fc40309c90bf601f837f06fa19bc2b8871316d2340424584ed0a360afc29d8a1c82c309bc1ab8589095a1d0c4e9837513761bdc36587790f7a2aa462282fd128d039e15984f104de03040548161154e1dfc073469f86f61a763a189d28d3304ac4a342fd99da0bf44b3812b13cd19be01f800d001e002c4284501807e156436886cd13f628342568a410d9e28dc2c482a7055e0b9c37486e705d2259c0248947118e1754280801313ce19ae20a8659886a10dc23383e48bdf055c54f45e5807e0e341c581d5001a003c00588ed16fa1ba415545e3941a17662b48a1c8b0b011c0f34583808e07922b2c249031300fc0c4451f8c7a190c503867f1411125e166849687f712dc1fd416384de058a28ec61f11b1136e3208bba89771a7403c869e895717b445644978bda160a00fc01f0d3110c60198d2087f7141c6664031806231ba0b1c2b717910206040816287db13e41f643bb87760fea20fc491162910762c88bbc86db175443e430b8bb234ea17ec58b171d0bc63448d3e85db1bd460c42dd8d1e172a16dc2df1aa50b5e1208ca085ab121c6cb42bf813633fa13fc03f001a002c007881684a31c4c2fc848d0b8508b601f800d0016003c42d420d969e07620f0c09b1ae1076601f800b001e003444841d793421b344cf41d5807e2c8a0c4c00d165d029e4fd8a5719522832050c54115dd024e1b28c5a811b1504609408b85662ec2036c55d07e2106c66f87e6807f00fc48b86cf172a249401f8d8c80d70e1415340698cde3342029c0130239014605482b7050900fe0458053007e23dc5d38929122a01ac034806d011a24940498cc70b0a2e7410686110c1e246447c8907093a208457a805109de147c28d890b1ad62432028c053011a024c492803f11ee2454050805105ee1cec48240a18da2014a049c6d300a5023636680528117014c16a8da080fb0ad40c58c8315ca2002029c921174e24a402985cd0bc6136c03e40539242)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c5214db38bd21b8c67f83f105a2268c50789491b63035427647e38b161a761e68b1d15ce2e0c165cac91962132c34e84c285371c1c3668a551b6225a414d89d505961f8a6d8c6cd14aa0b3c3f1c6d9130d0a6e23482670bfa08de62584a6828b22cc1a6855302f20dbc08c83a9075a0b840b5402d834e21745568d9b08f6215432b86c3005a0a6c14b823707f205143f14c5798ae2a7429c4daf8d021a0c3ad4dad8d721acc11c82190c1209a2644cc8913a21c8c52a4dab979e27fa490c193124109ee13d878c851f06541474da98ae615c40c44da781aa0b841564da58d1a1c526d1c38b071a003a6d0cd6b0b95367e12d81dc9a4b1a146924d9d881a00ea55ec40f157a0e041c181d89b2f15942e44d8d81b20de41574d8986de0c626c2c1bd05be17f46c24d8791761c1a6c2c5ef1b25360e3988a509af7002c007884a9aef1d6c1554d718d0e1a243ad4d6b881a103c005803a9aab003c005800d10d1354e3a0822c9aa3341c005800d115d35164e18741140134fe0e28b4309d934ee23880629a4717140e2820c9a4312042084d0f8096148c0804d019a5203045c281630a82150c29f8227031a210a67fc5d105721b8a676c4ad0e89225e33b889699bf17f464c434998121c54345875a868f0d241a3806299ab14dc2998113088e018a10fc21f05ad334637b89ac840308040064ccd86760ce40314cc9868a0d0c0314cc386de0a9a65ec6810d06002a01fc03f12ba177c517403f8ba217ac4af4005807e00125bec03f16f916fe01f85be968700fc5a14b1b807e2c6a57cc03f15f12bc601f8af0801b00fc006400b807e002a007c03f001d196e01f865a957b00fc55e4a93807e2a4a5b3c03f16cd2a0e01f8a8296d300fc5b448bb807e22ea459c03f1165012601f8048808b00fc0224a9f807e2a7a031c03f00c5195601f865499771b34527894713ce274c4b3852116f532866508a370d9a28d2650c6d50d9e294a646c4af09622aaa643c5d1031a2b1c10b828298df00fc0c4800b001e003401d85c6969b1a145a685c3080a075261ec5890ba21682613c03f0a9e152c0314be989fe2fa260ec75102121dd260cc58b1b112ff6111819897eb0b941934bef807e003c65d4b89807e15b42b78b8897d71c542b282ae97cb2b2c32b8b8f0d8e0a6a5f1c995034e288a19fc03f067d2f8601f86550c5d2f7e27284ed0a32036a5ecc03f001e32f22f7c03f055617242f785c497a7122c29d8adf0a661f5609787da8ebb1d743988733144d1d76514873714990e663988735139d08d60ad8c2684230ad40d385d50b12062c2d2881910462b2c32b875d0f76366c2dc8297053608d40e98283050e11ec0a282110732048c3b887d4979309240e34bbd802600441f2806103312eee2b68bb194ae1cac5154bad8e5a274a5d5c54b0a712e9e50f86ed14392e8650d8b9f8e7a28625cec6330c5a091410347ef807e0034005800f0fdd2e561218206972732345294b8f834e17842dc4b7b85ea35425b0c015089608225a7c0d7055d2d1634d871a8fb705443ed4b3782b62c8a597c5f30b892c8e0a98536962b044c18e45838c26160a570c4b90b492b5e162896a8f37099c626418f834e06a40c7474d831e1d343cd4ad58442260c128c25113021cf44bc42518442260c128896f0e8225e2463c2590d7109464c48987118e1c5c1288714918f26244c3837f06fa331c4638abe94db162c5364a8786fe0df466349898442260c4a7c72712f1249613b8a6c9217055c04e442f8c6e125435942218da608844bf842f1216260459e8924925311fc664442f8da61b344c28979085e1cdc4c0491585c62402217c6d3085e1b344c2822112fe25e433f8721130d24060ac815b05511ece0dc8b6a885f1b4c366898512361b4c110897f0d9a26144bc89010e2a24544b889290ca210bc3d9803f0c1e056c369822112fe1b44367837506fa331c2468483189a107c1d08267002a1bac1f285211a8924a60ad86d3044225fc316862f0912090c66349158da6240438a890d12fa24542ac86d112e61b3c4bd85f1129e25d2486c5f9120d2406369890b1301231e2b68976885f1b4c4a742218da624a4463890b13020884128c4910d1a2432110c6d3131225d449488c712f21b344c2871502b60884663837d0f65088601f86d31252231c4bc86d112e624542ac890b1302187c36689850d9e25ec246848304a225f42f8890112e2183c35982211a46018c237842f0866148402482670f6526263698929118e253e2b48976918f1b4c485898112521b444b987130e2e1a14345868d198e231c0ab8153095a25d44bb84e709da14ec4a6c51705a924a636989258d9a261448dc91b130d24860db81e291b30f3446c491d838a171248dc72112f124661b289178fa621cc38749158da61b344c286d112e615044bc490d998e15bc4bb490b8da61b344c2873712f1241e0ad85c50b8612340ea49058dce0ea2480c589095a1aec35c85cd0c1e18dc4b884f31af523fe17182a691f30f3427984ad0b122e1c47c880291fb113447dc44f08211c2e1e684f3095a16241f885d311f2200c4138b870e1616d247ccb1d15ce168437d84c291ef0f341f888d98ba620aa465c4ad09e62dda463c24b0cce1b4c36689850d9e25ec59e86850d1621844bf8cc70dde0e240a9838d12da25ac13b8779106e) (ReplayFast.packedGroup 6 0xef4208409b81360372377ca490ce229021cdc8f1058217dc1ab83c50b9a315c0838153073615b438887730dde003c00587ef0cde2124407863d0b16168440c87cb0dbe2b540118b3a8ddf08f437748d79272273c39d8a268ee710a423384a6873714cc3b98a9c85832dd41cd8e0114ca0e6c2fb88d705822ec2702c00b002d379e2818a0097cb214469e884a858317dc1cd8a6517ca235c1808b751bee32241e285cd0c1e18442fc83e307ce012c00780610a7214cc2b384910ab21ae413483a306de1b4c6f381510132376407e82c11ba71c8470289ee97cb235c6ef4bd98e3a2fba46bcb751bee0f142e6838506ea29f467d822d001e002c33783e31092203c31e88d710322b2c39a8bef0c1e17fc30a801717b209fc0d38a9094cb0e6c5ba824b070e08f429c83110e0e2f92159ca65133e0acc4e84a6594be29925f2cc890d722ec21cdcb751bee32241cd8dd31c1e0e445f2889b0a66124470886cd1c37385c53bca77149a38663938a269c2f2944516873d14a9384635c839d0e0d383e5ba8df71c1d374e5ba8df71c222f946e98e159bbe384e3078bb09c232dd4707ca7d1c1b14e444dc00f0016226c1f24e058e4227745118a2111f228021cdcc8917762dd42fb80750496091c11e85391ba610b47028e0d0d721b342e586190db21c1c5fe839b03b9383603a8b750a72014c7024e079c0e1bd437989b49c0f26f437b8a4a80a71c1c36c8351025a014c1f24e0596ea14e42998e051c0e2ec2705c4ad00b1381e47880751ba60d5c1c5837d0ad21d742ff86151b7e21840838e07044222b45dc8b3b0f321b2a703cdef1c0e382639c89c09c0f37bc2568dc58e72270a478c8f113761bdc5244d839b8a360c52a871f14993816125823d19121ae26e9c3e307ce004c44d4c898852119c1f34bbb88460ef41f145f797762cdc0068c890bee16b46e945f799122eec2fb8b37001a0e1c36b8371047a092c00a8e051bae183c35c846707c1381664485f70dae2eec59b800d070e0dc45c94c8997762cdc006824303aa32242d6817c9b071c746c14e038c76381451b4dff847a092c35c4c899bf608f412580750bee00540088c57023a017c36b83e108521bbe35c86a38da21d722fbcbbb002a322437785ad175a374c006811902b614d454e8447040a0f7c31785f70c0e1a8a6e9c2471b3307fc0be4bad870e0e2400646ef99122eec00a83c50b9a0f945ba83e300c20d04299815b001a07540ff8371070e0e046ff8e030c2a183c37786d91b311bbe3778dd3175a293a6e9c71f1ba538165248639149d380e0ad800d070e0dc45c98e018a720c443834dff83fe17fc301817d03361b645c946ef92d2295c5218a4b14a2268c46e81a710322b2c54846ed8dde1bb2644c5ab191137f646486f5137537ee12582430c5d322600a83e516ea017c64446ed8dda295a6d9cdb313f937e6686827713161d0c4ca4c89991237de0ad81530a6932260088c889b830e341c5800c97772eec6e086d714c71b446ef44f994c6279450584f9145137a646e8de91beb1c845104df384e22cea5ddc5ab1775040e0808103026200926f8c5910b6d37be4fb84ad14112f8e5f1895a9bdb27dc4c087a512852ec66ea8bb09bd726ac25689a897772eec03b8b75002200541f2805f1913047429c4be596ea14e25ddcc890da22eea160c9e912d2292c52b8a39141e290c4d1894907e214740d380c105822f9440c4de990c2169428e897f031625825ddcc890dae2eec6ee8dde8ddb1bb43798a489bcf0e8435c4cb7996e291a6f2ca310ce228ba6eec56d157d32265dd80151912183c30283e2991316ac6ee4b9399122e4a6eecbbb002a0f945ba83e300c2119c2fd86131bb9378e5298a2b0e82274a6eec0790a7214cc18a856d092237740be819b1bc31b646efcddf1bb7376c52987271455377e5168a550e66295a6eec1cd06de372a6edc71d0e4228a26e5c2690d712eee6e586d11775376651b88ef124629044b389a1130a084613782109ba3295c506855d145537366e68a029777372c3678dcb1b8200541f28b7507c6018423384230bfe18545dd8dd090c321845188591145d2eee29c83151bb2066c36c8dd51776293a6ecc0791bb137566ea8a510e42289a6ecc17d039a0dbc3668dd79bae2ec65d88a4e9baf374c6eaca770e6e28b26e9ca510e46273a046c08d141d1bbe37686ef1495372e2d58dca811b28b404689fc9ba30d0425d84929b9f282c2ae8a289b97372c36b875c998b28b46628a54966b2cd42d04dcb96ea372a6e6c55d1441372e29c83111b8d372636c875c9b8f1c1c3ae4dc5949e295c3928a529b87282c5018a091062281a6e0c56d0ee614ca6dfca4f13a61d0c51549398e721cdc4e344fd927236fc49b84fd13dd36fe27884f7127924e650089eb0a0e24e23aec75d149e294c39e8a2a9b7b15044e34dbb8dae16ac1f24db985620ae41558cfa9b6f11b41e14db580c6111c5784b158c5e1944549833f162905460a8809b01c1106e1f884ad08361fb43ca435380be01841a94db38a0a28b21b1c36106c629c258fc2d1163d35ee0d286730b6d1f8e0068d7a8b9f16442e744a984ce17f40f2429b8e0e01843668a5513d21b5451c83cd0bd21b644c38a2d0a06082c29e88f31172249c24a84a709521214241848108fe18b452587e30fd2215c20d8db30dc6)) (q (ReplayFast.packedGroup 6 0x11ec1b14d4780521b5c5ba853907ca017c470801102aa1f6c274857900f2351a6a0c3e10dae0f8a5d5c53316fb1b5c5ba4ad995b21c3a52fc1c5055d1cc60058b7d03120aba388ca29128a141c4fc45db94be0acc4b5442993760d944d043e1820a377a1c8c18b1309041606f810500521b5c38b8da516ea15bc2b68e0c805315340144105820a10a406f8de30e2e09b4188c68d0583097c35c426d8ada15bc1e9425d8016047211ecd350d1a15943ad82ae820b037c5898cdd07c20f8c30e805f08ce11b45d58a7d0bb60474005868d04ba1ae206fc5ab0582133411e87310e220e441df8105058211b41f3860f0c2a09b4188805d01bd0c464598bb084db00541c383751c5609b429d812f062a0c4403182290da6065a628cd071a8208b2398c5ab058211b426683e48733181430783e0820b16ac160810518a20e62388c3bf0c6637ec53583150a76056c3884399858211b41f3842b020a38741de823d0a7a0f142e683991c360e141ba8e2714b61b6456a82b30e6220c420f8d44873308f40828d8306ea0e62715c3870ada003a714c997057225ea082c2c1020a153411e8e291bbd041670e83bf047a0b0471888b3020a35260fe8632820b38c411e82c111660d0c2a9846d07ce184c2fd842d0856322470e83bd077e00541c8810506e233d400786d90922065c29d83151c6504167158dff1c5e0e4c00a8013070605b436c8025020a0bfc6a44e33845237fc3578493001d38c611e8e1d077e0ef46448ddf1c570e1c1c4800f0ada1a2c2494e1d858238742a68e2b1bbd0e460ad83909c5f38bc1c9815702b613aa717c38309ca159c49cc00d127138b62b48e27153e1c4a715c2c11c3a153411e8e2986ea378e6f18e2913a21cec5144e298e661cd44e34e278ad2139270ec2c11c2b16ac0144e0f82ae1d6a6fcc7330cdd37de4268dbf915e213a305c013089e182a11ec5ab047929465288dbf144e1cb44e34dbf8e561cbc4e74a51945a29443a189d49acf25a44c38cd7129131264fd84ad14192f3e4fc8a0b13ca13cc55cc9f91372291c5058a3f130612b45e7859104e233ca531c07714c50c2e52489e7141a29041858a4e906328a4526874313a11cc64fb89ef0e86270220fcab9179d0e661cc8a53149a1ce44e843998732274c39f8a4e847b0b0411e883102b614ac712841f14d61c46248800e883f08f416088310a5638940ad841f184e31242a6846d07c210a43888bb10a9a056c2b6873097b334ac33747118c1e377c0ad87110ada33d45ec838e883f00a400a841f001d31260fd8c49001920c616084cd1061344600687318cde002c3984c518a9a1d72192c32b064a25ba5ecc38d071619bc0058e0e847b0b04266823c97ab2e54515872f13a52e563918721138d29fe2a68dde94c701e41ca43d991ae36fa1e9c66f1c562e221c8c07702a62a7429d423d85820f145ba8bbb191200a400983d307b214ec36685cd14c6056c459823d001e0e442488cf51c3508f6125823d0d72386a531c15b116614f438885690ada003c6d181d5048608f41be85cb10c21c0c36c822902fe2b543668a5b0566298c4fc8a35141612b43fc4a639a8a1b8c42b8b1d15ce16945e789f087b30b0423683e7005232245dd8b75078a0f6470a483196ea00a4009860b87a614ea2fbca25106228821ecc8f100260f4c2e6853b02b61c442b4856d03aa003c6d185cb047a0df443086b91c06235c4dd8a37149e27ec50684ad1bf10f4e097815302390b062d58a630dae2e545318b3707b229fc7148e23058217dc30583d3109621446888dde8c1733743054b9594c62cdc1ec8a7f1c520b041ba87110ada08b453586d71a0e2c8e39d866e94ff298c59b83d9058217dc6c88a950a6601c40398cdd0dae19bc53f884b0e3e005c3078bd894ff17dc16083d9152a36440388073166e1b5c3378cd503fa0dd4317867f11ad298e1ec82c116ea182e31983150a710f6653f86d514fe182c1ec85f7166e0b046fd8b23083e002c4288a630c162cdc1608a7f1bf617dc1ec8b23083e002c388862f0ee6341c10382190d7234aa591cdfb0a6e14cc628811d089a01745ca86d70c5e2144591884b0e3a21343028bd496473144299844d0cfe1cc600b87371a0d182e1608a7f1bf617dc591815b083e003c0058df70c16181c00b87310daa19ba398c15b00161cc45f74b23858229fc6fd85f71b2237dc30586071646314436a8d6698a331440054d6790a2359c4264df79c3a389c1ef4a7f858217dc6fb86d70bee0b046fb8a631c5217dc1608df7166e29fc007800b0cde1b44707ce0f17dd38ae0078e0e9c5337ec1604df796ea37dc7128e29083e14ca714cb751c19389e0308b9c9c4b092c3164e01952a38042994e23801612246c04e2189da139428d82be87370e6c4fe4e1d88c20efc1ef4e0f8e66341a1eaccf3179d0c264dc898304e20c221cdc9e909e6283a160c5ab0581041607f82a102090b06160839b0dae0f541ba8a629baf1c8442743d585820e6c2fb8c570236380418886d702260c5459b8e0f1c3a0e4c11e807107aa018c1148b931bae184436f81969c3f19c43874e1d870e29f4007866f045a384639d884e9c1f0e143688b929c032a741df807287370b0436b839a910322044b64b3b93460ae44c34a6587e220aa1cdc39b14c60b0249cc567001e002c47640dd8846) (ReplayFast.packedGroup 6 0x3c6f187730621095e0fa825686bf267c1af89d087c714244ee4399895a2e1a0edc1f503b608a206ec769188234f4007409b81be026c36680dd0a6611841cc871717610376029809b0d9a2e7406f83c501ba32046c08769085a15b42b48423001a07fc60483e3062d14c64c08a27141227dc706899d1a52250a211c84910a2213c43487370846005a216c09b0d9a2ec4216809a87b737641ed88a91bd10f6e3908a2517c6239c51140ff90a2375c42540dd81be014c1ed80ff01ba1c5442788510cfe34aa07fc09b01fe10b6302860f1c610f8e2d58e331c7a1b4411183e30c2a066a211c5cd0c0a183c2fc880f108e205c38a863d07e2199c41543e191da233207fc0df00a60f6c07f8d8117c903fe2d5809b0da22dd204dc053013603fc6e3875d0daa108a07fc0df00a6026c1f080ff084705442308b750dae33346f140ff81be014c04d83e10daa03fc0a88b9308c233321f0cc250e0e0f8454a884d10a21c7444d884a87c330941f08d811c690f86298831887b70d042988e1482a314e4189863281ff3104029867f0c5e1dcc0fe8db50676351a06ec56f02362034711409b80a62e742d5885b01ba03fc640876901361c1c1a1833d0dae0f8c64486130336384c03c84911b95026e04d8dde81ff026c29984611b76377a06ec09b00a6360c52887068137216c0298a9d0232026c06e856d1812003206ec0df07c1026e0298a9d0226046442d80110b5603745ce80df078a173430c8617085610b42118e2707c215b400681ff062e1d741a186ab00c605b41ed80250136054407f8ad5056617dc418485b80a638046408d81109a228c4258ddf0e521c1c19e885a9147014c2d580df1c0232046c08b9d108a14e4089807300e200d401b87690ab215a4434826d0e0e1b5c5f58321067a0f8c431802510a6058c0b6842b1c751d2624184910d71037602980df01ba311c34985ab0e92228c102800d16fb046418f47498bf617f43a448a381ba2eec2d5805318ae228c5be8d8098af03746c18bbb81be35ca06ec5ab01ba17ec1f180df162616f636b8dde81bb014c06f85bd18ae046408d80dd1775366624684910b952eee36b8d8281bb0f842b4856d01ba37dc006869b011d16f62d58053173a037c1f283e316ea2eec03086031b021da4299819b0b7a228c6cc84911b06172c6158a51867a29426cccd99038200322dec56d1bee36642de808e9c7f07e40be4b39924e23cc51c8969130e08444d1430b95d62ce41854e3d8e2e1c542b68bfb0d41076e0ed824c87230e444b34e0d9c1a27da71dc0ff10813856102831e973b1b7c5ce48a3909a228c00b4b9d9c2a1b4c5ce4e398a8227d271bca370e6628825cec6d9173a377a709c00d1b322fec11d86b8973b037c0298e130db2360471a8a7d173a00340ff8317066e378a71ac84d10a21ccc4274d999b320032717c67f1b69384e2d58b7480a7014c3668e129c3b17e45d848d180f22342709c0530da216ac70e80531c260f8a70ece2f1c3938ce2fa85ff1c631b441f14e2f8d9a014a70ec0530da23872456c8ad12d938ae4d7873b134925f6517895f1396220c4be4e1d81be014c2d583e507c6017c030860f0c2a0f6436987170e2a0d4c2b7826b07520eb417b816a8ff312b427887f89bcf31b44ec8de713d51c6e38d8a0c9c1b293c2a08a2680a716ac029406d9452279427c806d14150aee0d382ba95d729045068a4f14562bac4f34ded895a32ba6b4ca49140e28946b489f49aff06243ad82ac8737290c4fe89e90736283c64f84c71afe1fda6e1c9bb135e15044d44dad9b9e29526b2c721135d327e64f89fc9a8f36b43174d4184c20eb2620c44d1ac9095e12b8228800f00dc01c8006953b14dc29c856d15392ef65118b0513b92a265448a26975727bc50089790f4a24f25cec56f01be1c5a44dc67f0e3104b60968c408e3728042a089ea83bb0ea41d682f31841075e13b899e811f07645db889080a71c6c014805316fa1da2029c0530e361b5c0474097812e00da047c02907ca2dd402f80610a7204740088b9c80a71c6c0148bab011e037c2e6889b0c2e186421686d707ca2dd402f85391c36047436b85590df20f142b6856904ba1b6404d8bbd15aa1c1c02987150642096c12481dd05620bcc2fb81d7141635044fc45f794b61b8c42b8b1d15ce370c6f6873d0bed35060b189449137226c0478e1a91371c6c0148bab0ada2a7429c86d7113634140294d3d8c5a09143194cdd85720b444974bdb801619bc0068d3d0fc51cc650689fb130a1e944a34117822e01ba04dc73103720a9c15782e501351c6e047875c87c31c6c1f08532931312b468649518d361c521f0c48b1539023e1f08029011e1b5c1f28b7500be14cc29c87690c5a32f44704201840218ba461c1fb0c651d2666e861d0cfa18b223dc87d05320d644e48951110e25ba1b1ca0d14822e1c4f341059772230a047c3e100522eac6a0842b0dae0f945ba853900be23842fd808f020a218430984230ab2381c06f83c50b9a351c1b1847b14b61b643a48983116223ac48f89b912ca28a44cf8a3f141627e45dc82b506ca17923a4cc5f0dc6215c58e8727131228845ed895a88f71f6c2744363924e22e44798a39137a29545218969134627f46d98277034e0b0c371885710ba215458e87d3155a195c2d284af0ebe366c14b81830e92))) (q (q (ReplayFast.packedGroup 6 0x26e5fa8d15062e14a4297809b09c90b2e138818505962e943e94bd19a26116a1a1c34310792e4e5e88b911592150c5c943c393ba25e45dd83cd07852e361ab835b06ca27445c6899e977f22cc2a8864f177d0f0e58e87d31ab616921a1c2630c9e2ce41a183c2977f33d41df84a6977726bc1388978973b07dc5f04b93842a31d25c6c8bb05be2d2a528cccd14a121360dc818885970f3458e8ae705951f1626584c301562e8a1e1c1fd1b1606444264229877e0034341820083f7113c1e187c515e106460c881fb04512e1e223834096eb218c2a0884e92171abc485800a9673113c1df83e704a92a96089853a953b044c29b4a8b82361abc58b831f0ad6080c0054a8994d6065a33cc67907ee16d253fce2502a61332535c37106e61332392c44f0e49294618c8317022624124e7c6f51a1106960d2867b1b3524160fe8062907b22cc66a483b867a1c1a3b6c2cf0c9620ec41e876d0156333c5c6828691ff062c60c40d781ae23e61ff803a91c313b421384e6919b25cc15c898e918f26842148aa491530cac1388306914f041451f8a4712ca260c4cf89b9056a1f1c0d3836517fd0d7e1af8a549147279c4eb854113b9205e36a8dde8fd70c7c126811900191eb66fd815b09991c961ff83c28d5f046c54a8d15063214ec613813b08c6155a2a6cd150a9916ae19c8c2b1c7d15360028318899b002c5f7442b9bf630c21f3cdfb02c10f9616a84ec82c31a0c0b043e3801e1d6c6b643bf889a1a0431642738ee21eb41294181830209cc0d0876a84d7112400741f580c21faa0edc8170a0a0f8a06fc95b144a1f1c4ca409b8a76046c0fc81f50076102412a4053947e107452340298052037c38b805303b6026c236826b0a9a38720edc02901be1c5c0ed4255801e046429d41db80a6026c2368ddf0a9a16ac1f385fb1c35014e01480df0e2e014c266809b08da1c92029c02901be1c5c26685ab16ea026c23683e50052228c29d85531166004c06f81db023a052402986190d5622ec6a04053899a16ac5ba809b08da0f9401488a30a76004c2a981db023a052403a80771166037c12a8a6b15161abc10e805284ab32243528cf50d55076e26685ab16ea026c23683e50052228c29d88b3191233bc06f83431a9204641df86190976124c007825503b50efe26685ab013611b401488a311660d0c18086f907ce10ac677853d01be0f142e686130db2139418b8a5b04321aac0a283a905622b541df88a71672290a1dfc8eb123e28fc4b283bf1469229e39389ef083e2802451c4cd0b5600a42f1489b99ee018a3b9c957140a281c4c881a71be11336266809a8beb1624582442d807600dc27543db84ca2a2c10e81dc832f33340fe8c25032e0994666822884d717d42ff83e68053026c236802907b610b406f87730b560f9c30a86cd0aae0f6402e8135027609aa3b9c09b08da00a41ed8725885a186e3668bb0885b181430783e687b71b440144337999a0c6a06ec9a712a627844c682bb137d00a606e809b066e154c459802908da037c36a83db1c36108e2b6856f12a2003a1edc61907b628a4526874313a209841ef43db87b6385c2b6856f001e09541de83df91760eb46ac83a887b71c9470c43d790620ef6544874104b31cf44e740dd81360cdc2a988b301ba00a41de846d01be0f5c1ed830b04b21aac36a83df08560f9a1efc8bb075a0ea460780f109d10f6e1eb809b066e22cc23680df0d5622ec13283ad0e92332a1ebc09b066e22cc014856d0ade1dcc007868d118d0efe108899e866f00a419b8dde81bb026c2a6802901ba0cde2b7842281bb29fc04d4053875a1aaa014c09b01be014c06e85ab0051037623680dd07ca0f7c303875c81bb14b468a8c268137026c1df842d0d9a0374299423f90d2261206ec3db01360efc06e842d0026037c11f8337153a15bc47088a700ba04a42d583d70c2a0f64135c3ad04d61c521ebca9d11c2017c36883e6866f0f6c5d8430b8ace15ac007423f87b6026c1df80dd085a037c1e285cd0a721da40898bb107b21c542b685690cce003c1eb833712a208fc70188610da2186c0ee861506660c846f3830b10f6168440c882115522b2c57a886d1ad22efc38d8541177921ee5108737146521a64f389fb12ce28dc5158497128d186e1eb8015032e186c1e88256905738e45124337866e0bbc2d6c31704720ea21ebc5ad07ae095e666825700c50f6e1ed842d0c1e181404d83bf00261b441f3805f11c214e21edc42d0d9a026c1df876910560f6c42dcbd510a3295c516873b13a90f6e216860510a2026c1df80dd0ed220ac37685f90c1e156406f83c50b9a0f6c4fe8a4b14ae27a45168a391486237431e854111f22aa4507886d0ace1bf4007832104be24121edc42d0c22181404d80150c1e21443698c89077e1da441580dd060217e406f83c50b9a216c2b3800f04be1b9c35c8565054e0f6a42dc3010ab215e403c81c91ba623fc6ec48518da210b2415c56d1812003a230c2b504de21ea216c09b077e14cc04d83bf0026118421685390ed2229c383481793ae143c4f7472997ae24f2230c09b077e037c29c8769022610b42d58707067a1aac2b68715001e1a6c23046ab8bee29544e8872f145117de2fb87290e4e271a2fbca2d0e822752230cda50c2e0f4403183430e0d10b604d83bf0ed2377c211c75d0ada) (ReplayFast.packedGroup 6 0x24430e89e501361c3c1ab8365133e0b7c5b589011099026e28183cd10ea21cc40e84db05961692048c0df102e377c03680530d5622ec381833d069605443808029069a173430984a50336229c2398443012223442bc86a512020e9435c40918ad6133412f8dff0d7215945fd8b4f00e101b602983211bbe205c06f8a35147e173435586d706960cf41a6834f15aa1c0c4fc89b9000a14cc0a886f50fb6291c3388a290122279416a83cd09da2f3c2c0806c812319c413886f513f2162448f88b10b9a184c47089651b9e282c52d818b095a33b43e9878d07ee0fd4401882710e61ec426a88e70e1e0a24048842080a7377c40b80df146a28fc2c485cd0dae27e435586d915aa026c2ac83db0e0e054431b865f1506291c3798671054226e402989650c262e344f2870f079a2cd2029c271147e291c33886f30b12247c458849d103221bc5658ab70f1a1c3c02988e70c4612c4257836908ee00c2150c1130a72122415043db8db217342a888b30aa614ac29686ff04ca1d2415083db0afe13341fd88a70c260f7c2538dfe8aff056c64543fb899a0ddc1d683a905c222221edcd3d0f5a322c26642a194d60c6204dcddf01be28fc40b8a350b121b5c35586d915aa27e448f88eb0b9a026c4dc86f504e20a8438381510a6618dc5418a470876047c3388623106a20743c988d30b4612c400f42a18136037c6ef8a3f102e28d42c486d70d5628a436c8ad513f2247c47588b10b9a14f4459820b04ca0f6c52382a10c3a27942818ba50d3a209c02983e909ca13b429480f305e60ec2150ca3f148e19c429e89b904e21bd451489f90b12247c45885cd0c26259445383fb0542373c5058ab919da12b41e583f70fa61e3441388730fee239c3878cb108430da401842a191c22d5c06a888907620a841d643db9bbe22cc10580df147e205c51a86d70d561bfc2a9853d0db22b5404d89b904e21bd44fc86f90c3e0efc210857f0c3a27945d284ed05aa104c29d8a7f07b515fe51489f90b12247c45886a70b9a184c4b2818b11c2282c52d87f9095a0f3c3bc878d15521fdc24e8bc50c9602ac639442184ca2d5c6d78b9d0eb5026e6ef809b06871c1c54e8a828137037c51f88171bbe28d42c486d70d560d0c52386710de628a436c8ad513f2247c47588b10b9a14f4459820b04ca05144cf860b12ca184c4f283cd0a062e9434e809b0fd2209c439805311ce1c3c1f483ef0356158c2bf84e50eea1084294876301c60102305c26f0de616240c582b50f8e16f6260882686871b643278151077e20f41a1855115110f0e1218318845f09c43c641ad88762e8a0a7c7bf052d037e2de8727102e173406f8af30ab2377c3558a21144627bc4e788a11226237c36c858915aa054451286710c160c8419e8701177626bc358895b0c26099c0ed89dd0e92064449e82f3035a0d5c1b283af132a053c1938578835b27741e689cf0b122eec35889af11be2284387887510e6207441487570f9a0f0c2d28d9b19fe0c1c3cf8185045e06b2358c18b059e0a0c26087b70f62215c554878d15c21b8a305c151144a1b644e787070c6e1ac4305895b0c2627745c88bbf103210ec43785390e1e0d5c0ee460b8c6e353c3928bbb04de36244ca41518c9e0efc30587070a721da40a88d3d069e09725eac85719fd2bce06f88170e4e17346ef86ab1442288c4f789cf0db2162456a85370a6610ec3058a250ce22bcc4ee82d5177e18dc383833d069e2eec3ed84ed140237b45de4bbf97222e8e3118ab710312bce299860b144a14dc36c89ef0b9a184c4ad818b059e1c94383833d069e2eec3ed84c111c2215c52d86e28e4b18dc5418d4f02262eea305c64f088e361a108c4ad131d07ee26088568323064458f8abb09b506462c4827101522c7c168888d10ae2c745908b83191e00245d140df902e1c9c2e681910a5614b46ef85511166154c33086d90d56288451189790052099445d874904222eec06f861307be129c0ad8dff032d037e2c489cf13de256c0c582cf0982209c42b86e309de296c286856b127a07ec51280df083a035457941fb9a7a07ec6834211863208d41b88197801e341a0c8c53d102e1c9c2e68197042218746ef85511166082c13186d90d56076c5108a2313de2774450891311be25e445d8589079a1c7449e82f307520ec40a68191144a19c434e882710ae2c142da8cff14020fa46d889948323154445d88b304c619845df81910c1632f44274211832e205c39385cd0c26377c2a888b30cc21b64355895b1442288c4f789cf12f22eec0148265117616240c582cf0982209c42b86e309de296c286821109ce24f406a80de89832c7459084c10fa508464f784ef14b614342738725127a033c5ab8229006d065e29e88170e4e17340cb8861042218746ef88b30416098c36c86ab03b628845128a2313de2774450891311be25e40a28995168333fc34e88568e3b2c7c0548b4110ad084640b871d0e4e065c43083010b9a184c6ef88b30db21aac4ad8a21144627bc4e7891311be25e41328145059e037c4ca8827155a0844137885d0fa612e43714197902e065c30e8ddf0aa222cc3278cc904c607f459c81911b16213a0cbc6131bbe1544459864f19921b640fe86ab1672065c6c5884f063a054c1144ba59b9e17c4505409b8aa23324459826306ae026c1af81dd0a99)) (q (ReplayFast.packedGroup 6 0x1de43c68ce3155a215440186e305860da44a944ff92aa275c16184d109fe1b8a27cc3db0e6a10c21e3c75d0c12218401483fb008212cc25a83c714921ccc51244b593761ccc4d744b394461ccc52043c78c26378c13387ad09f223c42e683c7141a26844f387130cce1a2c582866f10962ab442e86e305620b141d78167128d0f1e309860909f207442e687331442228446f8913140227744ca863d04ee0f1c25984b50e26199c5828827155a2c74419885d158e189467f81eb03e21d321f6ca2f13e628144f083ed133110c65a8834f0e2e37741c6822c87db18f41e6827713110f1e1f884ff0c7a338c6868803104e0f1c5f4847d156a2caa1b4c3f10b722fa20b8c8e3059501064788029137228fc5238a530eba01044b281710db628d431e8de316a2267c3a486df1305060e15a898282e301044b2802907f6282c51f859114a626e42e689f9095a05c451a81830cce1a2c1b4899f04ee2c220c1c63d0b22247c45887c70e32267c1ab8277034e338c3bc87bf104e2aa414f8d7b16562b1c06380c5030610c20b8c02907f6282c51f89b90c0e27941f88ddd06d2267c13b8caf171d010601483fb141628fc2c88a531372247c47588b10b9a0744309860913ca28d41f8863d1452378c3d68b51133e09dc38986670d1617d453284cd104e20b41e3813d163a20cc3e987ed0f2e2b1c31284b502e207bc3368a8d0eea1d841f68c5500811c1645487048f3b14cc3ea853a831f1fcc3ce818e94d70df41bf84cc92d7324450548c3947a37bc52288c3130125862458450857728ec4e6899b05762582497c995131e25ac5cc892e91c701dc03a86a09187164411748a9891e2f4a453c59111c5217e125837f0fde09fc007800d1aaa002c67d86f110c6203c13b84ad0b121e32426c00b001a34bc40747019bde1c044ce484b86fa0dfc337483d84c20e9a415c9bb13f628344d084ad04ee1e32400c9fb141a345c4c247c78e061c523d6c68d06fa1c6212ec3f104b90da61a78717071a13321a7c38b0e2d097615d8aaf171d081e1c486af00dd080633f864d069e0da431782011a8e33d4188820682930524094825c8ed31bc445445b9852a16e23b1c6f70e011d5e3278dfa8bb300a4381899f06ae0fec36b85cd167a0d4429e86d913060acc52d8a3f0b12282c4fc84ad137209dc52386f70fa6209c40187bf123e23ac4588ab908fa17623a4c277065635f2392ca93077d1c0e1c6838b1bba1332117c6f7045d1c0613b87d28d630df46d244738b9a1c5c389837f08e5134642a865710ba2ab442b82c3034e09dc26846ad93f613d45064349870a0d245f54513801a003c40743fb8ad2144c1fd44838906277a34ec01308a116064158a488a270d0c4708ddd0e2e1a347074483945e27c41cc8a02869b22cc330834c88e7199c346827f001a002c0078d55108e17d4407445393e627ac2fa89d6871f01dc03c868b071e1c62210c25d001e2f021a8cddd0e261c5c356868d0e0e1b641a88533166e09ac22843fb8ad20d0c6ee87170d1a0f541f143db9bba0f6a1efc4ef14b6389c2b4880087b71c4c38b868d071a19ba1eac56902ae054c29d88e107c90e9617983ae87370e1c57c807086d32cf42b684a6869f017c0308e2e869b22cc2a88263094e1ae21a1c5690e250b2e1bf856f0e310a6e1c48bad001e002c431402980520a6c70b42a186420cf4142827113790a6e0148a7685031624563801f0b4109ee289850d13dd08a629f84ca830322cc13083a88137046c03940538dea3192016c1b31b3d00a640b85cd0052290c52a8a390b12014c2ac8ddf005a184c4f486ab04ce1b5c36c89fd1b66261c0c085670ad61f8c0c889bd0136215c3718b1f05622cec4a48377064d026e51689e90df223cc45c89270d4e2c745c886370452114c5c184a70136292a114cb1d1592063457382cb0dee2e4a0c8c33d06e2077418c418193d227f41e68a430b12283c1cd839910061e5c58e885f1592037e14086e281371a0c35c4053902e00a451c8a430b12295447988b9124e17343558ddf0dae1b644fe8987145a1414016861304ce27a41e68053137a09c406f85330a6e054416a8e07149606444a482f3028a22ec1a7870108be1f6c35c84ed0cce283c64f809b07e215ec5f941458e0e0ec40b48a8281bf1b644c389bd04e227a413386d713fa28b4282853d11661c0c37f871d0536252467a82f316960ec46ff81670fc62a7c340848b1c0e2d6c04d40538db2261c36b89fd0b9a0cf40298a4b0686162447988b9124e14f4459814504162d044d1402d805229546ef86ab0dae27f451685050db2261c37c88171472290c2c488f31172249c35385cd0c3a25a420b818b059e1b8c42b8855163a2c8424e85a50c6e0f3c1e5802d01be26f40c38a8f0eda07c40c040df867a0dbc3838317116608640a2402d947225a40c58a430b12215c58e85a50796217455688f31172249c4d1875f04de00b4260409b93fa283c64f83d4812331e413d8a8c80db19445c340538c9e014c59c88b300da07f418e406d8a5e046c461884a80a72a546c8884b040a309418e815302262a4c11440299bbe014c03686ab11761c0c38080290122122424184728123037c51f8817146a16246ef806d00a61aac36b88bb0e060cf44dc834b15aa0544523867114521bd422989f90ab2247c47588b10b9a) (ReplayFast.packedGroup 6 0x28246f789e313021bc42fa8271195d186629b853305aa388230bca0913ee28cc46589e28c1b20044a3460988e21992303c18b01522b3a302c5891bfa12b467945db93fa283c3ff894887ab2da438b871310fe0dfc1be8695001a38121b4c71706d21c4c1ea87a104960f8a2ecc51711c21f0c2724581879a27a228fc0331761126e268873913910bf617e8739137d0bf632183cd14ca371210ac05710be003c006800b1032005c4238bcb10c501a65158a0d09e212b42c48a4f124623bc45a89e7079a0fc424d82fd15d62ba42ad855f0fd21f9c58e8acb159216842fa821500d1147638b87130d2a212a289c963133a1c0467344ff985e27ba268c7170e260df41bf869508ab002c2894087936e1cdc4d74033810e29040198b3d07db290c3908a22869f1c84521408780821b44020860500662cf40438a390c1e27a44fe83cd0b12295c4de861112d2173451685410862261c138832b0316125c56987f912920ad45078cb31345021e02086d1008218140438a370b1227ec0208605146e183c4f389bb00662cf46fe86110b9a10c44c283ed04e212b44348a0d0a360d3a1f6c985072209c41f644318da60102043c0410da2021a1fdc2cd15a50fb63c6881915910f6e0bb8038810f01040198b3d0c22183c04385890e42256c4ee89ef135e1c2c50086d3069e246c5dd851b06562b4c166893c869f0d3c2734087808218146fa403380821b440438033076b288c521838f8e422902019c08710b6021c020860510c2184430785cd006626ec52b8a4913f6279c51586ef0a060e3c6e88c6b14190e3e4fd8a3712ce295c1c789a10c1608821c7c5bf0da626141388868806701043028087006602166fa8a3880670104043860f06a2173402086050c22021c307838f187221841e683b511e21a9c0198721144900ce1e6863d0ce2147446c8819104200cc1f483ef07d62b2c55b87ed09ca239c10d86250e4213bc28d817312b622844d7808512790ed60208605010e23c42e689bd11ca23745168aa90a8221b437e832b04410e3e61c834d06a327a439089dc869b379c43083511472280c1a68dcd18d50d461e68351071e281c51285810aba17c21c7c63d0ce229943908a0086a3023440f88dc81231c844fe4085990a024422a87f501090d3e27282d50f390d366f28a38810f0104368808684bb288c520873b1395037639d89be810f0104389868d0e2e37741fd86110c0a183c2e6834f010e0f6c218838d1b82368c0058e10810f379c33380dd0e36021a06ec34d1bce218447880dd0d9209744da89a91376269c4d88dc30c7a2dda1a7cb5106fe212c1a68d55001a002c0078b75108e203c42488630c7a232a12ec25d04ee26844cb898d182a0f34532434d90c223c44d98a3b07da2902043c66713b228344f58a030ee6147c1e68087104d037606e84ad04ba37aa06ec7790d962ab43de8b0501b909764e089d7131e09744aa40418052010412ccb3d04b22934514874313a20b2e38987170d2a29aa12ccb3d071e096438987170d2e1a54108c37f001a002c0078dbe831f1c646f187ad0596212c006800b001e213c39984cc8083010436b818f04221b5430c4211808200a41a6860706a2010436b834d0c0e218401483fb14b6063c2e6834f076a351436c82d3020a1b8c42b8b21057608444be42bb935e1d044d2421190aa195c42b82bb0dee134410887d2876b1b5c3d686d9157e1c5c62f837f0dc609fc67d800d0016003c3f78d5509a21bdc424434d80821b5c0c786d50c39063e02080290b9a0d34309860d06d221841ef818f116223ac48f89b9147e291c4fc8a0b146a293451486f7095a18e43a189d116a2267c13b87790fa6173c6868aad106e200c1fb83f5079e2a4445381ab156a0ed426a87f30abe1d4a0c7c36908e60e3c12c818f147a1cf4511438f8e7e1d04513425984b2271a0c7c3c70dee21845a884f9031e0e3c39e8a0089f3267439e899488e726dc39e89ae831f0f1c37b818e878f291439e8a24831f21841c7873d144a288431c818e871f1c04519885719fe1b644c0418f84ee289c5128a2113de19a425687790f1a34342e78aa9155a20dc42a83cf07ee2b1c54888a7158a33fc1da81eb031d0d36020834d0daa185a1b4c7130e0a1c5a1a6c041005218241a68351946a1c5c2ec87ad06fe2afc266434d8052010430481db069e0d441a68a230e82272a1a7c34f08622afc38b8741071a368c683434d805201041fd860906a20d346a243518f5a0da455f871706fe33ea1a6c0290082182443085cd06a20e3c1a686d90cce176c371885d155a2ef45828741137d0da61fd85cd0db22b5455f82b90dc62b8c23940418052173447880410eba0fec27c83c706d21b6c30384b3096a16e435684ff14ba13ec515895b144a18f43a486df113d1b6e1b4802900821d7427c83c70db61872356ca0d0e6628022dcc9a10e66265227fc4ff0e661cd452444ff92b616e45124369805201043ae84f9078e0fec47885cd06d2181c43084ff1366257c4f98a0513320b0c25684f5124913fe43086ad0e6623c452d895b096a265427f8a0089a309dc42b84d119e21f4a1b4c0410b9a00a43ae83fb09f20f1c356873311e228944d78a2314020da44ca46ad91e226ec5068a4114921ab44d0873592ce16e62c884ff8586134437143698b2209dc27f84ad09ea))))) (q (q (q (ReplayFast.packedGroup 6 0x6a42ad857b03d60f2228fc7030e2d0efe32683be89ff139c4a684ec81af145c27380d709c913462ed8986893717845114237846e1af201ec6cd0d9e00f2229c7130e2e3774346815c887315940f2442f938e2de449e441b8a3a26ba1f2c7bf18890f5617c86ea865f27bc39d89c085df1b4c4c2408789e612b42c48086857b09dc15e8bae823b0b343ee4087995e106a01ec03d011600f419787130cce2d4408e808705620bbc17a88ad10f60f9439b8643144625e41ea899487cb28f44c0899d12c6162444385d5159a2dfa1eac74912b5021e08e8087023a21ec27f8027007a0cbc375842f0a42178c11086f106560f9440c886507aa288c5138bcb13b910be08e8087023a13fc01e832f16a21b4c08285e304421bc419583e510ca1ec41ea899500a224f21eac7370a820f5470186fc87cb1bc401382210dd61c5c1be83570e262d443e58df3020e14ec245815d10bd0cbe08e83d882bb145c1f1815302ae0f9429d412d91e21cec4e085410259047601e87130d1a199c59e886111e2377438b86d30442022c072815302ae0dfc1c6853b0a6e041421d853d08c625841e08adf023a04b439d832f14422ecc512412d934a27244e6832517650476435886d0f2620dc08e84ad1406086c503411d93e2086c4fa40e58016003c412896100be118c08e8536807b00f45d840918a42011c2f18699087100f642d84d10da600f415882f505c60bdc1da8091145628844d78a2d12f2256c4ca8be3110e02fe1b2815c8123041404880bf09ce0afc29b40bf8a2e147a048c09108a6150424d403d89a21b4c1cb80270dd613bc09686051456228446f8913144227bc4d78a23145a342c4bc8a0117760cac2c484ad00a61e343c08803104e1fdc3d8860b0a8e151420d88a30a4224f45d580a9017e335c144895b02fe063400f826703ce1d2c05d803d0f1e0594072441b895a16243bc8aa9079a174c2fa841b0b42199c217460b92f2345c3858aa28c0b13440968605076904b601386eb0a2e14dc299861905aa13b406c87db00be017409683770eb61134245847f0cc61aca303c2b70bc9181601386eb09de134436986e1044214dc3028dc30e3609c430585211842181c4778923194227ec52b89470b12150c2568dfd0152014c3c688030fee1ec405387a50176007c5c28b71059a099c4b3460b8e36228c1f88607194227ec52b8dd10b1237f467646078a820242302c2210dd61b8430380910c1626ec6508a57141a183413886048c1708844648721137a28e45078c9f129209c42c48cf31a2d181e11084ef0dc21484048860b0c0e3282305c8c90e4226f451c8c9f13d209c430544d189a2216a303ca0d1ba217c44f344d184421b4c29e86e1004e185c15882f505c60bdc37483b509a213941f48665144227bc4ad893d0c0e2652332c105012219946fe87211942259c1c888c70b121754334c4c10f7d199651c89691292268c303c5890baa181a268c105093628ac4f784d1135d185e375813b04ce0ed430b84cf0a2e146c33282210da609c411f832b0cd228844f78b6512b624f42c483fa8cd309c411f851f0e4225a416689488c2f14f430b8665937a35944dd4617844209c430b8a2b144227bc5168d0b1402256c1958589095a1c2c36589dd0f76148466b893c8c2f1b4c110827109de024430b8a571472327c4b488c90656162436585d50f7600cc2908d668c2f1b4c3708dfd0e4232845068dd10b1212b42f8879513ce2bd4290860c8c1716241e680688bc328844f78a2d12f2256c51289950bb31754305413b8b9e04ec2ab45cf88e2173a09dc13b026a0ec22e7c4690d79147e11f80910a26147639089bc8a271c84218891b147225a465689e889a3280449e832b0ffd126e082809108a6126c6f5896d11022bbc498445394ae283421484528937246c3908431134625a415a85da88a7041445a88ef124628dc52b89a112ce37444c285891bfa0ad42f244318656246a048c09113f5026604c80fc86d3277c2f0895c86c737441b142fd987227ea020c6171479009e02086cd004d060645985530aa20b9c45d826103020ec41bc816a842b2eec4ad89791402382c512406999e6130a019c98713d225a464f8d36804f009c5208033147a1cdc511402780821b3c0134059995e2c12013c0410da200cc020851f004e17641b4402788621b7c082851f006601040348615004e26ec5278a3713f6259c50689a1130a12b415a81a700b214744e98b0b1815016647880591491009e0208615020a22b43788215146627c44ae8997140612b4013849b146108560208615115a04142e682150c860bf438986670c86162430a85cd0de2114c4ba89570e922642229c4ad0fa6209c2db873717c50bf64d4897312aa1d244c742158b1226dc3788bc70a2501a601985cd042a28dc03489fa842b00cc36f8431020a147c2e68215146627c44d889df14061bc41f884ad0b9e28c426883d8842b147c21880330b9a08542298e09178e0bf2229cbc70cc9085628f84310066173438986670cca190c10a89ab0cd226a210ac5cd006610c428f87130cce1994321871706fa1b7c08286f1042a122c299853d08a61c144ba89d9065629bc5e547058de2162425688cb0f262f9c4b844538de225cc229832b104e219c37e46df8a3e00cc5a883d88db7002c407466991ee269a332c589136e) (q (ReplayFast.packedGroup 6 0x18dc4cf8311018e1254040858684bb00bc4fc8a29141626e44e8818f147e1aac39d8a530bc22e244e8827111d6247c45885590d1a1f1c4cf82b306b2179437b8a4701bb1d5c6d240858c220f52017c18f005e1b34042825d076a2904511856d0ade09fc3588737147902162c480dd0d9a1b3c042421585ea099c626857902b630ea042c085146d03762c4856d0ade085406e86cd0b220fd41be87150d2e2924522873714490fd6005800f032e00345ec40dd8ade15b435880dc842b1b342c486cf146e0854510438f8d762d8c35a42158b121cec4e440dd8016003c00686cf101d02ee1168b23032d00be0c7802f144602ec52186cd071d02ee2b6856f04fe02ec3588a0513e626cc51184d50d9a290205dca23139602ec3978a428177272c511873b011500be0c7802f01ba02ec30d40dd817603744db86cd135e1cdc4dd40dd817615b42b78c370ab2037410a86cd07e9085636684ad04e209f43038a271456065c378837d0fa61c5440186970732277409586cf042a21ea303c08b09ab12b4138832b0de215043c688650dfa1b3c385863b08530df435440dd8ade15b42ac86cd09fa03741faca0106a3283439b8a0881bb09c425680dd0cde212c4a387150aca1a5c4788a490fa61d1c40189a119260b8c32e40dd895a09c419586f10fa61b2c40187bb192602dc06e893d032e2f5c66b899505b6256a06ec271095a1bc43c687f70a82345c39b894281771b3405d89bb135e14742b6856f0d621fba05dc27d0d9a156413880bb07ea10a42a38de709aa09c41a88a5701ba279a1a8c4ad04e21bc43a283f106a1151e17b852114b110a61fa82f70d9a15642b6856f0d62002c3ad800f032e3554006866f006a13c425686f102061d1429083f1077d0fd636689fb187215b42b786b1064902ee366855907ea0bf421484d50d9e13f41388559095a181c46f8913127a28b45158a2101521bd4029832b0d961e3440187bb0fee324c1448ce11a2e02ec2a3801e8c0f12b436784fd04e209f42ac8607124623bc52b8947146e1bd467680530d961e341f888030f761fdc4f380a70e62192c30780bb003e2e1448a82cd0af21e6c4b34607895a09c42a086f10f1a1c843fb85af9a2e2522214c4fd085213565078a0108fb1c845064429885224f451589950656058a214c27108fa22d449188ef14ae251c21489a10dea181a23ec4ad04e21bc43e98721100611ee4a48bd713450fd627e85590ada15bc35881971aaa303419283f519f610be171837b1afd0fd6256800d001e002c0b18d290e8e0cac29e884902a219ba192c00b001e0c921dfc00b001e0034423432f8dee1792192c00d10c500be017812d8d9a216a06ec3f10dea33b2017c18f011600bc46b409f99620a02017ce2b0df2216c096827d064a1bc413885590cfe15b42b7871506ae075419783f5095a1e3436587d30fee1ec43cc88030ed21c0c1cc81e9020e10bc1df80dd0c1e148409586eb05620ba44458ad1050a18d40bf809f089e05f436786f1095a1b2c3de878d0f6221f423d8297016e00bc04e8be300fe179206ec0dd13b910be13e832504e22de46de8d16825b1564367812c877f24f439d8932825b1bc413886f904fa0cbc1fa84ad0f1a1f4c43287b1077e200c0968399138e28844ee88830256256a1faca010e76270a1dfc27d064a09c437c88650f6204b421742cb8a6e041c38141eb906e1de20c7c03d147e07ac2c48a35031e1b543ae418f8b1228d436a8589146a164452383bf1bbe19fc0c741eb807a296c5148a0b13f212b44dc8a3f123e22c401381eb0b5e1a9c395875d1c2e2d4433282cb0daa09644cf88190fee200c41385d7148e192c23e8bcd152215141fa8ab5196215ec26a45af945209c450584ad149a16bc33282cb0daa182c33188190fee200c4398a3514aa36b4631808719da32a44f283f70c96185c2d985d50e1e25945c682670c8b129459846178df22934475891f1162185c322464b8156150c262464598061d2c027870f107e19c433d864b14e2030c14045af945209c42568a531bbe1bc419585410f5a1e340348b510fee21943d883c5133e345c37e89450c6e1914568817f0b3e16bc51a464585620ad44b28267189613345358167075d176e63185db0e9631f405584c4859709c43e980530dee29541658a468bb719140c68ac683d709f42ed803d13721aac4e88a5b145227e459e81ea8e7f13c439f471d8a121c72139c75b04e517d62e985f48e7f0adc6804201877e080239cc11b1215064612d81908e6b13f45d54273831236e2041c08304e516b61b885ac883f13d420f471b801e2f6a385c00f109906962ea81a4823b142c08e45158a2a2c7a113c507044d13ce2fd8b4c873313cc1cc439b8d2e0e6a382c66119e91c0e3788df28dd3174437146df838a2d0a159c27d05651a6603c8b608ce71c246fe466584e208bc3c68a470dea0b2c52a46639bba29ac38b46178416136c4598151148d182e37b86f5148e2cf452a460585e616122f1c0ab0a8635722f0c7431499176e01e88308a8b293451f891f11d6175c51a86390501147e15d89b8879316442e88c63190e11f43b2877106bb19cc0d58df083d700f44c18a3f148e164437b8271141612b43c987cf0fa61efc11787b10fee0c8c48f88eb1162147c159899f065a0d641ae8b81117a179406283070356) (ReplayFast.packedGroup 6 0x3641b788bf054e0c9c045808300ce06240038449081214ec29981130302155c234846d08e2124c43f84bb04ce184435e404181aa0ba40208326866306e40f2429d87860c7212ec44f06161a0c54d424f92b62894510863d093908fe1378496843727ec4a3823f130a28dc4b389e704031b2408e41e193f628dc4f383cd1bb105c647680db18450296710853a81170b9c041808b05ce020c052410389ca139c0358403020504ce09989d70a0e24d2099c5030a2224da059c437086a119c0594103857e02ee29d88c10a6d029e1738c1e814b159c2b584df03122c02045c5670ad624e2041c3810a0101ae27284e707820afc29d404183aa0aaa019c6e1018e00cc5008041067e1b341a8405b875e0ea4099816a808300cc5008a0f0d9a11f201accf3173100ce36980bb006a1b3435386cf0dc2031c0198375049e1ac46ee87170bc20a6c13f866f0ab2182422a81970a8217c469483bf0a8e1792019c6cd076a00cc05d80350d9a1b3c37080c70602010417e86ed10c212b402d89791142244c5108a2d144a28ac24d89950ce218f45bd826f11ee13bc67187790d961e344ee87bf100620dc3dd87f70a8e086c39a893d08ae0adc0608bd700a22a9c052823309ae0cc467e405b895a1bb443084f100b615040c78721130e268c472826f16ee1e344f487f70a8e16ba020c6cd05fa1b8406380bb006a00cc03586cd0d9e01045108a2b069a2772035c36f05c60aa4153854703c2153418f8d1511a22f72020c4ad0dc2031c05d836f05c60aa405b82a7033a00d436680330dda1b3c43084f1008208840358541031e1c844728b7713d2151c4a481e101523624190887080d702ec01a86e1018e0dbc17182a9016e0a9c0ce80330d9a1a9c3678397146e295c52480a70dde200c4038ae7155a37c42fa85d513ce32ec4b38547100208540f08b18808313c425685cd0c1e2fc41f8820113cd00ce36682fd0dc2031c05d80350d9e1a9c3668041076a020c1108397095a00cc18788df144228b4515899512b62f8c2c4826f0316175415a87d30ef21e8c3df8827155201aa019c4ad0dc2031c05d80350d9e1b3402083b50106088418084f100b615040c785890e4200ca041c6cd04ce184417a821502760fd466a853700c20174329833902320f9c35e83b10312129c2c1816a80d706941b681d3052e19e41b58082806725a44d1818b0baa0ad4137803315de151c4a4405b89e212b44c28a37116a37442c481030a8e279c1b183cd0ba6200c6ec8c6b163a099c308866701861682020c0bb0dc2031c1b782e3054e0aa4528805f00c219445c38db5173636bc308821500b500d636986cf01761b840638301006a186c1ba871702e21c542ac856d0cce159403586cd1c06022c2568041144625e446f89131442289c5128a2b132a23dc14e826f13ba256c671812b100613f4394408b860227cc48488d5066625cc4f889f713f6255414e898e8083380c1ba87150cce1c5c2ac8861095a18c4110808b0a821cdc43d899d0a620104522826f0256338c4b188270baa2dfa081c923134218ec4a340358d9e02ec37080c70d9a186c1ba8717092a0e6c2ed829b0b66182c2ac825d0c2e003c0cb83250eb618242a0800b0be234a401a83bf181a0bdc29081028c7709bc25688851006202c59087850e7d18c651e8737148101ae171806a867f30246ee829b1aa901b61028631162a1a040068119063a01b419f46318d06080c58a4617873600345d6820683bf09040ef460b8736358c103827e8c1306243ad8c0119f5181e68a82088bcb250c6048ddd053630322f0c98118123774663829b8ade0e2438b424f9812377414d824f064902ee36680bb07b1176e24a839b0cde0e2410345b3892a16cc103845507370e6c08d880c840f046470a82068b670e1c5d68389001e1b6a103c0750ade13541034545870e0e2411644d5889e09521cdc69704060e6c2278634892b15b46b1844d0d2a29f429d81f50c120c54318429b870e0a6a149c2a905260aba05dc6cd0176216a1fac44d154a1c921a6c5d3069904e603a81190a6e14ec231835503ea155c18e81390e720fd4228801504110fd6227820500dd02ee36686e1018e30240458ddd07ea15bc05d43f598121c5c1c4822d0e76065a188c6f10dea295a063c02f018e260c6f08311018e00bc4c186d90eba0f563318ddd171229ac6d2435983ce078c11d81ce8623031c01789830db2378a12ec56d0ade2a1c3548cc684031c844f4418f8e4228e2063c02f0441030e31b86b481030e2c6d240538d061ad2017c02f147e063c02985890b2228d452380810186295436a8dda818728d42b78b890daa1d7434b825f0c9a32941004081805e28fc0298589146a1b546f14053805e296c51489b904e227e450584ad147e063c2ac825d0102295437a80530f2a1e34676880310e62bd440c8ca91bb6030c3958a4c81871be405b84ad0c960fdc37a86a71942318c30b85b30baa1c3c4b2835706ca2c444cf408184e2282c2ac856d171229ac04086d51b4a030c37b86a9148d030e2eb8a4d146a08ac2568a3f11d6247c45887950f1a1d1457a879710320fdc3258c930bb629c406380c3133e15143aa8a4681032e24115839704e2282c2568a3f11d61564529832b0de215044b587950e8a1d74409886b15ea1e5c1fb868d0dfa192c68b8c930f8e))) (q (q (ReplayFast.packedGroup 6 0x12442e1415d8af235ac05a41038c0e0c7a04dc241048a171204cc97b1406265c622893e812327f42d78a0e8067001430d85f90066026c008801516da040c03b8687168e024410685c3036e070c0bd8d2100960e4c07086d30d760e8c1d0839d0dd60c7404c85248273170435b409b800a186c2fc81030d0e02942e1853b0816026a081c61b0d9a00cc00285f901fe0dcc42d40ff816a075454f85c48067186c36686af000a17e40198687012202942e1840b090201cc615885b199a1acc2388532806700142fc80ff02ba1b3435780050bf200cc09c810303ea060405a800f0802097c344838e81ff00142fc80ff02bb2db400681190a9903fe36686af000a17e40198139020603fc1e082550a761a2408985c50aae08ec23884690d6d04e601c803b0b91040e2998537023202d41e0803a80671abc019867d152622440898afe81ff1b340fa80050bf217242e186890aca082408c86d306aa0c6a06dcdd1141a26844a381631309035e007800d00d9023e4fe89e9130e25a44a4811d147100ce35780330d26003c006803b1b2e023a061c5c5038205ec5be8c6e816b17242b285c2814b122c24385c28123171424785c880b716443124053844a0662028c9fd141e268c4c38163129100f61378050806700cc08c86af1c2a01ba019c07500ee1352002c033000a15a401e8d310d9a1b4c029805b08a638b438b40538ad21b3440d809106861c5c1c38385153e014c0ae409180ee11941c4820711c5016e03b813880a7122c052400580661b840968005007a159c2b586cd04421b4c36780b50a2e186c307805b16f60ed404889bd12d2295c4d18a390fc61d2412f863700a62392048c2fd076a030c65089670baa0242061c721135e126c4ca895b1442065c341874904be030a05ac6cf0da608843668033000a00f42b58567025a1b8430d805b00d60ed417e80b516ba28840c78ca0816b2ee405a89bd145a25a452b89a3056a144a05acbb901221c844d7899512b627745108431056a32b2048c673177232844d089670722162415a8669118d01ae17a8b7b04ce184428d838f008a10e202dc2e30082001c0c48d76804b02a4144400784be0ddc02d4005825a00cc00380910d9a001428b80250ace15ac36986cf1762151c307804900d605c400681ff06e2097c18b8ccd067206fc235406b8ad6159c009811b0016196414e84e30169009601980050a2e1b340358007025a040c2a38bb0800b01ac3668091000e0c040968033009600142b3856b1762088436986cf03c2126c0b081cb01ae004c185837104be036c126838f0dca1b9c2d683af199a0cec189816b08860094080853909c636da06dc24501b5035e20980d701fd058624d830103c200341b881ff01b70c5c1908721148625a44d18a3911ca118206bc11b00160a741b8825f06760c7c122838f0dca1b9c27483af019e05aa002c6cd0122001c09680330c3207d436986cf0336001400880d706e60dc40e6817d062a14ec27f82d501b6146c27240d7800a005403586cf0602024400386cd0da60784110861b006618642a681131c42155c1f48413091e120423886b30b9a30e4430849b0dda1c844b489a314721d7c15a818b04de16f2002c6cd0066001c30c81f500d604b406b837306e20f8c104800500da09ac20480a4800b046c0028d8a81af01ac3678091000e1b4c24d83010d9a0784110812d0c3600cc30c81f50a7a1abc0c0854d00da044c710855707d210242388469001e097c2e786b90b9a1b9c33385ad06420d3c43086ed0b6a093c413406d807600dc276406b8d9a001c096803300da145c30d854700d6159c2b5825d01ae0584476406b89ce1afc03582bf03661534008837301b506fe0cd8bfa836710b404b8a8b06e21ce2036c6cd0122001c09680330d9e186c03685670ad6097406b86d301160586006837102c1022e1f0851b0115035e2b5856715160dc4005408b90c62024423880f10a6213c420823f108901b6019861903ea035c0458015040a01b41fa819b082605f471081cd000a0a72045c0330116111c32880a5167200ea045c03301161862048c6d3006604b436682f5000e1b3c04885670ad606fc1a685170c2a296425d871b06e2096c1a081df03fe06cc3f541df82e2046c68a831f0332077a1a0c0470c0a0794026817706810d3617a8bb116f6099c308851b008a07940f381d5031209040d9834197fa0c5a0dfc033025a0bd460f8033012215ac2b3812d0d9a0bd45d88b7b04ce184412e851b008a07940f381d515160f6a048c033025a1b3417a8007037e1b3c019812d0d9a0bd400385170c2a1afc52c84e701220afc2a6837306e21c6a05ac09d067602d219fc2b7170906fe30c8bb104ce184409d418180ee01d408c806f04aa0824231833681af2a2c08d837306e22c5c1f1408b8aae044c29d84ff089e00da003c6d3025a0dbc01982e3165203641538327000e159c0458d7e800f04b41b780070d9a1b3c11082e3054e06740198b2901b20c9c2a68c2103021bb443080d704362ec41d783ab04be0c846668189087e1284299853d07da093c41381be849f2c7443386fd11ca1c8412741bf837e138424986670b6e2d741b441bf8dd613942e68a6881af145c06b86bf037e00320c0ca5100c2111c66a847106822e6a045c23b04820c7c61083ae800f00cc09682e31652) (ReplayFast.packedGroup 6 0x215c3c6881902c605b636e8e3682c7174404386e91832277415882c3058a05fc4ad893d04ce1612098c4b30b7212d403f8de30eba04c40258733095a29244c28591057208bc3fb88550dc6177c2ee896713ce099c5a981b3109605744a3860d0af61d1a0aec167074904c64f78a2b144a25e417384ad0b220cac15c822f10ae1b8c3d885df02622b4401e895b02fe24f41338604826b09b410340e58032378c358875c80ff1ab4505404b93f21ccc4fd402b9bc61d740e0810315f60f542b781b28033066c00c802300560014081816300d6002c007800d032e005c3a1842f045900ae00c802300562d441bd856d0db208f400c802b16a215b41bd871500fe1a840b6819b018e11cc36a85d7004615941ef82a70562012c371873d11862152015c02307ae37740408338804715bc5f640198d9a0064011802b026a1eb4072413580461b54015815d0032066c09a80c682bb040c57d8d050e2e0844535402b8336008c36a83df003215b42b7807f018e057436c8ad50d6209cc22a832504fe09ac015415d8032066c011807f018e1b5409ac3df0db211cc1e386f709f2218409a873d146626043808bd5147904d64bc82b90095039e2b7856d02ba354203fc56f0ada34140ae84cd001600340cb873d002e1a140ec402383360f7c00c83d70db2008c57d80c714c21b546a2886100961d044e089cd1396039c4e4402387ae1b640cd83df003215642b6856f0672008c03f8da481cf12b4374813510a901fe06383570daa0aec5308d45020a218402587411382233c44989cd1206272c197898a8097288c4f78a25144225e416e802b90aa1ba2011c3d70ada15bc19c868d0ab204140cd83df12a2091c59780231382270c4e889cd134a27242568a610b1604d442a81df0dc60fa42e685c680470f5c2b6856f06721a344a88247165e0d5c0cd84f31a4a0bec28f804b01ce1d046a289ef095a0af200cc19b00a21b541ef831b053634c419e856d0ade05b40e5815d08aa133430483250016065c6aa827f00fe006401586d91092211425682b9004633fc42b885d10aa2c745738b21155a2b742f181e107910a6e0cd805107ae0cec14d8ddd063e1c5a19dc19b00a20f5c2b6856f18120ce62668d53032d0c6e0cd805102060a6c18d8d051a620dd40ae84cd001600340cb8b13115d0c6e18d8715063f0e1c2a284cd0e82065a18dc69b0d0a0ef426642bd9402265451289c7127a288413b86f7057a162c68f43158be6170a13dc27b126e141449e40bb82ae054c05d8ade81af002c06b417b82f6071a185c2670b0608ce3028177039d03163a887650cda0c2c062823285fb0fdc17e42e794461644173431398c6207c5c1430b8ee22a34062847885fb156c66942e7940226bc4ca84ad0ec50b7650089af144212b40e6426b9aaa002c007800d0fde115466384ad039a2122073ca2913f2282c4e8899f1306039c4a2426393ca0f3451a424593de29e4510422580260892121c9a90a0a26ba112c3ff17bd07862af862a83bf1bdc2c5874481ff066c00286970ade15b42b48247048603fc16e86350bfe23ea0b6c37d067a0c5c1228714826b2694117896e8263288c2ee89dc8253077c4f085e9145d012e02585690336148c2b7856d1abe05b4094813100be04d468785390d3a23120e6c58b045d05f6301817c8337066c0e6867f044a07843894225844a0732106c4291bc507862b7856d0dae1b441e941cd8da2066c36b8de303c2153c2a581cd0f5a0834389868b00ae108207ac3ad01ea0ea212fc1b307a907860cd86d70da2378c12f81cd03c1097e106819b0dae1b446f1856d0ade0f5460481b284bb22241d640bb817614ea12ac2b314c2260a127ccdd15ae24b205dc487078202ea126c2f318a508fe524858b146d08ee50085f51441089621486d10dae378a0f0c7ad03c1083636b86d1040f34c46f140e58e261a2c02b80e483ff098c0ca81e683c3073429b871702a61c4c34580e483bf17442ee89de839b1b5c2b7856d0da20f4c0cd86d70da21ac46f141cb801a07fc5d68316838334146f141bf8ada15bc0ec41b39bf2065a0cdc6d70d45063e0b38bf68303291c51a863d14a505f60dd85c682c70e2c4a8415d8ada15bc00741038ada2b02035c5f900d5036e2b7805681870584052853a813706f4173808b8bde306a028c033053600cc00280510bf230246ee806b8d0a31ba028c051006600141ba86cd1a622544211856d1a210146019800500a215a42b6808b0bfe01ac00a800d08221a6c5db408b806601442b68005013601ae045806b0015026e0068bad0d36030a045c03300a215b4002809b00d70e1c4a8405180660014035805115820032028c08b000a00cc03580510137003c628408b800a00cc0358ac1001501ae1c38b4480a300145608033806601ac002861b0bf204b42b5821502b6046403a891500a219f470a889880a30014096861b00d601d4019856b0232056c2fc8215122a022c36981610d9a156404d8235063e0884190817b0b9210442a380510206036c4fd410398721c84500899502c624f204dc0750205022e2fc8015038e171433e810280d70014019861b0bf205840358b6d001901ae09680050c3617e40198161016a15e426e86eb05c61b3c203806b081a03fc369815d0136022a0b8c2190411023e64f808e8137026c3d34161891a)) (q (ReplayFast.packedGroup 6 0xcfa0ddc37f06fa003a080c4e9020213920dcc27b0e2105860b080b4836f01e43488d8e80e70dcc007407189da139c203852880df01bc0398071001d0236035808c836b377c52a8e170cfa17f43278d570bed06ce054850b03160ad41378b8515ca12aa0cdc2f70a361baa0cbc2b515a5065628d80d509d215dc27341938bf218dc2a386cf11ca19f463f862d0d660f0469040918166283c0488a9708f5063e3448687001d06263438b97051612246cc821f158505b620288f482d3283c00c89fe82c7006450c41579426179c4ac413f8032286a09bc2f3161d048e1c6800e8077290c00c8a14802f0a1c1418123042e210a007c00b099a065c09b87270fc5003628a80a91129002e0cb800d001e002c01d80170e5604fa0a0c37b055904fe09b87e28273184457e403b8da204e4006800f001600ec0c485f90b9104e60028910826f0064488413580ba07f45f0413180322872081c9fd0a82295a080c4e302b202d207ec517080e17fc07bc4e502c202d40ac84e881eb2f242e440ef8e762842073cb331956034c6b840e58032264c4e28a19142e19fc69a40e1921e006449340dd8aba268c00c899281b7275400c89c4815f006405740d19376014450e40cf8e762712066c0191421032e50084ad13dd02ce64f8019002502c64728a56815f284c50e863d142d02b64f383cd146d02961e68b8a8027004c4f6409b800a287a04bc3eb07de29ca023c13313ba142c49e40398c02026a01bc0a508a100b60ac806c8023011c179814104ce12a4302818902ce004411183b08023011c008826705e612a430281b7005a059c031815d0762055c09b80fc805b017c03084a503320f7432d8139086500461798047002202bc01686030282248404b8063006e099c2548605016206240b380fd015a00e420083da8163129409f868708de1ada01bc0370a42372204bc02d0c060332016c6d9006e1484008802d084e10943ae82671bbe2c1c6028054805b00dc05880f7015e025c01680790a4204c409a80550c0a0a345da40b1815e025c0168079006e148400882f3008e03740988135093e01542198b0701b502be00882f3015e05a461640978022011c179816701fa01d401b8521026204d43028055051a0de40c7405585e6011c11981e4805b00dc29082f3008e00b4056800b01ba096c09881e50aca1d7425286b708de10ca016c0370a4204c402382f3005a00dc290875d00730bcc02381ff00c60bcc0238267094a160c21983d1007100de00882f3008e040402a824d015a059c36c8097019600b406780d1006e03440658011049a059c02382f3020202c430186dd0282003c32c4037806e346c21a80b308ce07fc03140d18db200dc008824d008e0bcc08080ad0196059c016803b0802003c16d825b06b2079414681d501e9033e27583ff085903360ca82610c09032e09586d90022011c1798101015a04c43ae82f3008e099c25181e50c0a10dc0bb83fd0071025e36c8047012e00dc62c4097802209340b3804705e60404056806d005a23e4008824d02ce025a016c193005a003204bc4e900db15d400c857880ab0bcc0578169188500de30a8130805300640144011802218543098dc8802712b44ff40118196040c023801100ee034c0b386dd00aa004c00a866a8027040c179801102ce310c06580d1008e055c1ac828d07550046065810305e6011c04b8c4301ca1b4c009875b080631641fe848f006e004406686d9039e07941d187191bbd004e08180e501960bcc023825b0c0a07940c981b90026033c1ff84e300d9025e065810305e6011c05880ad015e03bc0b1809701ce10d41fe83ff0eb6038412d833082c700540c986dd1692003401b84030cb1039e04b83d1068e018c13080e68197040c17980470c060504065875b080a039421b80ad090a2c9c59280e08197180c17980471242040c065815702ce01bc6218401015e10dc21a8467068e20f403141418376096c0f2413f880a127c219413584ce1d72081c52101e6040c3bd8dc88207040c17980f30a420d2c098875d04ce2d4c2c182eb06fe0752098c6130eb9040e2908de081ff1a7c50e40e781ce07941d382a5039d039e03c807504b607940ea83a681cb0bcc0238c43086e10d40b4846701bb0d1c14780628027073c03c8075002500de01b80e1032606d40f140db88de1af46c14013882a004c07040d78dd60bd43668850818f014450f40bb803226b2043cc9f03c2283a03fc141027e0a62035c9fd0b0228e2025c26313f100ae32988ab0d69008e3d587f117a100660cd8019004600146b9868f0e2603fc0df402380460064015875d04da2cf2015c01904b215b42b78b890672039c32781510cfe14ac31640238032008c1064027895a0ae467f885710aa2c745738b2115ba321c2f18c6305fa07843b34023803210a406e83d68033066c00c85690e261c5c12580bb01ae22a46ee805106ea0f5a00cc19b0032008c0028103004e00ac2b780db15f60f62015c00b001e00340cb806b17b1009e68289510d360f644868712804700643ae8de3004e008c0408ddd04bd009e00c807f0056378c0cd83df0eba03941368135004e031c47884b50b7212cc13b813102c6012c3998a490b2220ac42a816d010e1ba44f382b105860b144b3830b128d058e25a85b904ee12cc47889ef1456289417384ad0b22) (ReplayFast.packedGroup 6 0x36e4e380db1385075e3908032815b306451b89fb047e02b42d2413183ae26e2096c1310259038660380e08347068c0d5895e8327264c00c8727134503863d6800e818f0d0447980c701c223aa0b0c555031e348a0a8c603080e14640b040c78682031a070c72711bd031e47988df0d9a1c84477408d916e2872017c20503fa0454087844500c500a632786cd0db2260c046802902a21c1c36b80c70c5a18cc0f180e11166064c136821d005e1e745ac40c781c2193c36686d91306023401481510e0e1b5c45985530e4a031c0c9852b04ca003c5ab826d16b200ba046c64f011a19f431681510e0e118c0708c471166129c67a40298d9a193c0a8870701c200a42a882231165064e3668029197222ca046c67d0119054645d80e10aa205420bbc6131aad02362fd864f1aae0232070c6cd1435026e1c784810d75006e048801b19b6010a048c0e10136247c48987210121040e13382f30b0501be037806281af17a4371409b81c21c9c48940918d9a248a047c5eb0dc5023633e864f0c5e18b435a86b3005608e423f845f04d2003c45d80630e0e04bc31482c480671b44019808f143e001430080d680671b4401986cd0206148428b84ef0da6026c5d88987011e00e44d18091043e3172019c6cf02ee146c507808f025a0bd44f489fd1472186c36682670066295c050810318ba02342f887fb148621ac0c980530dfa03ec58141778d9a011409686cf011e2ec4029c2f504ce184409c86d303ce05dc029434391d622c4539413b827600640b1ca1b0e66284209dc6d1015f058c09d8a1f02c61b3c3e688670de20cac37c80ff0dfa18dc05783430cfe1c541ab876903d218ba1a1c87b0c8628620b1c13b00320854047413b8da204ec39086cf144104ee3848dd50686001461a871f02c62e5439083470276256a1a3c59716422b9c58e832b04e2221c0c58cd7056224f4375854709de27741228c970bda1bec2d441638bf2058a1a1c70903b10d0600c88da84c30edc1dc421f8032261c3668a5700a226f4195821f011e252415b84d104c2216a19fc03900090ce63678816866300646ef426d823218a2063c6830c5e07dc6da40a1974e0144136408f8d9e1b4404d812d011e03f404780a10a8e186a050c96914721b4c4c3818b145a252416686cd0da2295c4fe80b30142031c10f408f84420ce4198827d0da2023a19dc5f919f10ce609683310da225a430d86cd0d9e295c51c8b5f00d602343fe8aa901361b4c0c98c83130d0cc619884b70d9a295c19c885b1baa066c2fc809a86731b444fe8a2d13d225244b486cf14720ce4100c201092d023e367808e86731b4c4c343318da227f2052c50b01490cbe3668a1c864b1c544838712814b02a4052431f8d9a096c0998a1c8637165c3708c110ba206d452140db8aba036a188c589079a2bdc119430b879a18f46d5881f11a5091e34582470e2d07062b881c080171ac46038d2700150bf6251800e85f71234243853285af1a1c16b40af815e0962175c56b0ace003a058c6b518961a92057c6f901621be405740b18e4202c20b0c4e909ca034c0b042e988d2129a173c18f0d6d0966510863d144906562df825903290b761bb8379001d0b0e13b82c304d50b5e2fd84a30d650b4e3428278858b19f467c802b05ad0af62fe8d5682032c94203810114f50aee6ae84c3196234b205dc9af0d9a02ec4dd42a5830a0a3c6814217854a085a156c45d098502ee05d851c851b02ec20d828c854b0064703428d851a26ec4d786cd0e4e26e214dc27501460a1a147c6c10d8a1b24260428d817626f2013c4f5004d0036286800c84231bcc108427f8d9a2e3206bc01901ad09ee27882fc84e719f457841118032319a037c11100dd045608a806e8237046c037413394221cdc50c40478266011c4f74103820628b20dbc44d036d09b618888c9137509ae2f58a6c84bf1b44002425985ee0dec15387170e2a15542488564833309bc0c58c9c82c7058c3668dd5149d0106174851b18e2299c02088bf0331010628d8a67081e31c40ad8040833336742718c1680c3288c6538a2c80a7014c0cc8061046d03764ca80dd13210856368814984be04ee12c80050c02066c366825904b600ce002860105f20064019826702760854299853705e22d540a4800f02a604da12cc0050c021b3400c825904be0bd413382f104c2085409d85370a6630845aa83af02a6003a130c00505e200e413382f516f6180428b8b4702760114007838f027215ac2e08e210a6d097e00c812c84b700645d842598032186a0a6c3b107520534444419792f228844ee8197132908f611e80190d9a1bb211ec6cd0479091e1c4800e847b23a450e411d92b60474510421d84ca08742bf423384e21e52116c861042e1f4a111c265046d01d603b80750d49027604e806e843f26f41388986842f334450b421186ca387a080c4910201050638b837f001d001e03a8006805b0ac44a58c5f05a60b44495895b005a1c9c39e80d512d2258c0a08b510d6236a2106c1bd0e2900b64ad87270e7a25a44b18b5106f634d4345802d055103d607a85c2840f28e400c8a1283ff1e843aa8ba9001d07965bf8992837b1244036408b837a17f404541e38d021a0c00741e1943a07665088721143d073e317848b0c65072e1c08d18813f2c74573809e838315cc00741bf84de)))) (q (q (q (ReplayFast.packedGroup 6 0x8843758c7f033602bc27783e9140201f44018cd280a71be412d400b8d9e002a023c1551ba9002e00589dd1442011c25b800514461a7c05640478016029c5128a210b16096425b82450196379c4ee8d0b0da60884023805102922eec4ad85ed1a19011e2c584b70196342c34f830b00d217b41378bbb12b601ec4ca400b944a00e4053851b0d9e288418f86d316f6066c4bc895b032a17e44ca800b14461764019403980721b4c4bc4039808a12dc023893d014e277413e80cd02aa00cc042800500a202ec5dd832b015e1e043df8095132a1b3c01c8a2100a6256c36283fa812b09f425b808500a22eec05d80a9072e0adc01e888f18d20d9462d87b1033a1f2c09c82ed12b603b4090809502ca1e243c740cd819a3752029c045127a2774029811c815b280403e85f0814f055407789c6814312dc0ac404185321dfc074402b825a055409986d102ae1b4c4c2802b0c1e02844fd86cf146e151c4a380fd0152283462484f71ba201044b38391059a029c13880d0814f0a1c3d88add0f1a134c6ba823e808300ac0ab813301fa05546e88a2b141a151c4a386d10da626144fd8039042a268407f8d2880570554053817b13ce055436880a113f61b3c51b800500a202ec369898504e20cfc4b383910bda00ac52480ad10461eec0d9804119d2251a0d9cc4903c900ae368800502aa1b3c0bd833f0da6014410d885b176217e433e8cf9005624742aa81c3036e003a0bdc6d313421b440678051017609dc002817b0366146c62486cf146e279c0ea89670bda0554050839103ca2ec433e85f9058a31fc47e863483ab05540ea417b82aa05ec0ea896682f70554368817b03c1079651b8a49047e339405641e185de055c0d98155134202ec0f089d305ee387437541e18d9e28dc15a826f13ce055452b86d113f60c8c4418ad30f6208fc32b872d0126293c0ce833a83670bbc4d0894713ce1b444fd86cf146e06cc4b38149019d075610a80a682af0554368815683770d8c10e4197891a0aac0ad81d482f70144053415982aa055e00280a6826705545d840dd848205ea06dc7a904d1030e05180ab071d01f637c807d01b6216c39d80cc80fb04cc0ab8c5d042a1be4099815718ba2ec401987210da6246c500870d0ab20aec03e86d10a8e014461c893d01762eec16684310ffe335c29e87b10f960b2a03ec6f90266055c62e8bb102b2097c03e80dd05c61bac36885250aaa063c48e85c3001e120417d80c30d6607d40978d3a80fb04cc0ab80330e42277437c82bb18ba1b4c48d8a0111420a4413782b50376014461c8c6d0d9e02ec51082450862221c2f6807d032e1ee437d86470c92163c57a836883771b4409941598266055c37c8bb118ba17e412f41578266055600c80ce82771c5c389868b037504ce37c839d1bbe1ccc066409b84ce17f404d85c28257099c0ae411193ba08ec51140fb81f613ec50886e106621b8436b8a5a81f71b8452d86d70d59033e1978133010b28443668a1d019e1b4c4bb86cd143a029c3538397022224ec09589ff010a285c072828b0cfe02ec38a813b06ae0f92042c6d312ee02144ac811112760b343678a1303161b3450e80a701f6162c47f881910462b2c3dd8ad101760564169827902aa285433381e48257002c0534111814e002c3678a130a8e276c05386d113da0f3436680ff010a25643698977031603ec50889ff0ff216240888a150bf20c9207dc6cf010a055c50c80a712b2284c2e685d5142a1a1419240a7814e2842077c7230065038e2818d36814f038c01940858d9a1b4407f8084811b1b6450e4085810a1b444f6408585461b3c50980a7127604ac4ed83cd1422140c3668a1d05f209f4077803303c227140998611010a014c133819b01f636ac1d783b10ff60dd4190835310d6023437e8637046d07861c58a1081df2844071c6cd0725029e11080a70a0e2842053c0e30d9a287407780a706420cac05d82f503c20dd41d58c21063107661b981e2814f1b3450e80ef05ea02a43678a13048e0adc4c981ff03b221ac3fd8d1717f227fc05389da83ff1b3411e8ba7011a09e469881ff120206f20ecc3970d9e076450942478d9a287407782f501521b3c50984b7048e21ac1498aed050a004c3dc8af517f2307c4ed4293872e1b3c50986c304de076637e863d0c8603940ec40ef81de2712123c7fb0f6a1314364828482b302ec60482470e2505561c28715092202041a4815902aa0a4a1c5c6cd0e762872151c6d312ed052e0a582a8813b0a8c04e41238716048a1d1cb47031e247400743a1948e25fc15c899a873b04fc6d6418398be25940c1899e87371e1c10e43938e4228721c7c26d04390d0e56c8d9a8577259c390895a812302441a140c78122031c15d409f818e024404f4097818e024404b438d818e024454240178122005a062c0c701220312013c0c70122009a1c4c0910c750e1e0488c7486fb02442a442818122031c140436d818e02443b643698122031c3e24367818e350a1b1c0c70122225a1acc091018e30721aac0911919007e0638091003d0d460638ca2869f031c63c434d812231f21a5c0c701220d9a1a3c091018e300a001c0c700050d06063866c84db031c5464269818e02445384239818e02443a9422381221d3a027c091009d087e048874a843b02443b24031812200c20f3c0911555) (ReplayFast.packedGroup 6 0xc1c194821c800303b408e83650de6162c095800103e2061409e8165057a02520b2c11d0266060c0cf817518b504f6333818f0e1e04f443a88730f6a1f3465a839b061905360908597030202bc09f81c1051600cc0718005029a1b6408e86f30b1608444398d330f9a21d42ca88290f6a0d9448b88790c8218fc09580ed0bb204cc0d0834f003a08741948cb505da00f4183859b021203940f78343165a067404b8101020605920d0c58b03e206140d4876e829b165c0c081210b16190409f8033038218fc057828b000a038c37986d901da02540d082330d9608bc3bc891715ea1e5c3dd8819155a0d5c13d814d00be04cc2ea818b197e366c65a819d0042369c14d82cd01c909ee25b812d025603fc07e827b0c960d1a0d0c397052204ac096858b0c821bcc31f84af095a03fc0a6801d06a20d3c3e487e1043a150c0d0813300be1c3c43a87fb0f6a32d4647859f05b2141c26541a18a8612b407f84af0baa062c65a87b70f621ee45548aad10de205465f8ac91b362cb438784b9033a0fe41ab84751b4e161c0af80e4829b162c0f88185029a04cc2ea81a10b261dbc417414d83e21bcc133805f0e1e21d443987770f9a20cc0ce86270876053202fc2df04ce0d5c13f83af00be2fd415480d902d5053616f830d060e041c190801303aa0532145c27104f31b6407642778f320c320e0c59703021b5c077416581da04740dc8d94828317d42e980ff1b3606740ea411b81da05940a08d6f026502be090811b0c720382040c0af01020702062c6c50189009e1378026802714e400942638a66004a12fc5370025045e08b801284b7154c00942598a5e004a12ac52d0025044e08980128233046400942478aa2004a121c56b002509062268012847f159c009423d889e004a11dc4470025005600a840d01e9031636380c482c317ec0b040c38dee0b0a00ec01d018500463018010804300841c6420586ee1eca0b6c68702d907d617281f4805f0814017422d863600ca0d9c0cd0365088612180a0843738a40704215919a03ba106cb3b006507fe6088032805b00b409941f581aa2c320f9c535002505ee066817a83cb0bac00941e18a76004a0ebc4ed09022d6420941d581aa0b941554005800a32da04ac0050129070e00283a08373001412a4183800a060a0dbc005073904fe002813e826300140984071800a01c2048c005012106d60028790836700140da41a3800a2a820cdc0050371012e002804a832b00141314181800a06020c4c00506bd05ee00286aa82cb00141594163800a377a0acc0050611055e0028e1a82ab00146624149800a376a0a0c005058d04ee0028b728273001417f4133800a2592096c005145104ae00288b0824b00144e84123800a149a090c005148d0476002899e823700145264115800a294a080c00513c903fe0028a0a81fb001452d40f9800a14a2077c00513f103b6002898281cb00144a240e3800a28fa070c0051469036e002861c818b16342c780c48133215432b8857020a318404c401980260cc4002c01300321b44002402b829a1c1a002c6cd0056001461c406580ca0432068c0db03e5033e01980cd8032004a05dcd1d002502b608d8012814302ec4dc40338066295204ec0d518e213b42068abd064e0abc60b80f9013a045436f408d8806003a028c0510879004e0678a1b142203b406780e3011a285450880cf14361c9c39e80ff0dae287c50c80fb002603bc05680a116261a144c989ad06fe01b424680cd03120c544ac8a17042e0472066c2670bfa3132056cd0515820502046c0ff019e286c50880cd143a023408080a1867a0dd438b8715046a06f2046c0cd143a034450880cf1436028428780ad142602344bb89ad04e20e5c25b873d01c203fc67f872713fe004c4c98a1f07e22d44072855903bd03860568a1301420f3442a8add10ae2b9c50880cf1436143c07f89ff1b5615ec1cc40a1819e286c508873d019a28740678a1b011a25dc4d68271015a284c50880fd13da141407f8121143e27fc0508a1713b616c41cb889d14320394327867f0572009c67f817706c2068c54040a181fa187c0568a13019e286c0468977135a09c42d88a1113da1414070822d10ae1c9c39e80ff19fe1ba450f8a1913260b3c168837b12b224ec09580a081c303fc00940ad819a02b2046c0cf02c6023202bc0570d62070202bc05701c103fe07f8a11019e286c3938123143e070409d41239422033c50d87270e7a287c3588a188243033c50d8727142104761618a1282031c9c50f40ff9422033c5d040fd819e058c36b8a1c81df033c50d8a1101de27141bd8b13173d03be0678a1b0e822842076c7411389038e0b18a1c81a31b5c4f6406f98d2223c05c81e6805f080c0fe802f001e110434c806e80e70dc403940cd819e058a057c717157e048a056c6d51439029e20384ec814308345a84095827e1aaa042c12506f901f61798c4e80f71b3465b87090e4e0182029c97f01522502028c3410fe1011e1e685ed11a500e60c581be800b0554002400b8bda038a002c1d7019e014c002800b0a2e183c25b810102b1002e05080cf096e032c03e8a01000a1be400c80510da602ec4bc80af1006216c2a384fd1926334c05b83e90a8e24f45eb899505c623d41548379031d001625b80a700720bdc0058047019e001402885f90176)) (q (ReplayFast.packedGroup 6 0x1754099805f0db206e2032c033095e12c400280e301420484379812b034e06a409983410f56344c53a8477083a173404a805f84ce06440584023895a03fc25784b10b1602843798641025a04ac02f85630e1e21cc419806503520d0401140658de604b42b1870f10ea20a43e08343053e21642e980b7017a0fa40808a9901c9017e14884ad01fe18dc379812b06aa017c4178aad0f7a21dc14f82970e1e02dc15880950db2156419e883b0306096c1238b4b00c613b40398481091e1c1202fc4ad095e1bcc31f858b10b2239c2e9859b07f21f843f287df06a208e421e81ed14ea1dbc41c404f827e00cc001800501c6165c0c080010142070409086f3015e162c096812b0c6e1f4c3c688270fee013c2ac81b70ac6158404a857d0db215ec02f8069098a03b41b785990796028c08e81e71b35017e09080330de604b436c833d1076106407683190a7a096c123804d006a0464031825701ca09940fc8d6101620774056822501b5013e2c586f3025a245c1ab80950db20cf441d80ed063214f412d8247006a018c07282650752077417081330bb20472001c0010142165c0e084b7024204fc01986f3015e0604320858b025a18dc00180ff036e03f425687450f1a0fa43fb8095095a165c36c883b01da14f43258c131a2e32c40ca802101ca17ec47a82d702de05842e486890022071a001c5970302000405081c1027e02bc09086410c7e18dc36c804f06ae000c073805f03120cf441d8419004a0c6412d8247009a037408c806304ae16ac0c78da080bf027406a8a5f03c9000e31b86d901da002c09580e500be0494001818880bf1b64076812d067a01940808025040204ca027c597015e07040c0800101420484320863f0b1618dc02f8094800702440f280030f022b9c590804e81230bc41c081c502720a9a02fc0ed001612dc2cb812d02560cf441d853d00be0194080804b004a04cc63b820110322084072865715ea35841b4811d0306067c14b406599560b5c0c7807302320c6202fc83b04b6091c0318265067a05fc0c582570266079401282bd014e2d5c0c7404f81520b241968b85001208742cf834f098d009619e82bd19be1c1c34382e8801712dc096819b0a06039c0804003896e04b40728071016e089a000c5970382048409f80330de602bc0c086410c7e162c096812b0c6e0a2c0008559036e158c2b086d901da009402f80650f6a002c048826903de1e4c2c584b1095e000c02782230fe61e2c22d810d04ee20e2001c4af0962162c1948cb5060e06143e88003106e1fcc22d40918f6a0d3410f8109196a06141a8400b8f6a1bcc2c586770f261654258800a80cb03b409086f302561f3c41a8091060e019419481ba812303b418084b7025a048409581ef03e209a41a8834d043e047c055832902b2041c085825f03c2024412383b300c611444b0847f081e1c140d1811b15d9017e1b2805f0239009607681b7025a00cc2b085630ab204842c5812b000a00943e788350e1a15842b185590de615f403281ef03e209a410f83510f1a1fdc3254065861a189c083843b03c10096090858b0066001404a80e3096e1bcc3da88290f261654258800b04560694099826701621734309835d165a040408e83e9028203e4272400b825609a4048821f030a32d2000c1210b2e0604057813f03820a2c0a68279000212dc01986f30c8218fc2c5812d0256002c01286750cee019407f80fd095a1e4c11987cf15ea1e5c3258c93043e0d1c13481430619019633b86750cce1bcc320863f0b1618dc02f8065012a0af4099818b039a20640644065825612c425780650f6e1ec455487cb061a02541ac82bd068204cc0c280c99956049a032c4b70b2e04b40958095057a04cc0c58cab196a0404025821d0bda08041a785a501ca206417080d5167e1daa012c00b000200cc37986410c7e162c095802500be04f425884af01921c3c0c2887510e61ed43e68833196a0c3402782230fe61e2c032845a827b00cc379858b122d049e63b810080bf0d6c0928357096e04b402f81331982039410081010bf60e8c12180d900e1009625b80330de6162c096812b01fe03f425681df0f2608cc48b883515ea29d43258477068d002e00084b700661bcc320863f0b1604b409581ef03e204f41ab835b06060c14092800b1b2603fc07e8133095a077c0c582330d962bd43dd864b05120d1c1f9801c80170d6c092835700be04cc0c58cc10c8218fc096812b01ca002c0548025069e1ed410e854302be049a005c35b024a0a442d884b70c8218e4096812b01ca066c05480250f6e1ee4005875915ea0d34263805f0f3e1ebc2cc81330362094c16681d2827b07c4310800100661bcc320863f0b160322005c7b915ea162c5cc80e503ea326c099800b0201042605587fb0f6a13242cf8cb4819312dc096812b122e1c3c256834f10ea03fc10e87fb0f6a150c65a859f03160da409981f5033500062d880330de6190431f858b025618dc08e83650db203b4000813d03de188448b870f096212b41a8834f10ea21cc3be879f043a1ed43e087cd0652323c176803d056a04240d780c9053d04f600080ed023a0d94379858b0256025409e870f0cce19d433b82bd0266060c0c5816506522b6c65a4165843e0874134834f0f261b2c3e787bd192a0c3209ec87510e616543e68d3304da) (ReplayFast.packedGroup 6 0x2a41b28ab103520d3c3b08043008202f40f38561042221d440e87b5191e0a02028ca2112f22eec49e8ab305a2223200fc275021500360bd82670c26191445d864f02ee32640f18b570afe2d62003c035014e015c0bd80070066261c51c89e913fa01ac4a48a4302521454006871d05a202a42c48857096214f4032400781f2066c01a80a701220144003801f1865001e0bd82df00ce001c0f284e709ca0b5413181e104b61f6a00fc94f003e014e3938a20803f00d4094805b0dc6215c58e88a510c22c845738b1d00b605ec03681e50322085c082828d0fa60a942608c8f09620d3c0c6801f022208742d08a2500a614fc6a5405190c204ac07080ed020203bc02580010242039407180050ba6234c05286f30152236440c8821096212bc1f78acb156e2bd447386250c462fe40b9845900a1024607c8035014e01c40f284e709ca01b406c82d503c634e2038c64f02f61a0c69e89290581019658e8b2102160a84383405780ae05ea022c17b067a019201ac6d7014e17f40bd8267008a05442038645117600d40c786bb02fa0bf201acb570afe01c200dc0a904de1e54365803515ea1e0c3dd853f0a86131c0df818d003e006c05c80e8808b05ec05385fd008a02ac05782bd125202540c7404582f6029c04182670bfa011407c85fd05e203dc0f2840d00e20afc01b408d82f60cf403983ac808b0b7c0fa804516dd020e0bd867d0c9e0af2033c17b05be0cf41b781790106019c20c8c21107a082203cc17b06de1062031c0d500c6034c16d808c80c71464533405d82f60cf40318107085602440f28235037a017409a807881230274079406d89ca139c16a82bf03c101760bd833d00ba044c05d8091048201b2083c06302f619540c8810f01760904007406382f6096c123865500c607f4083410f82f60cf41b987070632043c32a413783d61892036c23500d9004e3278097026e091c00941378396332418c831d070607f400780630482096c05d409181b6024412f4131931e14144ca412784b6091c482412593ea141451241119706044206dc24701b5046e09a807904b60d14089825f053a079208ac6e3083e215c29e8b2119d61c1a088c4db0439042e31b8a830b46168408f801e81af142406b4109803a0a1a079c00f0232097a03cc65500f103c651085e913b9004e11d8013012f025c08c81e281bb078c5788be1089607dc007406180c20442044c1470111034608e80a102622462064c5cd0bfa066409940ad8516028204ec24104c5025e08980f3163602b202dc0c9019a083402d810901f9016e0c181b9014e037404e805501e206e4053805b0052006202dc0970cce046c07880c9036e033410681830372029c13380dd013a070c00086f300b6038c2fe818f01a221cc4198623087602560b382670d7a08dc04a813682131b5c0a440d18e1e0d5c0ae405b819a08340e186f301e206e400080970cce040408d80c9036e04b407f80d10b62016a04bc0f10202046c06481b7025a033410680ff014e03740688183037204240e180010de60af4071800500b70fc4085883510ea1c8402d870f022a025c0f483570831042e402882902161362084c0cd01e206e408480a68237033419c80a701e203740c181b90436162409d82bd01c5042e14a85ba8193033407881b9014e0324084c02902c503ce11e862c819306e40c1809d01ba029c07982bd019206e40c1809d01ba029c07985fd0212099c15e86bd046e04dc0c78929012b11a40ad809481e7083408480f30216025e07880a101e204b408a81c301c6164410680050de6000408080d101da09bc09586d70daa328410a804b0ba6343446984b1103221bc5658097042104361cf8a63072a1c1c1748dfe81e703c4071820d000a029c0dc8001021204040c18267013a0ac40868115067a1b5c65083b10752085446c807307d208fc27280f309d90436106810b8df20522084c1830372029c06e80550139034e0b380d2820f073c0fe8d4900e6096419b41038a8614fc19a82230fad025e2b187d90b6e16d40d5809680f3040c3164077802201dc03c41038476018a02ac05502ed03c606882b904a1037606681b90306027405381630157099c055409d81a2093c04e80ec81a7034c28c824c81b708ec13140d1932a064c08e40558206184c133824900aa1a1c00840798c26099c03c84a305ce0152064c167031d02be1338c990157197c54188bb00f900b613e82cf0059029e0668156814701cc18c409d856e039204ac15303e5000600080ce806f078412f8463006d005600a8b6704860e8a048c25b00c501a60f2825e8003000407086d50291013e11880d08007096c02740018c6e165c0c080010142000c04a86d9067a20ec076826f023a05e41b7812f062e01941708c21075a0864027406586de0c5c66185ad075230ac0b8404f848e018a026c4ef18e203f2001c5970302000405081c1015e18dc02784ad01fe000c1ab809500471b6419e883b08320c6412d8247009a046412a806304ae16ac132800f015a0ea41d6840902d603c427640038382013c25680ff0c6e165c0c08001014202bc001811d012a0cf441d8d6102f20dbc12d82471842226a001c1c1009e04fc0198003000a038c00080a102421bcc2cb80af0302190409686370522008c2b0870f10ea21cc3e08829106601941a182970b9a))) (q (q (ReplayFast.packedGroup 6 0x9c4003802d01f61c9c37a8a2112b6280406589ef0bd6062c047811510ae09841e78b211a0631ec084400582f6029c01480ed01c206d406780a702f600a4000812d000e04cc36b80ef001a02840048005001e040410080e501aa15541708cc105560b7411f8d3e801f05b42fd8407016a00545e18243022e00da002c27102421bcc09580e3000a175424e881910de2b2c55b878d165a164c2db8623096212bc1a8847700620d2c2b1870e801b05ec19e836f02f20114089811905c22a0c0b5883b075a0994001400982f6029c36b80ef01fe12b407e81b7000e04cc0c5802902420004138822f03be20641f4849d008e169c2d180e302020f142e681610092048c21a40078daa00240038169001a00240bd80a704ce001c06686d9040e00cc0aa88b9145a268c36b805b130e27f405980111496006c0c8800f003e00d4521401f804e174467f8ae306b9006e525858b134609bc01980a702f626f410b822f111a215405486e901ae252452189e9015601da008c0cd0dae27f436c8987145a22e40038155006606cc02e822d007626f4371802710aa06ac1b080ea801b029c021800d0012001c06686d9040e00ec0198155137a1b5c4c385890ba227f4059801b1496085c012822f13d2206442a8ac901be0c42004c0a7003e1b640258041001205ec13380070dae00440c8802b140a003c01ac68702da026a007c17b067a02340398c3f001d00ae0bd80a70dae001c004801f00821b64025801100561c9c187402b814e002400f80410db2012c0bd86d7000e004419984ad0e4e2884512858b003e265405386d912f209bc510805b0012001c07d817b0fa6223442b8ab30dc602ac179802b01e1004607d803500a6041410b805b007a00442c58727144900463e988570dc61c9c07889ef02da0044028404b808216c44308009000e03ec00f8709014e1b6436b805b0096215c42e8aad009e015c309805480af05ec19e826700be2a0c37f80bb02262d5405140558e4e0182027c217020a00d43e940418012010405380830079010600480070dae00d402e80a7051a1bd400f817b0db20414004800701f6016c36b80830c9e099c02086130c8a015445d87070a7a012c42b809915ce0d94497404b8dd2014a020c0fb02521b8c42b88550fa62b742c48dcd090500ae0bd82670c26191402a88bb005500d639380ca803f029c00f86d70012010c020807b0069010e6c2817a808305ec6c2803d8e4e288a01ac5b1000e003410b87090db20a3401280350e4e280201ac5b1025221844a782710e4e032c02c89dc804b05ec10282df04ce184c32280b1117602ac5a583b105ba30846268b5503c1007e053801b82f60b7c133801b03c60de40a583ae8037193c0bd82670d7205dc4948d38801b05ec16f833d06de2d2a004c17b014e00a407081b50dae003400d80e3023a001c07f80ef095a029c0bd8029024204ac09681b701fa002433382bd01561b6407280ed0e8e0e22004c007036e006c07180ff01de12b4053817b00520484379800101a21b6400480ab00ee009200dc00701fe03bc25680a702f600a409086f300021c242d8867111ee04040db861301a2017c36c80ab0011003636b80ef014e05ec01481b501c20b7c006808b01c500360bd82df000e03fc25680a700520484379800104ce19c447b8101036e184c32288bb16960d5c1b780ad122d002608e80ed00b61bcc07f80e5018209bc07784fd015212b43e986cb1af204dc40187bb01120d9423c8009050a083c02740078db21b5436b8035014e015c0bd8267000e02ac0068861003e006c5168033147227a44fe806b03b604a40208a4b130e22e4019817b00b6268c371826f10ae2c7457384db15922e0c0c283690a7a150c41d8111042e0d3c3e9401b803630cc0bd80a7000e02ac00f801b006a0034133803d0083035416d81e509da15545fa8a9f001e120435c403d8252076c03d86f900b61b8c42b885d155a1c9c58e88a516422b9c02d8a2112f2288c51289cf13ba09144ca8b2d09b62e0c152826f07d600741b480850509006e01a800d000e05ec03d80a70156007c43080ed00020484096801b01c5007e031805480371bcc07780e10256040402585d311b2234c1f7881910de2b2c473819d03aa0474137878d06aa158c1b5870e801b001c01a80a7001a05ec17980ab00ae099c02e807103ca036c45d814500fa0ec45a5800302ce043406e81e301aa075c35c4007806a029c02b817b072e1be40cd8007001a218402186371506047c00d8a4b145a00cc45c8987147227f44a48a4305a202a42e886e910ae215458e8b21013e007c61e84db050a12f411781028037029c02b8035000e00340218a83023e19840bd82670c26191445d84170336000c033803d051a006c0298c3300b6085c541811f0c6e21843938979144601442e886e909622aec140401b90c2066c07080ef0036039201ec2df040a0ec40f28c2104bd006e076827102421bcc00280e3025a04ac0e8805b023a006c02084af007a0192033c17b02260644034403d84de02a45738b21007a0a1c00482130b3a0d3c114821c80cb0d943df8873052e01bc2b0870e808705ec13386130c8a22ec0bb80b10e0e01d4125825c8083074409681210de6006c258800501c605ec000812b0082028402f86611506042c00181ad0175010625784b104de) (ReplayFast.packedGroup 5 0x20d43dd85ed01ea170c14d816f0cce0eec3114009800603b4003813301c2062c002811d04de016c0bd800d06ae0dcc039818f081e2d1c2e585cd033a13040a740038daa1b5c05386a7000a016c00380cd002203ec004861f0c9e000c007828d15aa1c9c51c8a0f1172268c4b481ff011e215456e808713fa023c42b8b2118f6215456e865715ce2c740c586f9022a0f2c1e785e306da03142d1400f8c9e05ec19e80971076049c18e4003814e0024327801101f60334002805b000e2884450895b140226544bc89ef019628b44e7818b011e17ac137885715ce2c84152828306421c1c29e80030416031a004c01101f60334002805b000e05ec1cb86f90012003c51c88b91346261c4b481ff016627f4525826f0dc6062c06183130b16215c58e8b210029003e0038005019a004407d800e8023029c066800500b6001c0088db30336076c09880e7007e004c00d810504421bd41b28ad50e4e28844ad89ef17c6288c0c582970b1219a2009c007024a1c9c510895b12f227bc2ec8a228023029c06686a7000a016c00386f90022187c00b801b051a2b543938a391172004a00dc17b023607640064017814e004432780cd000a016c0038a2112b626544bc89ef145a062c04785eb04de273c42b8ae716420a3c26082830b120c8451187071a9a14f412284c280230334002805b000e05ec1cb86f9002228e445c89a3130e25a40ff89fd149609bc0c5808f0b16215c42a8b1d16420a3c1178b83002b005c2d14011800e0014066800f8e4e0022006c17b067a008c18c81131505002602d8a2112b626544bc89ef145a28940c5808f0bd609bc4e7858b03f5001636c86d5014e00540068015042e029c0048081000a001c0bd86d7051a003c56a8011005a09c451c8a4b12d207fc4fe858b031607ec04740158012029c003817b0c9e005419e836f02f201e441d8c25005e080c0978d3904e6078c0e48d8c802b05ec05386d70c3e002404080050d4e001c37c828d15aa00b40078011147222e4516801392d207fc4fe818b011e215c58e8ae716420a3c631864b18f60a6c1c3821d06ce168a008c271005a1c9c37a8a2112b627bc2f5818b011e215c58e8ae716420a3c68187d3050e31ec647829b0b1a0084156801c801f13bc0cd804d14ce0354170819719810026004800501f6029c00380cd001a1b5c146821715aa00b4138800f0e4e28e452580b304d625a2007c0fb1442256c51280cb04d50026053864f019a1b5c30f800501f61a9c00386f900260a3456a802d001228e450788b9145a02cc4fe896903fe062c047811510ae0f3c58e8ae71642192c63d829b070e00842c785a28013)) (q (ReplayFast.packedGroup 3 0x3b40038133000a047409081570bb2002c07140018daa0334001817b0002002601481568003000c01980e101de03b4002811d04de04b4003813300b6000409081b50de617640718157001202841b2800d01fe06dc2568745122e0324614400d81de003c0068198801f062c2e685ed0202039c20380e50b9206fc0ce80be801b03bc25784cf031609bc09585a30982208c3df88110f76024c6348039030e0a1c0cf80b701ca12fc1a8801d16661df40808cd90932158c03f85868013000c002811d01de03b40708007026604842ec80e30de606d4000818b04de04ac02d800901fe06dc256874501921e4c365819907d2) (ReplayFast.packedGroup 0 0x190db21b5c36a80cd000605ec004800300660384077800101fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  intro h45 h58 h59 h64 h112 h122
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1043,(R Z4124 u112 112),Z1043,Z1043⟩,Z1775,Z2682⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3900,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1283,(R u71 Z1991 71),Z2835⟩,⟨⟨Z577,Z3988,Z577,Z577⟩,Z1428,Z2232,(R u122 Z3202 122)⟩,⟨⟨Z847,Z4059,Z847,Z847⟩,Z1571,(R u64 Z2449 64),Z3433⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3782,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1099 70),(R Z4140 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1825,Z2704⟩,⟨⟨Z425,(R Z3923 u112 112),Z425,Z425⟩,Z1354,Z2040,Z2855⟩,⟨⟨(R u6 Z635 6),Z4010,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1481,Z2269,(R u64 Z3267 64)⟩,⟨⟨Z902,Z4075,Z902,Z902⟩,Z1618,(R Z2562 u58 58),Z3508⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1881,Z2760⟩,⟨⟨Z484,Z3942,Z484,Z484⟩,Z1383,Z2126,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z694 7),Z4027,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,Z2341,(R u64 Z3283 64)⟩,⟨⟨Z937,Z4091,Z937,Z937⟩,(R u65 Z1679 65),Z2639,Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3866,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1200,(R u70 Z1938 70),Z2794⟩,⟨⟨Z526,(R Z3964 u112 112),Z526,Z526⟩,Z1407,Z2205,Z3052⟩,⟨⟨Z758,Z4043,Z758,Z758⟩,Z1545,Z2390,Z3351⟩,⟨⟨Z1000,Z4107,Z1000,Z1000⟩,Z1742,Z2657,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1053 u69 69),Z4128,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2686⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3906,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1294 u58 58),(R u71 Z1999 71),Z2839⟩,⟨⟨Z583,Z3993,Z583,Z583⟩,Z1451,Z2237,Z3211⟩,⟨⟨Z858,Z4063,Z858,Z858⟩,Z1576,(R u57 Z2490 57),Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3787,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1105,(R Z4144 u112 112),Z1105,Z1105⟩,Z1837,Z2736⟩,⟨⟨Z437,Z3927,Z437,Z437⟩,(R (R Z1371 u89 89) u123 123),(R Z2061 u112 112),Z2863⟩,⟨⟨(R u70 Z661 70),Z4014,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R Z2275 u112 112),(R u64 Z3271 64)⟩,⟨⟨Z913,Z4079,Z913,Z913⟩,(R Z1635 u128 128),(R Z2567 u58 58),Z3519⟩⟩,⟨⟨⟨Z188,Z3835,Z188,Z188⟩,⟨(R u71 Z1155 71),Z4160,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,Z2771⟩,⟨⟨Z496,Z3950,Z496,Z496⟩,Z1387,(R Z2142 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z714 71),Z4031,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,(R Z2353 u45 45),Z3319⟩,⟨⟨Z947,Z4095,Z947,Z947⟩,Z1698,(R (R Z2644 u113 113) u123 123),Z3582⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3875,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1210,(R u70 Z1946 70),Z2807⟩,⟨⟨Z551,Z3972,Z551,Z551⟩,Z1411,(R (R Z2220 u105 105) u123 123),(R u122 Z3094 122)⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,Z1550,Z2420,Z3375⟩,⟨⟨Z1004,Z4112,Z1004,Z1004⟩,Z1746,Z2661,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1071 6),(R (R Z4132 u45 45) u112 112),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1794,Z2691⟩,⟨⟨(R u1 Z370 1),Z3912,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1322,(R u71 Z2004 71),Z2844⟩,⟨⟨Z612,(R Z3998 u45 45),Z612,Z612⟩,Z1457,Z2241,Z3257⟩,⟨⟨Z872,Z4067,Z872,Z872⟩,Z1584,(R u57 Z2499 57),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1124 7),Z4148,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1847,(R Z2750 u125 125)⟩,⟨⟨Z463,Z3933,Z463,Z463⟩,Z1375,(R u57 Z2074 57),Z2898⟩,⟨⟨(R u70 Z670 70),Z4018,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2317,(R u64 Z3275 64)⟩,⟨⟨Z924,Z4083,Z924,Z924⟩,(R Z1639 u128 128),Z2594,Z3563⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3841,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1181,Z4164,Z1181,Z1181⟩,(R Z1901 u69 69),Z2782⟩,⟨⟨Z506,Z3954,Z506,Z506⟩,Z1391,Z2185,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z723 71),Z4035,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1528,Z2363,Z3327⟩,⟨⟨Z951,Z4099,Z951,Z951⟩,Z1720,Z2649,Z3594⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3881,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2817⟩,⟨⟨Z559,Z3976,Z559,Z559⟩,Z1415,Z2224,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z798 1),Z4051,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,Z2425,Z3382⟩,⟨⟨Z1022,Z4116,Z1022,Z1022⟩,Z1754,Z2667,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R u70 Z1086 70),(R Z4136 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,Z2695⟩,⟨⟨(R u65 Z399 65),Z3918,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1345 u59 59),Z2022,Z2849⟩,⟨⟨Z622,Z4004,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),Z2258,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z896,Z4071,Z896,Z896⟩,Z1589,Z2553,Z3486⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2754⟩,⟨⟨Z477,Z3937,Z477,Z477⟩,Z1379,Z2119,(R Z2909 u128 128)⟩,⟨⟨(R u70 Z677 70),Z4022,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,(R (R Z2327 u105 105) u125 125),(R u64 Z3279 64)⟩,⟨⟨Z929,Z4087,Z929,Z929⟩,(R u1 Z1650 1),(R Z2618 u59 59),Z3569⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3860,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1193,(R u6 Z1914 6),Z2790⟩,⟨⟨Z519,Z3960,Z519,Z519⟩,Z1400,(R Z2195 u59 59),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z730 71),(R Z4039 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1535,Z2382,Z3335⟩,⟨⟨Z977,Z4103,Z977,Z977⟩,Z1727,Z2653,Z3610⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3886,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),(R u7 Z1976 7),Z2823⟩,⟨⟨Z569,Z3982,Z569,Z569⟩,Z1421,Z2228,Z3158⟩,⟨⟨(R u65 Z824 65),(R Z4055 u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1566,(R Z2433 u112 112),Z3388⟩,⟨⟨Z1035,Z4120,Z1035,Z1035⟩,Z1768,Z2678,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3718,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1045,Z4125,Z1045,Z1045⟩,Z1777,Z2683⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3901,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1291 u58 58),(R u71 Z1993 71),Z2836⟩,⟨⟨Z578,Z3989,Z578,Z578⟩,Z1430,Z2234,(R u122 Z3203 122)⟩,⟨⟨Z849,Z4060,Z849,Z849⟩,Z1572,Z2450,Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3783,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1100 70),(R Z4141 u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,Z2721⟩,⟨⟨Z431,(R Z3924 u112 112),Z431,Z431⟩,Z1356,Z2043,Z2857⟩,⟨⟨(R u6 Z650 6),Z4011,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,(R Z2270 u112 112),(R u64 Z3268 64)⟩,⟨⟨Z903,Z4076,Z903,Z903⟩,Z1621,(R Z2563 u58 58),Z3509⟩⟩,⟨⟨⟨Z163,Z3828,Z163,Z163⟩,⟨(R u71 Z1150 71),Z4157,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,Z2764⟩,⟨⟨Z487,Z3944,Z487,Z487⟩,Z1384,(R Z2138 u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z697 7),Z4028,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1516,Z2342,(R u64 Z3284 64)⟩,⟨⟨Z939,Z4092,Z939,Z939⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2641 u113 113) u123 123),Z3577⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3868,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1202,(R u70 Z1940 70),Z2804⟩,⟨⟨Z527,Z3966,Z527,Z527⟩,Z1408,Z2214,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z760,Z4044,Z760,Z760⟩,Z1546,Z2392,Z3353⟩,⟨⟨Z1001,Z4109,Z1001,Z1001⟩,Z1743,Z2658,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,Z4129,Z1057,Z1057⟩,Z1784,Z2687⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3907,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),(R u71 Z2000 71),Z2840⟩,⟨⟨Z586,Z3994,Z586,Z586⟩,Z1453,Z2238,(R u64 Z3219 64)⟩,⟨⟨Z860,Z4064,Z860,Z860⟩,Z1578,(R u57 Z2493 57),Z3446⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z1110,(R Z4145 u112 112),Z1110,Z1110⟩,Z1839,Z2742⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,(R (R Z1372 u89 89) u123 123),(R Z2063 u112 112),Z2882⟩,⟨⟨(R u70 Z664 70),Z4015,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2304,(R u64 Z3272 64)⟩,⟨⟨Z916,Z4080,Z916,Z916⟩,(R Z1636 u128 128),(R u122 Z2581 122),Z3521⟩⟩,⟨⟨⟨Z189,Z3837,Z189,Z189⟩,⟨(R u71 Z1156 71),Z4161,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,Z2777⟩,⟨⟨Z501,Z3951,Z501,Z501⟩,Z1388,(R Z2143 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z717 71),Z4032,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1520,Z2360,Z3320⟩,⟨⟨Z948,Z4096,Z948,Z948⟩,Z1701,(R (R Z2646 u113 113) u123 123),Z3589⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3876,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1212,(R u70 Z1947 70),Z2811⟩,⟨⟨Z552,Z3973,Z552,Z552⟩,Z1412,(R Z2221 u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R Z787 u112 112),Z4048,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1553,Z2421,Z3376⟩,⟨⟨Z1013,Z4113,Z1013,Z1013⟩,Z1749,Z2662,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1074 6),(R Z4133 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1795,Z2692⟩,⟨⟨(R u1 Z373 1),Z3913,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1328,Z2005,Z2845⟩,⟨⟨Z616,(R Z3999 u112 112),Z616,Z616⟩,Z1462,Z2242,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z873,(R Z4068 u45 45),Z873,Z873⟩,Z1585,(R u57 Z2503 57),Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1127 7),Z4149,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,Z1376,(R u57 Z2078 57),(R Z2906 u128 128)⟩,⟨⟨(R u70 Z673 70),Z4019,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R (R Z2323 u105 105) u125 125),(R u64 Z3276 64)⟩,⟨⟨Z925,Z4084,Z925,Z925⟩,Z1640,Z2600,Z3564⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1187,Z4165,Z1187,Z1187⟩,Z1905,Z2783⟩,⟨⟨Z507,Z3956,Z507,Z507⟩,Z1393,(R Z2191 u59 59),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z726 71),Z4036,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,Z2365,Z3328⟩,⟨⟨Z973,Z4100,Z973,Z973⟩,Z1721,Z2650,Z3596⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3882,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1225 57),Z1952,Z2819⟩,⟨⟨Z560,Z3977,Z560,Z560⟩,Z1418,Z2225,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z804 1),Z4052,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1563,Z2427,Z3384⟩,⟨⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1757,Z2674,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3776,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1089 70),(R Z4137 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1820,Z2696⟩,⟨⟨(R u65 Z405 65),Z3920,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1346 u59 59),Z2028,Z2850⟩,⟨⟨Z625,Z4006,Z625,Z625⟩,(R Z1478 u125 125),Z2259,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z897,Z4072,Z897,Z897⟩,Z1614,Z2554,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3810,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2755⟩,⟨⟨Z478,Z3938,Z478,Z478⟩,Z1380,Z2121,(R Z2910 u128 128)⟩,⟨⟨(R u70 Z679 70),(R Z4023 u45 45),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,(R (R Z2328 u105 105) u125 125),(R u64 Z3280 64)⟩,⟨⟨Z931,Z4088,Z931,Z931⟩,(R u1 Z1653 1),(R Z2620 u59 59),Z3570⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3861,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1194,(R u6 Z1915 6),Z2791⟩,⟨⟨Z521,(R Z3961 u45 45),Z521,Z521⟩,Z1402,(R Z2196 u59 59),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z732 71),(R Z4040 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2387,Z3337⟩,⟨⟨Z981,(R Z4104 u45 45),Z981,Z981⟩,Z1730,Z2654,Z3611⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3896,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1235 57),(R u7 Z1977 7),Z2824⟩,⟨⟨Z571,Z3984,Z571,Z571⟩,Z1423,Z2229,(R u64 Z3172 64)⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1567,(R u64 Z2438 64),Z3390⟩,⟨⟨Z1037,Z4121,Z1037,Z1037⟩,Z1769,Z2679,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,Z4126,Z1048,Z1048⟩,Z1778,Z2684⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3902,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1292 u58 58),(R u71 Z1994 71),Z2837⟩,⟨⟨Z579,Z3990,Z579,Z579⟩,Z1442,Z2235,Z3204⟩,⟨⟨Z854,Z4061,Z854,Z854⟩,Z1573,(R u64 Z2455 64),Z3439⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3784,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1102 70),(R Z4142 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,Z2722⟩,⟨⟨Z433,Z3925,Z433,Z433⟩,Z1365,Z2049,Z2858⟩,⟨⟨(R u6 Z653 6),Z4012,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1485,(R Z2271 u112 112),(R u64 Z3269 64)⟩,⟨⟨Z905,Z4077,Z905,Z905⟩,Z1624,(R Z2565 u58 58),Z3512⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨(R u71 Z1152 71),Z4158,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1884,Z2766⟩,⟨⟨Z490,Z3946,Z490,Z490⟩,Z1385,(R Z2140 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z703 7),Z4029,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2346,Z3317⟩,⟨⟨Z942,(R Z4093 u45 45),Z942,Z942⟩,Z1693,(R (R Z2642 u113 113) u123 123),Z3578⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3873,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1204,(R u70 Z1941 70),Z2805⟩,⟨⟨Z549,Z3968,Z549,Z549⟩,Z1409,(R (R Z2217 u105 105) u123 123),(R u122 Z3092 122)⟩,⟨⟨Z763,Z4045,Z763,Z763⟩,Z1547,Z2401,Z3372⟩,⟨⟨Z1002,Z4110,Z1002,Z1002⟩,Z1744,Z2659,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1060 6),Z4130,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2689⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,(R u71 Z2002 71),Z2841⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3996,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1454,Z2239,(R u64 Z3221 64)⟩,⟨⟨Z863,Z4065,Z863,Z863⟩,Z1579,(R u57 Z2496 57),Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1120 7),(R Z4146 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z450,Z3930,Z450,Z450⟩,(R Z1373 u123 123),(R u57 Z2067 57),Z2886⟩,⟨⟨(R u70 Z667 70),Z4016,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1493,Z2306,(R u64 Z3273 64)⟩,⟨⟨Z919,(R Z4081 u45 45),Z919,Z919⟩,(R Z1637 u128 128),Z2583,Z3545⟩⟩,⟨⟨⟨Z190,Z3839,Z190,Z190⟩,⟨Z1158,Z4162,Z1158,Z1158⟩,Z1892,Z2780⟩,⟨⟨Z503,Z3952,Z503,Z503⟩,Z1389,(R u122 Z2160 122),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z720 71),Z4033,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1522,Z2361,Z3321⟩,⟨⟨Z949,Z4097,Z949,Z949⟩,Z1707,Z2647,Z3591⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3877,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1214,(R u70 Z1949 70),Z2812⟩,⟨⟨Z553,Z3974,Z553,Z553⟩,Z1413,(R (R Z2222 u105 105) u123 123),(R u57 Z3106 57)⟩,⟨⟨(R Z789 u112 112),Z4049,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1558,Z2422,Z3378⟩,⟨⟨Z1017,(R Z4114 u45 45),Z1017,Z1017⟩,Z1751,Z2663,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1076 6),(R Z4134 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,Z2693⟩,⟨⟨(R u1 Z379 1),Z3914,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1330,Z2011,Z2846⟩,⟨⟨Z618,(R Z4000 u112 112),Z618,Z618⟩,Z1468,Z2243,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z882,(R Z4069 u112 112),Z882,Z882⟩,Z1586,(R u57 Z2505 57),Z3481⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z473,Z3935,Z473,Z473⟩,Z1377,(R u57 Z2080 57),(R Z2907 u128 128)⟩,⟨⟨(R u70 Z674 70),Z4020,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1505,(R Z2324 u105 105),(R u64 Z3277 64)⟩,⟨⟨Z926,Z4085,Z926,Z926⟩,(R u1 Z1647 1),(R Z2615 u59 59),Z3566⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1190,Z4166,Z1190,Z1190⟩,(R u6 Z1909 6),Z2787⟩,⟨⟨Z510,Z3957,Z510,Z510⟩,Z1394,(R Z2193 u59 59),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z727 71),Z4037,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1533,(R Z2377 u112 112),Z3331⟩,⟨⟨Z975,Z4101,Z975,Z975⟩,Z1724,Z2651,Z3598⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3883,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1226 57),(R u7 Z1965 7),Z2820⟩,⟨⟨Z565,Z3978,Z565,Z565⟩,Z1419,Z2226,(R u57 Z3118 57)⟩,⟨⟨Z814,Z4053,Z814,Z814⟩,Z1564,(R Z2430 u112 112),Z3385⟩,⟨⟨Z1032,Z4118,Z1032,Z1032⟩,Z1760,Z2675,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3778,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1091 70),(R Z4138 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1823,Z2697⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3921 u45 45),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1347 u59 59),Z2035,Z2853⟩,⟨⟨(R Z627 u69 69),Z4008,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2264,(R u64 Z3265 64)⟩,⟨⟨Z898,Z4073,Z898,Z898⟩,Z1615,Z2557,Z3496⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1874 u5 5) u45 45),Z2758⟩,⟨⟨Z480,Z3940,Z480,Z480⟩,Z1381,Z2122,(R Z2911 u128 128)⟩,⟨⟨Z686,(R Z4024 u112 112),Z686,Z686⟩,Z1511,Z2329,(R u64 Z3281 64)⟩,⟨⟨Z933,Z4089,Z933,Z933⟩,(R u65 Z1670 65),Z2627,Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,(R u6 Z1925 6),Z2792⟩,⟨⟨Z522,(R Z3962 u45 45),Z522,Z522⟩,Z1404,Z2201,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z746,Z4041,Z746,Z746⟩,Z1540,Z2388,Z3339⟩,⟨⟨Z998,(R Z4105 u112 112),Z998,Z998⟩,Z1731,Z2655,Z3613⟩⟩,⟨⟨⟨Z315,Z3897,Z315,Z315⟩,Z1269,(R u7 Z1978 7),Z2833⟩,⟨⟨Z574,Z3986,Z574,Z574⟩,Z1425,Z2230,(R Z3183 u58 58)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4057,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1569,(R u64 Z2441 64),Z3424⟩,⟨⟨Z1039,Z4122,Z1039,Z1039⟩,Z1773,Z2680,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,Z2685⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3904,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1293 u58 58),(R u71 Z1997 71),Z2838⟩,⟨⟨Z580,Z3992,Z580,Z580⟩,Z1450,Z2236,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z856,Z4062,Z856,Z856⟩,Z1575,Z2457,Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3786,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1103 70),(R Z4143 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1833,Z2726⟩,⟨⟨Z434,Z3926,Z434,Z434⟩,(R (R Z1370 u89 89) u123 123),(R Z2059 u112 112),Z2859⟩,⟨⟨Z656,Z4013,Z656,Z656⟩,Z1486,(R Z2272 u112 112),(R u64 Z3270 64)⟩,⟨⟨Z907,Z4078,Z907,Z907⟩,Z1634,(R Z2566 u58 58),Z3515⟩⟩,⟨⟨⟨Z187,Z3833,Z187,Z187⟩,⟨(R u71 Z1153 71),Z4159,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1886,Z2770⟩,⟨⟨Z493,Z3948,Z493,Z493⟩,Z1386,(R Z2141 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z706 7),Z4030,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,Z2348,Z3318⟩,⟨⟨Z945,(R Z4094 u112 112),Z945,Z945⟩,Z1696,(R Z2643 u113 113),Z3579⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3874,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1207,(R u70 Z1944 70),Z2806⟩,⟨⟨Z550,Z3970,Z550,Z550⟩,Z1410,(R (R Z2219 u105 105) u123 123),(R u122 Z3093 122)⟩,⟨⟨Z771,Z4046,Z771,Z771⟩,Z1549,Z2419,Z3373⟩,⟨⟨Z1003,Z4111,Z1003,Z1003⟩,Z1745,Z2660,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1065 6),Z4131,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1789,Z2690⟩,⟨⟨Z368,Z3910,Z368,Z368⟩,(R Z1316 u89 89),(R u71 Z2003 71),Z2843⟩,⟨⟨Z609,(R Z3997 u45 45),Z609,Z609⟩,Z1456,Z2240,(R Z3237 u59 59)⟩,⟨⟨Z866,Z4066,Z866,Z866⟩,Z1581,(R u57 Z2497 57),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1122 7),Z4147,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1846,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2072 57),Z2892⟩,⟨⟨(R u70 Z668 70),Z4017,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1494,Z2311,(R u64 Z3274 64)⟩,⟨⟨Z921,(R Z4082 u112 112),Z921,Z921⟩,(R Z1638 u128 128),(R Z2590 u113 113),Z3546⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3840,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1163,Z4163,Z1163,Z1163⟩,Z1895,Z2781⟩,⟨⟨Z504,Z3953,Z504,Z504⟩,Z1390,Z2170,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z721 71),Z4034,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1523,Z2362,Z3325⟩,⟨⟨Z950,Z4098,Z950,Z950⟩,Z1710,Z2648,Z3593⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3880,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1220 57),(R u70 Z1950 70),Z2813⟩,⟨⟨Z554,Z3975,Z554,Z554⟩,Z1414,Z2223,(R u57 Z3110 57)⟩,⟨⟨Z792,Z4050,Z792,Z792⟩,Z1561,Z2424,Z3380⟩,⟨⟨Z1019,(R Z4115 u112 112),Z1019,Z1019⟩,Z1752,Z2664,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1077 6),(R Z4135 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,Z2694⟩,⟨⟨(R u65 Z396 65),Z3916,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1344 u59 59),Z2016,Z2847⟩,⟨⟨Z619,Z4002,Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),Z2257,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z895,Z4070,Z895,Z895⟩,Z1587,Z2541,Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,Z2753⟩,⟨⟨Z474,Z3936,Z474,Z474⟩,Z1378,Z2117,Z2908⟩,⟨⟨(R u70 Z676 70),Z4021,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,(R (R Z2325 u105 105) u125 125),(R u64 Z3278 64)⟩,⟨⟨Z928,Z4086,Z928,Z928⟩,(R u1 Z1649 1),(R Z2616 u59 59),Z3568⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1191,Z4167,Z1191,Z1191⟩,(R u6 Z1912 6),Z2788⟩,⟨⟨Z516,Z3958,Z516,Z516⟩,Z1395,(R Z2194 u59 59),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z729 71),Z4038,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,(R Z2381 u112 112),Z3333⟩,⟨⟨Z976,Z4102,Z976,Z976⟩,Z1725,Z2652,Z3602⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3884,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2821⟩,⟨⟨Z566,Z3980,Z566,Z566⟩,Z1420,Z2227,(R u57 Z3123 57)⟩,⟨⟨(R u65 Z821 65),(R Z4054 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1565,(R Z2432 u112 112),Z3386⟩,⟨⟨Z1034,Z4119,Z1034,Z1034⟩,Z1763,Z2676,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3780,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1093 70),(R Z4139 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1824,Z2700⟩,⟨⟨Z421,(R Z3922 u45 45),Z421,Z421⟩,(R Z1348 u59 59),Z2038,Z2854⟩,⟨⟨Z633,Z4009,Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),Z2265,(R u64 Z3266 64)⟩,⟨⟨Z900,Z4074,Z900,Z900⟩,Z1616,Z2560,Z3500⟩⟩,⟨⟨⟨Z161,Z3817,Z161,Z161⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,Z2759⟩,⟨⟨Z481,Z3941,Z481,Z481⟩,Z1382,Z2124,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z691 7),Z4025,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2340,(R u64 Z3282 64)⟩,⟨⟨Z935,Z4090,Z935,Z935⟩,(R u65 Z1673 65),Z2630,Z3574⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1198,(R u70 Z1935 70),Z2793⟩,⟨⟨Z525,(R Z3963 u112 112),Z525,Z525⟩,Z1406,Z2203,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z752,Z4042,Z752,Z752⟩,Z1541,Z2389,Z3341⟩,⟨⟨Z999,Z4106,Z999,Z999⟩,Z1741,Z2656,Z3620⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3898,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1277,(R u71 Z1988 71),Z2834⟩,⟨⟨Z575,Z3987,Z575,Z575⟩,Z1427,Z2231,(R u122 Z3201 122)⟩,⟨⟨Z845,Z4058,Z845,Z845⟩,Z1570,(R u64 Z2443 64),Z3432⟩,⟨⟨Z1041,(R Z4123 u45 45),Z1041,Z1041⟩,Z1774,Z2681,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
