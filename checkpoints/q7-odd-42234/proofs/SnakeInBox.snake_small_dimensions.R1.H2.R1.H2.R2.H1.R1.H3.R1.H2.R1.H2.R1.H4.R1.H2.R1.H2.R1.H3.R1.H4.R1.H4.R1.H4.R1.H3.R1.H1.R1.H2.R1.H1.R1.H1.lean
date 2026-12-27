import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1836905 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644087928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 14832738507) (lf 1630363545428901930)) (node (node (lf 46732801155093) (lf 12214255668) (lf 46732801155093) (lf 46732801155093)) (lf 31339772715033) (lf 999917328870719638) (lf 1859795)) (node (node (lf 10537361557) (lf 131955623329876) (lf 10537361557) (lf 10537361557)) (lf 106115691372719) (lf 123709890928797) (lf 141304358904001)) (node (lf 56628003282983) (lf 1630279) (lf 6778560549) (lf 3440975))) (node (node (node (lf 1351813) (lf 15301927012) (lf 1351813) (lf 1351813)) (lf 91882494582086001678942224) (lf 14966972615) (lf 8389533797)) (node (node (lf 118208171548823) (lf 105565330604086) (lf 118208171548823) (lf 118208171548823)) (lf 864792845495894168) (lf 66526963769369) (lf 141303956185305)) (node (node (lf 14966595743) (lf 128657491050586) (lf 14966595743) (lf 14966595743)) (lf 9371810785588483047582) (lf 123710025162959) (lf 3383707)) (node (lf 8486285992611741450374) (lf 127008023044291) (lf 131407277777123) (lf 3473761))) (node (node (node (lf 1679517) (lf 1187964) (lf 1679517) (lf 1679517)) (lf 12282388643) (lf 14698586323) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 126456320278586) (lf 88520954929301) (lf 88520954929301)) (lf 855787295844221082) (lf 136903761928345) (lf 1720444884026638398)) (node (node (lf 106113677910169) (lf 128658296356966) (lf 106113677910169) (lf 106113677910169)) (lf 141300197630113) (lf 9371954918370892693662) (lf 3375401)) (node (lf 8560118005452542083208) (lf 128107668906183) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 1319057) (lf 139648178307096) (lf 1319057) (lf 1319057)) (lf 101717107957927) (lf 990910679573217476) (lf 9372026984762365821102)) (node (node (lf 10404224882845128286226) (lf 139650862661696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565801365676) (lf 990912328639266970) (lf 70927023808609)) (node (lf 15235080355) (lf 8338874188302428700867) (lf 8302034753247350751392) (lf 3391803)) (node (lf 1053944579064430763) (lf 129206509478091) (lf 132506789404841) (lf 10201636888)))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 990906280989769924) (lf 129207851638955)) (node (node (lf 702645114753925252) (lf 14227767348) (lf 702645114753925252) (lf 702645114753925252)) (lf 31339638497305) (lf 66526426882133) (lf 1024121)) (node (node (lf 12684894365) (lf 119861129461846) (lf 12684894365) (lf 12684894365)) (lf 140200686117023) (lf 53332690034775) (lf 141303956119745)) (node (lf 56628540203047) (lf 56630151028807) (lf 127558718603460) (lf 3424599))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (lf 106114751783081) (lf 1712209) (lf 62129856929895)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 1414164371881811994) (lf 136904298930391) (lf 140754200363224)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 96718788228421268288241712) (lf 140202833862815) (lf 3244301)) (node (lf 1384489) (lf 8486466154191170060422) (lf 131407277777063) (lf 3359079))) (node (node (node (lf 1302663) (lf 102264782405656) (lf 1302663) (lf 1302663)) (lf 837769598262853778) (lf 14430134467) (lf 140203907735759)) (node (node (lf 101715094462601) (lf 139650460008506) (lf 101715094462601) (lf 101715094462601)) (lf 1548349) (lf 1558297154291458074) (lf 140203773386943)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595480224) (lf 106390194929471084095471648) (lf 3162411)) (node (lf 58827831877675) (lf 128106595131529) (lf 57731273269289) (lf 3473785))) (node (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 990910679573102740) (lf 111225898279995991730552880)) (node (node (lf 120409073885339) (lf 125357748158536) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244535) (lf 53332555817037) (lf 70926889590897)) (node (lf 1351717) (lf 117111478853827) (lf 9445746396616225063072) (lf 3440961)) (node (lf 368677) (lf 120410416439491) (lf 136905372803301) (lf 12214902838)))) (node (node (node (node (lf 1597587) (lf 1105972) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 100949364644900102929465414) (lf 129207784521898)) (node (node (lf 47830433718291) (lf 15301640244) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719529) (lf 53332287348761) (lf 1024101)) (node (node (lf 14832607389) (lf 128657222615126) (lf 14832607389) (lf 14832607389)) (lf 140200551866543) (lf 69825498701855) (lf 3187075)) (node (lf 100617059377319) (lf 98531217821735768159698950) (lf 127558718357668) (lf 3359067))) (node (node (node (lf 1630343) (lf 10200743953) (lf 1630343) (lf 1630343)) (lf 132503030833321) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 7896026202252887867526) (lf 131953610063926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916399648939) (lf 123709622493385) (lf 1153058409375531192)) (node (node (lf 1318945) (lf 15033401440) (lf 1318945) (lf 1318945)) (lf 106115691421881) (lf 140202699612367) (lf 3375385)) (node (lf 89464347826477860678565896) (lf 57729796874311) (lf 1071984270166999206) (lf 3506535))) (node (node (node (lf 1695903) (lf 117657945423896) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 1744981) (lf 131407411994799)) (node (node (lf 7969714099905612644488) (lf 119859653066816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860085) (lf 122610379350171) (lf 1153061708313116862)) (node (node (lf 8265006124671624773776) (lf 139653681234026) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5033730115) (lf 141302345490653) (lf 3391797)) (node (lf 129204227498147) (lf 8560262138234951729288) (lf 66528037642313) (lf 3359103))) (node (node (node (lf 10403111059) (lf 119858042454056) (lf 10403111059) (lf 10403111059)) (lf 855785096552431766) (lf 1540279456911376406) (lf 141303419314353)) (node (node (lf 120409073868947) (lf 13422788680) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956087) (lf 53332555767885) (lf 70926889525313)) (node (lf 125905692565667) (lf 117111747322053) (lf 15369789603) (lf 3547567)) (node (lf 11879686309) (lf 981897982156300482) (lf 136904835899561) (lf 13422862408)))) (node (node (node (node (lf 172037) (lf 13422878792) (lf 172037) (lf 172037)) (lf 62126769446959) (lf 16040730831) (lf 7584178253)) (node (node (lf 47832446984211) (lf 16643981364) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297241) (lf 66526963769429) (lf 827445)) (node (node (lf 86441664369572614550798358) (lf 139652339056726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084410014100092207262) (lf 123710025195735) (lf 3449251)) (node (lf 127005338427555) (lf 127007486189767) (lf 1612349146718330918) (lf 3318163))) (node (node (node (lf 7379382255801213173892) (lf 12215001142) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 69826438324327)) (node (node (lf 84628054252200188107210772) (lf 109963645616186) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015911276699) (lf 119311307448473) (lf 1720445434923434078)) (node (node (lf 53328528777241) (lf 131956697071716) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744825) (lf 9371954918371161194702) (lf 3522841)) (node (lf 128104447402121) (lf 99135754527527676485877768) (lf 1908841) (lf 3441009))) (node (node (node (lf 270353) (lf 126454038577176) (lf 270353) (lf 270353)) (lf 1396146674501730326) (lf 117112149942421) (lf 140203773452463)) (node (node (lf 1269787) (lf 128655746220096) (lf 1269787) (lf 1269787)) (lf 68723839311917) (lf 999920078253867210) (lf 70927023841393)) (node (node (lf 11476967587) (lf 16644014200) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 141302345474257) (lf 3473719)) (node (lf 129205167055019) (lf 58829979623499) (lf 136904835916005) (lf 3473791))) (node (node (node (lf 14161240211) (lf 128654135607336) (lf 14161240211) (lf 14161240211)) (lf 31339772813353) (lf 999917878962176198) (lf 1085498367650955440)) (node (node (lf 6241361947) (lf 123159530176596) (lf 6241361947) (lf 6241361947)) (lf 106115691405495) (lf 123709890977949) (lf 70926084087873)) (node (lf 1026915284114751620) (lf 8412634141899923931268) (lf 15772442819) (lf 3424585)) (node (lf 4228259887) (lf 630859) (lf 136904835670185) (lf 15301910628))))) (node (node (node (node (node (lf 1204357) (lf 1015813) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 14027432133) (lf 131407411962059)) (node (node (lf 117108257235091) (lf 12482723892) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542185) (lf 1777753) (lf 1859763)) (node (node (lf 12684861595) (lf 136353669906516) (lf 12684861595) (lf 12684861595)) (lf 106115691372703) (lf 1008927827197264028) (lf 141304358772929)) (node (lf 56628540153895) (lf 47833655337027) (lf 128108474425541) (lf 3211601))) (node (node (node (lf 1613957) (lf 15436144742) (lf 1613957) (lf 1613957)) (lf 91882494649641645491191824) (lf 16040714439) (lf 7584129101)) (node (node (lf 118209782161559) (lf 109963377180726) (lf 118209782161559) (lf 118209782161559)) (lf 1116998273120665752) (lf 119311441764553) (lf 141303956185273)) (node (node (lf 10671579287) (lf 14630748250) (lf 10671579287) (lf 10671579287)) (lf 9371806279240076607646) (lf 140202833862871) (lf 3227913)) (node (lf 8486322021408760414342) (lf 127008023109831) (lf 128108608643271) (lf 3490145))) (node (node (node (lf 1679533) (lf 92369177608216) (lf 1679533) (lf 1679533)) (lf 12282388627) (lf 14295916739) (lf 140203907735783)) (node (node (lf 101715094462613) (lf 128655343566906) (lf 101715094462613) (lf 101715094462613)) (lf 855787295844155546) (lf 8265118743802991411352) (lf 141304358887647)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 7121298999747529801888) (lf 1843297) (lf 3424553)) (node (lf 8560118009301034123400) (lf 119311039013061) (lf 62129454243913) (lf 3375481))) (node (node (node (lf 1450129) (lf 11274715176) (lf 1450129) (lf 1450129)) (lf 105015777091751) (lf 990910679573217428) (lf 9372026984762097385646)) (node (node (lf 10404368998033204142098) (lf 116561655005256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565801365660) (lf 999919527894007962) (lf 70927023743073)) (node (lf 12013887651) (lf 1613893) (lf 9445746397716005191840) (lf 3350935)) (node (lf 1053944579064422562) (lf 120410282221763) (lf 136904835915977) (lf 11275378728)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 1695823) (lf 130857656139978)) (node (node (lf 954848892909928580) (lf 14362001460) (lf 954848892909928580) (lf 954848892909928580)) (lf 66524279119913) (lf 48934106603545) (lf 991333)) (node (node (lf 14832378013) (lf 123159664394326) (lf 14832378013) (lf 14832378013)) (lf 105015911309487) (lf 69825498701915) (lf 1157564758855909600)) (node (lf 96218610196643) (lf 56630687899719) (lf 127558718603428) (lf 3473751))) (node (node (node (lf 1122439) (lf 1015815) (lf 1122439) (lf 1122439)) (lf 132503030849705) (lf 53331750412361) (lf 69826572574827)) (node (node (lf 118209782210711) (lf 125356540198966) (lf 118209782210711) (lf 118209782210711)) (lf 1414164371814563866) (lf 136903762043081) (lf 140754200363192)) (node (node (lf 14966579351) (lf 128657893703776) (lf 14966579351) (lf 14966579351)) (lf 96718788228421268288241696) (lf 122610245099727) (lf 3162383)) (node (lf 89464347826477860678582308) (lf 8486466157489772093574) (lf 128108608413863) (lf 3408231))) (node (node (node (lf 1433735) (lf 105563317338136) (lf 1433735) (lf 1433735)) (lf 3557072917) (lf 14430134419) (lf 140203907735727)) (node (node (lf 119309428007063) (lf 109964048269376) (lf 119309428007063) (lf 119309428007063)) (lf 35738222026805) (lf 1558297154224209946) (lf 140754603065566)) (node (node (lf 123708011454617) (lf 131957099724906) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933327044768) (lf 106390194929471083827036192) (lf 3178801)) (node (lf 10994520702001000833058) (lf 8560262142083443769540) (lf 62129454227529) (lf 3187075))) (node (node (node (lf 10134659219) (lf 109962437656616) (lf 10134659219) (lf 10134659219)) (lf 855785096552530086) (lf 1761367) (lf 141303419363561)) (node (node (lf 102815008776339) (lf 126457259802696) (lf 102815008776339) (lf 102815008776339)) (lf 69823350956091) (lf 68725987057755) (lf 70926889590881)) (node (lf 55528357437477) (lf 125907571876035) (lf 15504023779) (lf 3473729)) (node (lf 11879686315) (lf 129206509461699) (lf 132506789388489) (lf 12483338298)))) (node (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 30238650343447) (lf 15435874356) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719513) (lf 66526426882121) (lf 1024085)) (node (node (lf 8117414157133615939732) (lf 131955757547606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866527) (lf 52232909938767) (lf 3195139)) (node (lf 127005338443943) (lf 118210990497987) (lf 1892455) (lf 3391835))) (node (node (node (lf 40134926082057) (lf 10201735192) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607917) (lf 132505178579145) (lf 62129856897103)) (node (node (lf 7896026205551489900678) (lf 12214829110) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103916399648923) (lf 136904298930389) (lf 1024061)) (node (node (lf 53328528793625) (lf 139653010145376) (lf 53328528793625) (lf 53328528793625)) (lf 106115691421857) (lf 140202699612319) (lf 3424537)) (node (lf 101716168335525) (lf 57729796874249) (lf 1044962122311188646) (lf 3539303))) (node (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (lf 11437260579666835849238) (lf 119311307530437) (lf 140203773485263)) (node (node (lf 7969822186296669536392) (lf 123158187999296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738221977645) (lf 121510733373595) (lf 140203706269886)) (node (node (lf 8265006124671624741008) (lf 136355548954736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13356277955) (lf 123710025212065) (lf 3359031)) (node (lf 129205167038635) (lf 8560262142083443769480) (lf 66528037642281) (lf 3383707))) (node (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (lf 855784546461073558) (lf 12617996333166656798742) (lf 132506789224625)) (node (node (lf 837756402579759250) (lf 139651399532616) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956063) (lf 68725987057749) (lf 70926889394241)) (node (lf 125905692598437) (lf 125908377215173) (lf 15772475619) (lf 3342663)) (node (lf 12684992677) (lf 1053955576194228418) (lf 128108474212521) (lf 14228168788)))) (node (node (node (node (lf 303109) (lf 14228185172) (lf 303109) (lf 303109)) (lf 35737416605737) (lf 13893198023) (lf 7584178221)) (node (node (lf 47832447049751) (lf 1015860) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184553) (lf 53332287332377) (lf 696373)) (node (node (lf 10805829787) (lf 123159932829786) (lf 10805829787) (lf 10805829787)) (lf 9371810785588751548590) (lf 123710025195727) (lf 3482023)) (node (lf 127005875298467) (lf 127008023060679) (lf 1612345848116068390) (lf 3375457))) (node (node (node (lf 7379454313395251101828) (lf 13422362641) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8855301943827497320592) (lf 8855446076609906933904) (lf 132507192090855)) (node (node (lf 84628054252196339615170568) (lf 117660227125306) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015911211163) (lf 136903762026649) (lf 1720445434923434046)) (node (node (lf 53330676293661) (lf 136354743648356) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744801) (lf 8265145767599913156766) (lf 3162395)) (node (lf 101716168319113) (lf 99135754527527676485861384) (lf 62129454243941) (lf 3457393))) (node (node (node (lf 401425) (lf 128653061865496) (lf 401425) (lf 401425)) (lf 11437260579666835849238) (lf 121510599237829) (lf 9372026984762366017742)) (node (node (lf 50031738724379) (lf 131954281152576) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311901) (lf 8191345281055680184474) (lf 70927023841377)) (node (node (lf 12013838499) (lf 139654620758136) (lf 12013838499) (lf 12013838499)) (lf 14161600707) (lf 141302345474209) (lf 3506487)) (node (lf 129205167022243) (lf 58829979639883) (lf 128108608659657) (lf 3506559))) (node (node (node (lf 7748434236364146507923) (lf 131952670539816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772813337) (lf 999917878962176150) (lf 1153054011731607728)) (node (node (lf 4093911069) (lf 125358553464916) (lf 4093911069) (lf 4093911069)) (lf 106115691405487) (lf 121510733455565) (lf 141304358969585)) (node (lf 1368103) (lf 8412670170696942895236) (lf 15772442787) (lf 3457353)) (node (lf 7449485359) (lf 6241787981) (lf 8855486620552901755048) (lf 15436128358))))) (node (node (node (node (node (lf 1335429) (lf 1089660) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 14832771277) (lf 131407411962027)) (node (node (lf 117108525670547) (lf 12885426228) (lf 117108525670547) (lf 117108525670547)) (lf 35737953542169) (lf 53332287348821) (lf 1728691)) (node (node (lf 14832345243) (lf 14228095060) (lf 14832345243) (lf 14832345243)) (lf 140200686117047) (lf 1008927826794610844) (lf 141303956250849)) (node (lf 56628003266595) (lf 56629748359235) (lf 125909316706469) (lf 3359063))) (node (node (node (lf 73735) (lf 15704580202) (lf 73735) (lf 73735)) (lf 97318524526761) (lf 16040845519) (lf 7584129069)) (node (node (lf 100615985488019) (lf 117659958689846) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 12819095707) (lf 139652607492186) (lf 12819095707) (lf 12819095707)) (lf 1581121) (lf 123710025162911) (lf 3178765)) (node (lf 8486322024707362447494) (lf 7896134315035445444742) (lf 128108608643239) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 10200973336) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550824099) (lf 14295916691) (lf 132507192058063)) (node (node (lf 119307280507029) (lf 131953878499386) (lf 119307280507029) (lf 119307280507029)) (lf 846779546229620890) (lf 1794139) (lf 141304358887615)) (node (node (lf 106113677893785) (lf 136354877866086) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933595545776) (lf 106390194929471084095537232) (lf 3457321)) (node (lf 8560118009301034107016) (lf 128107132035269) (lf 62129454243881) (lf 3424633))) (node (node (node (lf 1712273) (lf 100066832859176) (lf 1712273) (lf 1712273)) (lf 101717107859607) (lf 972894631594852500) (lf 1974385)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 105565801250972) (lf 1810525) (lf 70927023743041)) (node (lf 15235113123) (lf 55530236715075) (lf 9445746397716005126304) (lf 3375425)) (node (lf 3288703013) (lf 129206375243971) (lf 136904835915945) (lf 425989)))) (node (node (node (node (lf 1597575) (lf 11275395112) (lf 1597575) (lf 1597575)) (lf 16040452267) (lf 5436465227) (lf 130857656139946)) (node (node (lf 1237015) (lf 14630469684) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 53332287348809) (lf 991317)) (node (node (lf 12684861589) (lf 125358687682646) (lf 12684861589) (lf 12684861589)) (lf 105015911309471) (lf 53332690001999) (lf 1157564758318907584)) (node (lf 100616656707747) (lf 56630687883331) (lf 1044961022799544484) (lf 3490135))) (node (node (node (lf 1237127) (lf 1106044) (lf 1237127) (lf 1237127)) (lf 132504104607919) (lf 53331750395977) (lf 62129856929871)) (node (node (lf 6715326495144419672198) (lf 126456051843126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105016045559987) (lf 119311441666201) (lf 140754200232120)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 96718788228421268019740704) (lf 140202699612375) (lf 3211535)) (node (lf 89464347826474012186542088) (lf 8486466157489704943750) (lf 131407143297191) (lf 3424615))) (node (node (node (lf 1695879) (lf 109961363914776) (lf 1695879) (lf 1695879)) (lf 11363464596172608667668) (lf 14698569923) (lf 140203773485287)) (node (node (lf 101715094446217) (lf 116561118134336) (lf 101715094446217) (lf 101715094446217)) (lf 35738222026797) (lf 122610379350227) (lf 140754603065534)) (node (node (lf 7084274890716363292816) (lf 136355146301546) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602263833815416992) (lf 106390194929469984315408416) (lf 3211569)) (node (lf 129204361732267) (lf 7969930299079227113608) (lf 62129454227497) (lf 3219847))) (node (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 855785096552530070) (lf 1540282755513507910) (lf 132507192074417)) (node (node (lf 120407194820755) (lf 128656283091016) (lf 120407194820755) (lf 120407194820755)) (lf 35738356211759) (lf 53332555816989) (lf 70926889590849)) (node (lf 55528894308389) (lf 117111747289283) (lf 15772459235) (lf 3506497)) (node (lf 11611234469) (lf 129207314800843) (lf 132506789388457) (lf 12885991488)))) (node (node (node (node (lf 873787397950718084) (lf 12483354682) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715651750) (lf 14027448519) (lf 7584178277)) (node (node (lf 47830836387863) (lf 15704342580) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184567) (lf 48934106505241) (lf 1024053)) (node (node (lf 2080595991) (lf 136353804124246) (lf 2080595991) (lf 2080595991)) (lf 140200551833775) (lf 69825364451415) (lf 3219847)) (node (lf 127005875314855) (lf 127007083520195) (lf 61029808136231) (lf 3440987))) (node (node (node (lf 79790579942186610048679940) (lf 426001) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132504104607913) (lf 8265082710607389065360) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 139650191573046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399583387) (lf 123709622493337) (lf 8389369917)) (node (node (lf 53330676293663) (lf 126459138850916) (lf 53330676293663) (lf 53330676293663)) (lf 106115691389105) (lf 140202699579599) (lf 3473689)) (node (lf 101716705222823) (lf 99135754527527676485877828) (lf 1071984270166769830) (lf 3391851))) (node (node (node (lf 927837191354318982) (lf 123155503644696) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396149973103861798) (lf 121510330785989) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 125357211287616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738221977629) (lf 122610245066955) (lf 2105473)) (node (node (lf 2886000675) (lf 16107143280) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 141302345490649) (lf 3408183)) (node (lf 102816082649251) (lf 8560262142083443753096) (lf 62129453998121) (lf 3408255))) (node (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 1515577) (lf 122610110881991) (lf 1153054011731804368)) (node (node (lf 981871590655615122) (lf 117661971955796) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576148511) (lf 123709890978005) (lf 70926621089889)) (node (lf 774711505958748292) (lf 125908377247941) (lf 15504007363) (lf 3375433)) (node (lf 846773498580123812) (lf 1053962173398221003) (lf 136905372803273) (lf 14362386518)))) (node (node (node (node (lf 1122437) (lf 14362402902) (lf 1122437) (lf 1122437)) (lf 62126769446957) (lf 14966972619) (lf 8389484645)) (node (node (lf 100615582834835) (lf 17046683700) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184537) (lf 48933972287513) (lf 2039929)) (node (node (lf 10805829783) (lf 125358956118106) (lf 10805829783) (lf 10805829783)) (lf 9371810785588751548574) (lf 140202833862875) (lf 3514795)) (node (lf 127005875364007) (lf 118211393151171) (lf 13208364209916567142438) (lf 3408225))) (node (node (node (lf 9887797121271134814212) (lf 15033573472) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8855301943827497287824) (lf 8855446076609772716176) (lf 140203907735787)) (node (node (lf 84628054252200188107210760) (lf 123157785346106) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 102816351084699) (lf 136904298930377) (lf 1720445434923302974)) (node (node (lf 53330676293657) (lf 15301836900) (lf 53330676293657) (lf 53330676293657)) (lf 141300197728441) (lf 9371954918371161194654) (lf 3195163)) (node (lf 128105521160357) (lf 128106595147973) (lf 57731273498697) (lf 3482023))) (node (node (node (lf 663569) (lf 131951596797976) (lf 663569) (lf 663569)) (lf 1396149973036613654) (lf 119311307415701) (lf 9372026984762366017710)) (node (node (lf 50031738740763) (lf 136352327729216) (lf 50031738740763) (lf 50031738740763)) (lf 106115557187757) (lf 999920078253867162) (lf 70927023841345)) (node (node (lf 11476983971) (lf 17046683772) (lf 11476983971) (lf 11476983971)) (lf 15235342531) (lf 141302345375905) (lf 3522871)) (node (lf 837765199746654370) (lf 58829979607107) (lf 128108608659625) (lf 3539327))) (node (node (node (lf 1220629) (lf 11275305000) (lf 1220629) (lf 1220629)) (lf 35737953558569) (lf 972895731106496662) (lf 9445818464106941382832)) (node (node (lf 6241361941) (lf 126458065109076) (lf 6241361941) (lf 6241361941)) (lf 106115691405471) (lf 121510733455517) (lf 141304358969569)) (node (lf 30239321546787) (lf 8412670172895966150788) (lf 8634112179769926238370) (lf 3490121)) (node (lf 4228243495) (lf 14027432139) (lf 1925227) (lf 15704563818))))) (node (node (node (node (node (lf 1597573) (lf 17046741118) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 14832738501) (lf 131407411765419)) (node (node (lf 117108525703317) (lf 13422362676) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023605) (lf 48934106603593) (lf 15168323762)) (node (node (lf 10805813397) (lf 139652204838996) (lf 10805813397) (lf 10805813397)) (lf 140200686117039) (lf 1826911) (lf 141303956250817)) (node (lf 56628540137507) (lf 47834058006599) (lf 128108474179749) (lf 3408215))) (node (node (node (lf 319495) (lf 16107233392) (lf 319495) (lf 319495)) (lf 106114751783085) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 118208171532435) (lf 119858981978166) (lf 118208171532435) (lf 118208171532435)) (lf 1414164371881812010) (lf 119311441764505) (lf 136904835801273)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (lf 35738356162593) (lf 140202833862863) (lf 3195149)) (node (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 131407277777095) (lf 3539297))) (node (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824083) (lf 14698602707) (lf 132507192058031)) (node (node (lf 101715631349911) (lf 12483264570) (lf 101715631349911) (lf 101715631349911)) (lf 855786745484361882) (lf 1558297154291458122) (lf 141304358756543)) (node (node (lf 123705863938201) (lf 15436054630) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933595545760) (lf 106390194929471084095537184) (lf 3522857)) (node (lf 1400875) (lf 128107668906181) (lf 66527500755017) (lf 3449251))) (node (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 105015642841239) (lf 990909030104334484) (lf 7584211049)) (node (node (lf 102814874558611) (lf 123158724870216) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 53332555817045) (lf 70927023611969)) (node (lf 8338730055520019054755) (lf 55531042054213) (lf 9445746397715736690848) (lf 3408193)) (node (lf 401453) (lf 129207314784459) (lf 128108608430249) (lf 1089588)))) (node (node (node (node (lf 1335443) (lf 425991) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 7449862223) (lf 130857655943338)) (node (node (lf 30238247673875) (lf 15033172020) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023593) (lf 66526963769431) (lf 991285)) (node (node (lf 14832345237) (lf 126458199326806) (lf 14832345237) (lf 14832345237)) (lf 140200551866551) (lf 69825498701911) (lf 3162371)) (node (lf 127004935774371) (lf 56630687948871) (lf 125909249589412) (lf 3539287))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (lf 106114751766697) (lf 62128917192777) (lf 62129856929839)) (node (node (lf 7895918115861830975622) (lf 128655075131446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559963) (lf 136903762043033) (lf 136904768684216)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96718788228420168508112928) (lf 122610245099679) (lf 3293455)) (node (lf 89464347826477860678582280) (lf 1646665) (lf 1071984270166999238) (lf 3457383))) (node (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 14698569875) (lf 131407411994831)) (node (node (lf 6789122479188201341064) (lf 117660629778496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311931) (lf 122610379350219) (lf 140754602934462)) (node (node (lf 8264866511433774596240) (lf 15704490090) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4765294659) (lf 123710025212121) (lf 3309873)) (node (lf 102815948431523) (lf 8560226109437932765320) (lf 57731139051561) (lf 3416479))) (node (node (node (lf 12013707411) (lf 117659019165736) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 1540282755513507862) (lf 141303419363505)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 35738356211743) (lf 68725718605909) (lf 70926889525345)) (node (lf 125905424130211) (lf 125908377182403) (lf 15369789635) (lf 3522881)) (node (lf 12684992683) (lf 129207314768067) (lf 136904835899593) (lf 13422362629)))) (node (node (node (node (lf 73733) (lf 12886007872) (lf 73733) (lf 73733)) (lf 1450033) (lf 14966989007) (lf 8389533803)) (node (node (lf 47832447000599) (lf 16107044916) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 53332287332425) (lf 827477)) (node (node (lf 4228112411) (lf 14362312790) (lf 4228112411) (lf 4228112411)) (lf 140200551833759) (lf 52232909938719) (lf 3326211)) (node (lf 100617059360931) (lf 118211393167559) (lf 1612349146718330950) (lf 3490139))) (node (node (node (lf 6198790635083801870468) (lf 1187892) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7084346957107568115856) (lf 8855378520966094717072) (lf 69826572574799)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 105015911276715) (lf 136903762026697) (lf 2089087)) (node (node (lf 35736342732825) (lf 128658162139236) (lf 35736342732825) (lf 35736342732825)) (lf 106115691389089) (lf 140202699579551) (lf 3490073)) (node (lf 101716168335497) (lf 99135754527523827993837576) (lf 1071983720075411622) (lf 3375473))) (node (node (node (lf 139273) (lf 125354526933016) (lf 139273) (lf 139273)) (lf 1396149973103861782) (lf 121510330785941) (lf 140203773452495)) (node (node (lf 7969822190145161560200) (lf 126456722931776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311925) (lf 122610245001371) (lf 70927023841401)) (node (node (lf 11208532131) (lf 139654083887216) (lf 11208532131) (lf 11208532131)) (lf 15235326147) (lf 141302345490593) (lf 3424567)) (node (lf 129204361715875) (lf 1663051) (lf 132506789404901) (lf 3441023))) (node (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 35737953558581) (lf 122609976533143) (lf 1153054011731804336)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (lf 69823216705591) (lf 123709890977997) (lf 70926621089857)) (node (lf 1026913085091496068) (lf 7822338331541218279556) (lf 15504007331) (lf 3408201)) (node (lf 3288719399) (lf 5436448843) (lf 136905372803241) (lf 15033475168)))) (node (node (node (node (lf 1220741) (lf 15033491552) (lf 1220741) (lf 1220741)) (lf 62126769446953) (lf 16040714443) (lf 8389484589)) (node (node (lf 118207768879251) (lf 102266795671606) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 53332287234073) (lf 13872528070709319761976)) (node (node (lf 12819112095) (lf 126458467762266) (lf 12819112095) (lf 12819112095)) (lf 9371810785588751483038) (lf 123710025195679) (lf 3547567)) (node (lf 6715398561535624495238) (lf 127007486173379) (lf 1612349146650951718) (lf 3440993))) (node (node (node (lf 1417373) (lf 1015825) (lf 1417373) (lf 1417373)) (lf 12550856883) (lf 14430150867) (lf 132507192090831)) (node (node (lf 84628054252200188107194376) (lf 125356808634426) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855787295844221098) (lf 136904298930329) (lf 14093889002892771967038)) (node (node (lf 106113677910173) (lf 139653278580836) (lf 106113677910173) (lf 106113677910173)) (lf 141300197728417) (lf 9371954918371161129118) (lf 3440927)) (node (lf 8560081976655523119240) (lf 110514274869385) (lf 57731273498665) (lf 3506545))) (node (node (node (lf 1187977) (lf 10201563160) (lf 1187977) (lf 1187977)) (lf 105015777091763) (lf 121510330671253) (lf 8855513644349823500462)) (node (node (lf 50031738707987) (lf 12885917760) (lf 50031738707987) (lf 50031738707987)) (lf 106115557187741) (lf 999920078253801626) (lf 70927023808625)) (node (lf 12013854883) (lf 15235375299) (lf 9445746397716005191888) (lf 3359035)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 136905372803303) (lf 10200743941))) (node (node (node (lf 29138736029715) (lf 139649252048936) (lf 29138736029715) (lf 29138736029715)) (lf 35737953558553) (lf 999917878962077846) (lf 1153054011328954544)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 140200686117051) (lf 123709890928845) (lf 141304358969537)) (node (lf 56627600613411) (lf 8412670172896167501956) (lf 1876069) (lf 3539273)) (node (lf 7449468967) (lf 13758980293) (lf 7181262891) (lf 16107217008))))))
set_option maxRecDepth 524288 in
private def p1836905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1662594c6390d712c9e0ed82be964b0e4c23e4b238a5a1b4a590c4470d0d2c7e2fb86aa963b17c43554aa1846a19da3d4caa10f512c6e2fc8a94963317e43574b1787d60d823d6c0790f592c560ca826a96270bac4504b11833609ca55fc097157e2c3a18ec129025a267a18dc31d009e0c6a539c57714e52c3e04b849508e11ebe3d786ba837b08340ef41bb837a06ec1ea4b0d91860b3c46c4b0b84fa2c261748254960f0a843554b058b921c6e0c1871b0b2d27e601789f89607192c580c3110d992bfe25589f295fb17a42c84afb840a19ea57cc69b0d3223ea57bc43f094a118a57ac82900a92bce09484808e571f2c3954af186aa0fca577c30f04e52bb637d86a895d7076c3084ae987de182a573c64d0d952b9611f868695c71e2423647c78fae1cce3e387328f5f1ebc3ec4ae18dfe1ab256fc70713e91de63e387789563128c5584add8c722a423aec7710eb92b6e2b685888c1318241634ad980ee03ca56bc6270c192b5622f80d095a726243c54ad184921a1a546c48d15192b3e2ec85b0959b15c44c687bd82b6163a3ddc7bd0f752b2e2e18a2095931234563c38b085e0ed2562c5eb091d2b0e21f847895830bac35d4a278c620e2c51386b8957f1d6c12b4abd8bae162255dc6a706952ae61c58ab788da1e2c3d7c7bd0f5e165a55ac56d0c152ace54482568f471e943d14ab1887e25b2557c01101e229c2556c5890b4e0d82555c6830c152aa609e8a7d154f2a8c2a34aa58bb215ac2c54aa38f0a1e6a3e8c7d115431f4c3db4a9f8cc6182a420c8410d2a20da54ec29901a92a6e31485969533189c36649cb8146272a3d6ca810d0d1c6e3d7871b0eb20952302c605058d1c663d687190fae1ae254bc5d90cc52a5625586ae952704f42a34a9183061662547c497151b10bc2a24a8b8dca0bc44f88a2a95131f5c3abc7c70ead2a1e3eb8a858f8e1eb2541c5730c151d6e3c687a50eb52a0600780110af929fe10f81ae94fb025c2374a7b852e296253cc62b0d7128b63738a2c94ef0a5c1374a75833616da539c19b0b6529c61f984e293930bac4e4476f8fba0cac38fc71f0edd29be1c58a6d8c72165a535c50f0d7129a631c859894cf025c532c2e904ad298e272836308cd1d4e3a987d30e611c9e393804694c3285c1da4a5f826a0bbc196472585960caa388c72500791c3e388870e93c7111c4f142e386aa0ffc1be42e185c600fc1704a5d8882137252dc073015929660ca81c294af100c2c44a558c8e06642d84a4187462902529c40706ed2946203837c9497292c528886b0b9a23a2528c5d50b9621d2525ca4b1271293e2b5858c949b0a2401980be949723bc2e7887a8b7f16fc47585cf10ed16fe2de85bf10d5292618286ce948f0e642d74a458d0211924e5c4a71395290e2b8858a8ef71ef43bd4a418c8a16ba51fc56b0b1128f60cd826e9477155c06a4a3986de162251bc2f7140528d617886ba946705ec2d84a3182f609ba390c7210f52166a517c63d132928b62878a2b85e21af2514c50f1406289e4d7846c8f131f1c3c447858fa61e12512c21f0361288e2e08a218716165a50fc56d0c1928762b68686943715b42c54a1985a20aa250bc7a90fa61dd250ac6830c19284e13a86ac94230d4c1d34a0f81e20b1a3a3c71f0e8d1d0e3e38742941b01141ba858e941718c42cb4a09871611b24f4c2f913d1281e0ca85b0940b08fc18782c09407143c35e4a018a6a27fe32b86ca93fb0e6c2d749fb8d7226ec3cd49f9841e01524fbc4eb0a8d27d62ef86a88ea31f3c3a847378f4a1cda4f9c5f50d51167e31c859e93e31f5c38c875704a927be3a987d30ec91cee3e5873a8f8b1f143e38768881f1af420786ba93db0bc412a47cd8a461b3a39ec7cd0e7927ae39087d10d7927a611f826c93cf26242cd49e5931216623a2c71b0e89278e29589e187da138a4efc5e513bb0a6c35549db8c861b324ecc56b0bb216ba4ebc4a913ab1c2435449d3894a1aba4e8c4a50d59273e25289cd8bb21aba4e5c43f08f9272628586bc938f141c23d49c58a4611ea4e1c56f0b1d270622084f509b926fe25489a4937b26ec3ba47c386de118236fc6df0c621a7c35d87c313771f4c3e849b98a5a12024dbc2950d551d7e390875e936b0a5435649b3873626a23bec5d90d511c7638e877c936312dc35449af8f121f1c3eb49ad8fca1a5440145138c721aea1c7c513071e11b24d5c56b091d26a621f84a308f9269e2ef89a58e0a1aa24d1c7d30f5126860888503080218424cfc43f094a11ea4cbc423132d267632c842300a9266e0c785e50b65266636b86ba932f084c02a49958df61b2a4c9c1ab13231ea43e98740931f1a1415984dc931b15c4343498b8eb226263de87ae92ff1c944bf498782220b024c2c0f109b9260e04b82569303060c12a497f8c4a00f24bec5730d0d1cb62c785890be205d2393c72d0e2b00f438a872692f718a42cc470f8e1e00024bcc57907de18424bbc001007a1c3c3e5872492eb1f4c3a9497387da14c426c49718d0625824b7c2f70d7525b61cd847892d70fa41b04969830e0624389c001008e1c4c3e6872c92cf1cb4023496586ae0d543054963814611f24b0c1950b6524560b4858e89330dbc232448f86e61622244c915091223d424788f889131264244890a922b240c48a8485125d257e345868d11f5) (q (ReplayFast.packedGroup 6 0x2f9e22384af03012f9644b863111252f8e44a862b112d2f860c18bdf93e21aea5eec15d03b9271e3aa87d504ae1af404689c697b713045eb44ad895a0e6c23e4bd983360e8c5e64bd78bde1aa25dec29d17792f562608b7e97a712ac1ea4bd18bd21aaa5e7c57b03a218325e6c00d001200ba300c3f90c012f2e3f4860c979315b42c74bc780660eea5e2c56b0bae162a5e1c41d15e12f062ec8588977f17642c54bbd895e1ab248ac363122913c6318896e885b13c42164bbb885e127c2a24bb98a0e02344cf4391869e0e425dbc4a50d511c4e21f84a70303028c23d417f830205fc38944e989d210b62168544966f1dec59b4bb594ae10d25d9c0a304d92ec610f87ea975f252c21788ec975b17642f48b95085e250a5d5c36302d2293a5d4c19f174f055c2c54ba595462a325d1cba311f2121c4734ba3890a12344714ba1935e1ae25cfca0316a62e7638f87dc973705a42c54b998bd2162a5cbc21f05060ca25cac5d90bde23aa5c9c29d0d612e4617b8256971f108c1d24b8d88860dbc1b04b8b882a10d25c4c68304d92e1e2ef86aa970b12ec5c1c2990d5925de06f8976970312ec5bc4b7f8bc61aa25bec21f0fcd2dee3ae825496f30a74356428b8c2a2552070c28b01c1279614c86aa8ee709040d0400180021dca39ec18313c90a3e446850911150a2e39e8966850f0a2c147828710c50a2e434828b110924964928b79123614544854b798a16143c484492592662464284892496ef07343074b7588ca0d4c23e4b738a6a14dc0064b71882e10841e94b6f85d20b3c1944b6d812e11ca5b5c8af0c3a22aa5b4c121029d2d9e106821102cd2d960cc85b696c7076c3064b61883a182a5afc031005a11f25aec61710b92d6e09580b296af105c0324b13827a1522557caaf0d7a2ab45894b11824e03ca557c8b71456227a411c8231296187449c4aad85ee1af252dc42f00660ee22d3c539084a14fc027812b0cc6169c23e4a0b884a198c29ec04f0a8114e629e80510a71214e02680490a8120be22185790d0d20b609580ae90531d6c12c4827825602d202fc5750b5d00ee02f803a904b0a3413e88469047185c3108936904315b4574481f924e13ac48e481d8d2a220240dc853012e229a40cc01302c60fc4309481788ca043c2304815815209b2409c69510231884448480d849200b40178270901701040794807806200bc2db480582ba09aa3f4c1590fd12006422829911011ffe267860a8ffb11041f783e7099e0de423047fb896e1fe62f186ae8fef0ba413e83288feb228c12082430f211fce1f783608fe312dc3f6c5ef0d5d1fae09e828d065d1fa60f681748fcf0ba413e818304aa1b7e4f783288b83170436f47e38db629aa2ddc5bb141500563ff80148fc31fd440847d38fe620323e7c7ed10151f2e3f487d28f8320143e747a58fee1f2a3ccc8010f811e5e40387a48f271ff43cc47918fe21e5a3c6c7e70f251e063f087908ee31fec3c647638ff21e02031c7e30ee100ae3f58762803b007401540558402018a01dc01d007500de00e80368073007401c403580ae009401a400d801a0152005c00b00a900260048054802b209c00a4811903a0052406c81b0029202e40b80148fa7204c00a47cf905a00523e5c81f00291f0641480148f4b20bc00a4799904a00523cbc81900291e4e40880148f23202c00a478d904600523c0c82100291dc640680148ec7205400a404b80960052024c049002900c60188014805f00bc00a402b80560052026c04d002900b6016801480031d8c00040478f32011a391c7c10e451d263e587488ec31f3c3c9473f8f9e1d8239cc7d30f211cbe3b887388e531e943cb47178f4a1e32208c7810821046639f8118808f1cbc023403d8e5200f2000c717000129561b9859094a715d45564969804e25a23d6c0770f5929462278aae944718a451149dd8be22772508c241162126762bb8a54933700c44ce422380b6088a110c05b04410e460148390932f15dc4cd4035802e00d2218c05d0861018e0318b56887b00c450840238046294a21dc02314a110e60168a5a80cb019421d43ad80620eb21d2c03107490ea601883a8875700c41d543a780620e9a1bdc02306f500ee015803a886f019421e443580ca10d211ec065087102260328436803f007c044408b803e022a11cc063047108de0318236829b018c11e406180c205320a9c06102a500de0158036807300ac01c414f80c2053a1bfc031132d02b601680ac815f00b405740b3805a02ca058c02d0161069601781a4833f00bc0cf40b5805a02d21bbc02306ed08ee031823a82a301840a841a3805e068a0d3c02f034d068601781a086fb008c1be437980460de20bcc02306fd0086010817882ef00840bb4175804205d2578c3ff15e10b8e01182e296b317c43574b5783d608ea5aac23f16292d4e09e828506552d4602182e4969f0fb426c4b4d87da18425a5c3ed0c152d2621284170cf92d1e33b84190cfd2d161f685730c9e182a5a1c3ed084d2d0613d8982967f05ec1c085b2967b05cc0e24b3b82e6162a3dac7cf0f690d1e07f83468e571cac02345118a221af259cc51508d923de27588f6966f162459ac3630769285604b827b04b21d6c23941f9942a0afa0fbc1f903ee0952599c1690b212cc634a8888965f057c0ae82be965b05ec12c4b2b830e) (ReplayFast.packedGroup 6 0x1eca6b1c7071725358637f8b809373111c4dc4d5f831a09aa6aec2ff0d99356e008801e8b9f26d45de80ac8b03173c019828d027a087c217854b0f3e1d0c3bc81b10b022f1a6acc50b0d71355e3d9875d13d93556373850b1455354e1ac83a69aa331443eb4d4f8d2a20da6a6c5151411352e331860c843b0a643574219843208723b9c26d0ee609c26a4c44d0d0d261622789849a8f1754512c033051a28926a2c3ef09b125862ee89609a870bc44c14d4186ba0e9a1d6c35d075934fe07882c49a7b124c55c4d3b8d4a070a69cc699106d34de1ab837c9a6b03c42704d3386ae0de2698c5c31a4534be03a80730d0d34b60bd85b29a57035c06a806b016934a64b2837898e70f4c63983d49a4f17dc14b86aa988325946204cd184de33441364b6f8de22dba692c245048e1f2a4d1c9a30b2d1ca639487da9a47125455c40f9887e03e208bc5710b1d03e6252846081c3132c263811701f20382690c1930b61347e45786171161347629b8d1b86121b3a68cc659060e1b3268bc6ff13bd20e641c800b001200343e54d158dae1bb44704b0991be231c58488b2990311046408a5c906720cc005800d00121e02689c27704a931d61ea8c7507a13446086801e9a1f221c44b888b0b860e2c55b86291129343643188931102225c4428883111e1f9e10f86f90fcd31964c0890e80470f1c011421d843a1c9a001c00318c92f660018bd8979b000c5e64a0d80062832025c0030095214e00188528093000c024402d800600b2406c00310190136001804c805f000c0174b5f80062d7a018c0030061201e00188068e5b000c396404580060112685c111020a0b0a684c5150d7112e625c801e9a0b000c3428d049917322c3b14d0787fe0fc2682c4a516bd340e0f181f49a0307b40ee4cff820e0d2267ec10b029d33ee2b9864d0b6d0a4614882f916a933e6148827099ef025c05c4cf58bea33ce25e86a899e317dc3584abd8e122af2677c5f7134933b632686cc99d7048c0574ce98716339e284846c8a2f14bc23d421b874e12020d5c0950a2e11ba0b5c21b02d606aa672c0ab04e528c60468a3099c714542374ce1811a0b9c1364cdf89661bf43564cdd8a2a1af266dc50908dd336637f86aa98cf17946334cd789b23356212860a99a7194c29886d28cd71b4c33586ce994332843cc4cd1841e0682667c701060a1b32666c21f199710bc3344bf5894e2fd22f0c5e10b6100f60ec82c6806b00f401a4cc984260c82663c1d906220b1a662c27705de026c12b472584ee0ba43924cc38c561aea5f6c5e50d5d14362868bec998317dc1504cbf8d5a1aa42f882a0997b17d46414cbb81761d4c12c4cb9830632de1c58a14995f25d43cd4007833e16da002c44108cd000e0018005000e32bc3e04cb58eba0962652cca50f1932ce30b801499630cdc2b14caf800a000c0038c84995b25d412c4cab840e08e2654c509151903ee19680fb0651329e28e86ce994b1a543e04ca38a1231f2650c68f0f19327e3468798993b04b409382c299371c743b64c998b5e16cc323819e992f12bc64ac29f0d59324e10f81aa98b3316405d47f7843e1fda648c38b1535323e06b80d3023a0542646ca0915462a3a645c6990f19322617386cd0c4e2ada643c2ff0dfe1b3a642c6950f19320e3108014990310742704c3d987a0caa63fc12102a131f637c8a8c98f711c4569859a98f3285c1dc4c778306025c1c585c900662c3c3c5878f0e8a1cbc3ae81af017a0c9c12d4c7586b610541d64c7386a60eb2638c2c103de0b1a197c2cf16f904de16d8137065d31be2208c5309ea301426e87fd09c131b618782be907b20f400580090f4931ae09180ac98d3095c0fe825898cf065414b81c097df1c1c5f74c65801600340164c638c7616c2630c47d084210f255ec4b3136920ee0f8858a80bb0dd455e405780ba015c1dd883a98bf01ac00f4c5d846619ea62dc70917013166397878e98af185c4a64c55877a0d4c1bc4c53888213d42314c51950a2882627c4ff06f1313643a861510f1312e214856697ff15ac5ff44b1896213d42208be89893177c3574bfb851a2fea1c8c49f0721301e1208c0683ff07ec0ff81ae988f15b42474c45851a04f41964c1b98361832621c35518830ffc1bc4c3f980a119a522c5db13551c8e25b85ef06e629142c6403d8e4600f261ec71f0f4d0e0e1c1846c987710fc25184609873129c2314c3789821fb261ac621124d30ce2c5858f0bde0dda618c43f08822492617c37308c930b63108856985718844744c298bc627f2613c0a504d91fe626087f8953b028c2578a9c984b090c12087ce92db12ac4b647398e721e6a611c2eb172f0b2c5cb4c2185d61af260fc4b717d1302e60584d8983b1fa43084c1b8fd2162a60cc44f182f090c34344c989da132260ac2eb18270b2c5a94c118482303e2bd86868993036c2644c0d80660eda605c12709c10fee2a583fb0a8d30260ce85b6980f065c1354c05820201b400f4c038202119a600c73f0ecd0e4601983b907220eea5ffc5db13f910ae21582a697fb26242ce442b838e18321c3c42b070e0ee25fdc2eb17ed2fe61fe843497ef0b3c09e832a906f20dc004800d00161e3247bc4f311ed2b8e1c58ae297eb10fc2324bf38016018a5f8c00b0f312fbe2f489b697db10ac2a54beb8d0616c25f4c37308c1))) (q (q (ReplayFast.packedGroup 6 0xfb474dc8231a7937466e8889484ab25a412a4c8399061d8a74cc04507ce182a74bc12902460b1a74ac69511393a4e06b8b59007535162268d449d231a042b5847d08f610846a04e8f8882320457884e0840319ec33a820103d617b411b4e8d9882182a68acd1511ba1b744ad4e8b83a21842744c64d0da53a1e23c847b074602840014035827604f401a49778ad617742d840db81b625da742c617115d26ce55889b30a6e14d40014e8390be255452d89309d03230c30b88c49ccf14dc29a8e81033a399c34182411cd616da733c19d04e6399c23b8b649d03090c004819d1bbd39fe01782729cfb0904024429381460a4c1384e7b86de39e62b785889cef185c4a34e75829e0d2a739c315062e0032738c465102e007a737cb73032209c2062c467018a11822aac5551cdd25c62f3839512e139be2a884609cdb185c44d4e158cae38522f0c6430bc138764898e1d121939ae1d080309c9f02ac7274e6799ca09cc6ef8e4f1caa399c0164ce5862e3392731c2d7065539867308e6292c315ac4b04e698c2e2572733c3a10b6d399617c82c09cc704b42128213001200343cb4e61884a04b4109800a9c9b14dc0558317009e28442d68e4d0902112c0244e5f8c3a24d272ec3ef1bed32ce65987928f8b0e841d180090061174e006800900161f82250c4a10ba61f14622423b838607040f8823a9cb7194c3694e59808a0dd42304e578082041c04485609cab15dc2ba802c9ca710541d244b5896a37f42314e339c662442728c19d062a09aa727c6570cb2000a726cb73089212023e2c7c50d3d392e18786d29c9327ec2a44e4782be056c0df4e4586121b322e3c6390b8d390e58186cd0c92000a720c19504dd19c633881f49c7b38f426e4e3f8882297471ec4d901d20f9c0224e3b85320a5c01b4e39894a2b0a71bc5f9096e0a5c3574e35896e17d45764e338c2e244a718c3151bb9311637c8c448b1b05bc2c64e2f9bf61ae238cc6390e3229a2716c43f122e10fc7134c45843e3112715c699121938a67138916971f16c45c785b29c4f1a5444541d783ae002a712c6590d99388e30b89109c430b7c16e80449c3f0f643934e1d8c42245a70dc6810cae1b4c21085b69c330be4135417d84fa05f44f64e17839e0afa5ecc6910d2a2242420c84117b128364208a0c80172104005400990820022006c84100192dce4208b72933721044cd4037908200da01cc84100710dfe420837e808b21040224e15873216d2709c841179a0024006800b006216d2708c84109fa13ec0224bf1908200345f84af5908214c42998af49c1f1b346bf82729c1b0bc412b47af8c62170c3d74e0b8ac6159c20280889c132a6c4c582569c0f210429187cd0d960c4c1bf847908fe112c0564bf3908200345f94d8d908209bc2d98d8d0b61381630b89409c07107c22384e313721364375c1051b611ba670186e90dd624b2701c92f0dde254a376c6e90dda236a700c06b015937fe108819e938b12a44e24dfd908213fc28080449bf72a1c2cc4df989f613826fbc6110c1608340ee4df59082002c004800d005537c63058df10c1d37ce31e860b0c1e1b346f8c57b1bdf082c0ee4ded8d2622226f5c29b19e2225c5ac8dd49bd31ec438b848d0a1e28226f3c50f144d37960c185c90b3533c614d870719e1378e1c5849519222b4e56984729bc3106c1ac83f09bbf02a41394b6782de2d9a6eec6590da536c60918db09bb7175c2d84dd99baa225a6ebc639112937566e088909ba70c5c18a88369ba318544484dcf8c2e22526e6c6490d95372e1848307106d37262908525106d029e05380489b8f0bdc12e4dc58112157a6e1c4a908f13706310889a9b7f0a541354dbd88020fca6ddc27714c936e646d8db78c422352686c88511060b3c6864db589c6136408280f29b67231431088be9b6301c40794daf910a220442288831b5b09fc1748bf680072104004800291ef23f434d889289df23dc47c84ef1235104e20983fd047936ae0c8826a9b5304341724da7852e0b1c0ae81a09b4b082c3064da3825635fa6d0c3151b31367e184831311be0b2c4634d9d8a6a366e32986ca9b3319543664d978426197a6cac8410016003400487c09b270f441e9840306f9364630588229b1f08140e14d8d82520dfa6bfc2111799350e055847a979b21045e64d3d9afe24f22e8c4950ba131de13f8d4294f31b8c53c48158486205232ec8410202011232dc65b00a619722e8c27d18ed05fe013817e8927124c2e845c78b8e34f2698c6291a612fee3738bfa97ef1bcc5fb48198d0620625bac44316e935ae3788d6a8a1b12342864c158dce3052216c49708590e1e24683869b1710945b04c918b8632425b2c57716c92bae2bd8aea98db08fc6364b8d8ade2e325eec20917b9354e20d8d529a0305646804c6b80e231aa6c4c9411b0f185c4a14d8587a210541ea4d839082002c004800d0ee13606420800b001200343e74d7f8516253a523ca471af933ae0388cea9afb2104004800d0016201a4fcc84113f12f360058bcc9af70a6461b4d7985ee09526bbc2f10306344a6bac3b513461dd2511c2450d0d17462e88a23071629826b9c43f0d0d151628584eb0a8906c6019828d036129e62878a789ae308fc187826a9adf12345044d6d801e007a6b5c2cf0fed35a61788d129acf057c0cf4d65996a) (ReplayFast.packedGroup 6 0x3ca143c057050e06942f684888daf17a434fcb950d1f1a54346c8931116223c44e8897110e37a425345ed888201440298323092715c424945c18d1e136e34a8ea289270904343448980a2015c0d28013001e0de402080f319010f7e4ae894f0e32251a143c1a50882015c0298051001e14c44b984d919020f7c20d841f01e604041438485878e118a143c44100260d8c1bc857108c6121424484a1050e1a8436542878d0e090436583190e060a1c75d895911e2245c4a78931128e10bc24944a79126222c44a8c91110d12862db815f0d0d12262b8868704821b2c3808318890b26e46b984a7048210e20d2c013104e15c42c381a507be0fb461983770bd63a9a1e4ce23122d0a1e4a9868912a9022e06980d5020e022a131c9291182235c4498c1310b108e630b892a83c3111c23c41a5904e161c2b8805700a60144009800f034a0c8c18f8241050e08e461982950082010c07984df0a0e14ac28d84250c1607840b3817b04d201042f785f1007617a400785b9172a3b0c764808b0792034c241826287931214131c2630d2623fc38c88fc84c7323448c423980ae209c0288053034a0c8c18f857105ce098c11c84250c163a9a11cc28700a60144009800f0792137c0798041007e040c07f8377078e0f142f985610472122438585ed069a1bd413a84a112b217044aa44a189123ae42e0868c8793004c007844709b603cc0208377078e0ef423c42878482161c2b8805300262d142ed819b06ee059c02181e084c7014402b8053034a0c8c12088270b0e15c4009800f05ce16e42f585d706ee010402180f309be141c295851b084a122474c85ed03c21b5c35e81670fae05ec3c486f50e3223b45048910834b209c2c3857100ae014c0288013001e0b9c2dc8531120613640798685088e010401f80ff18660ddc1e383c9077a0f142ed85f30bd6158421386e90c4e194c0f0816702f606941348263060a035434f895912aa24c443e88df10be0a1c250469f8912315c34f87c91312166447b482780ae0144009800f06fa0b8c1bd8041008603cc41385f509be10946f88e9a904f015c028800f00260df402080f3104d240e29884de904f0df4021804105c6137c27084250d023a644af882680af091402b8441131a171a370c937121a24d453788e88daf1b5c49789588daf1b5c37089308d172f643454827929a24ec30e89588b8f2f645d645ab926e18e449a405780ae004c2d585f50bd20dea2d5c057002623d42f585d706ee0ffc5758d150b56141c29585c68d3f0a1c34f45c78bda1bd4413895911e2245c2e3894e904f1a24346c693120517b64ad868d120d16ae02b88f51a2a004c2f5837707fe2bac2eb85ed0b0e15c4122805305ce16e459084df0b560aec3138167034a0be40bd8e9d128a262441386f49d3b256c344895c9a2b17ac2988649164216aa4a2c7d9128a1a3e4ac868f1135251668a86ba8d171a2c49e48f591ea2eb2497c6db125d1bd64a2868d11f9015e12280570882263474e841d0de9208e4118b9591e22e544aa4e9d80ae110474e84d8975b24f434c889a96bb257448b850f126129a6757890c935b24a4287890e80af3acc74f801306c63a842f783771d6a01041ff852b0a362bac02b482794d21674476838b1221015e28385ef0be200ec2ec800f0b722d7441384830d4e26b402b88f1172b257448b894f1262251c6f48c9080af16e42f785d9135a3b0402b49ad9d9e244a02bc5ef0be200ec2ec82450816014c00782e70b7238cc5ca808b1d9e323435e87d70fb61de43c48a850f46015c237846d011a26b413780cf1a3e04c404d8099175a0e2c1c6896914d223b25d6c5d912522eb42a54ecf92ae250c4a58ecb1d9b18e455b4b958be217642f782e70b7205ec0d282f91d92323435e87d70fb61e243d1846d172a0e2c38c88ec972b176446b892911fa2e542798c7c991b24cc4798907129213cc6464ec992ae250c38c894a96bb3b247618b5c9d9323c44aa8917129e251c698885e96bb12141738e331d921af43eb87dd0f121c7c237846d1d963b3417c8d1f012e2d7442d4ecd91ee0e2c47388cb10d631144264ecb92860e2c4774ec991e6255c4a889491a622182763c1a502cd3b1630a89409d873b044ab86db12593b0636c8ec0904f014c0288ec30642209c14e808b01a53b0e17c870d17053b0637789329d6f255c36e88da9d67091475985711d5a3adc20e8aeb1d4d3afe75586951d7b1a6c4824c5798ae254a75bceb31d3e3ad41de83c50bb63adc1f68ea79d4e3ae475dc68918ad3ae6480868d12a53ade575865b084d3ad659085870ae23a7c122801306ee16ac1ff8aeb09be196c15d85a902cd2c862b8824516413ace74e86f49d6315dc3434eaf8a1e249a74fc24500a6004c18785311d5e3a7c2b885ef0b0e17642f88687034a11040b3837705760ffc26f48fb8de21bbc46948f58d221a4c47d448591ea1214427849111f11216242848b10a923d648588f509362142757c2451d3e15c47528ead88821a1a755c89b1d53373c44b4ea59d4a1a54753c9590d1a2412752c89b1d471a2444c45ab8b0e15c4122801306ee0ffc20184df084e0aec1d485ab02cd3a7e74f8ea10a62110426c841f0d953a8617186f595d63a6a374c6e912aa256437a89309d3f14c400986c51d3a1364220837d06f6100c1de84269d3b)) (q (ReplayFast.packedGroup 6 0x33c02b86c90a62259426f8c430ec636543458c4093330ccc067821309be310c2e085f5175a122640984858d2a225a1e2c2e3129a0ccc06780571a8a26140258763009a34e2171c333019e015c1718489069a0f1424284df0d921094006837b009a327c3ccc5f50bc6198a26fc60b0c1e1a0415d84e0890b084c4b2804a878b136426f868105761842199c333078a0dbc02b8373129a033c2c187c906c60dd42428d8b00121e5e6a787c08bdb0024650448588821f2417385b914ba136424280d9020203cc1f6802b08c600fc07f84831bde18343e086270bda1e5c41b8a190e7e1f544cc879912e717a454b45ed8c4e12143c8802d005e00c426c83ed13721b1467d863d0fc2360c04480150716159441e842f1ae90f1606783330b061f2402b85ed025a362c00683c50bde04b474e493b888e3a7a2f6c0cf0666160c3e480571a8a0f1c2ed8485889e2d3c00443c7824a012422784dc878b23dc76c837686670ccc02b80cf0bda253422083c5078e00440048c81084a0404242893a878f0ccc02b80cf0bda25344b98323063e110465e83c706d23a7c0268853157a2fc265ecc4309c203cc020803f1a6637da4b9c33300ae033c2f6894d088225cc00680091b2a1a443b14c41997a1e6249dcc411be20de21e2c44109b21374621810109090cce02b80cf0bda253422080530426082c1028ed312ca31041f3804b078e0ef41e28463020201ac0428a5d1352011476d8541113217e40bb81f50f9e1c2419948998d1624ec34c88989db7081410583070f9e05dc2fc85c08bdb0b8c2448ed30bda1b8c26c8d8b084a34dc6f8c0431be117b617185ed001a13841be86811db3010c6fb4ed384262ddc6f840cf8b8e033c2c18dd308823a3c15c86869da31f2c3e087970f26005403187710db225ec753ca870a253a760068009193d34d64c28eaf09b11f4e004841d069b113c69a40cf819e3b442e380570fa6374c1b7844106e60dd42e085e90bb23a74191805300962bc404483a71d4e3b4c2a084b30e120d343564ed395ee1294035847c9d4f17647538e391d7312cc36b4e9d8bb211041808abd0dae129474f8e9c9d6f020c2314ded929e22cc4a38add10f9374e34d86951bd932c6760895c98cb3b146ca4be397c6227260bc339196123de1ff835506ed1f4e06785c700ae1f4c2208e8f019e0c142e3858300ae1a1c03b82488fa70c1c2c188f70fa52c464528c6510dd23de226844f0bb7176c3e047d39da23ae4298800d00121a266ca85db8d261f4a067ced1019e0c7c02b85db0636171c2c1868906de305c02547cf810a0b840fa80448d13171c2e085e91d7d0a8e75b88f70de22382067ced10b8e160c02b82e705460dbc2208e8f01b2040475c85310a3a1a1c03b80f300961f3c3e0801d005a00ac3d280ff06320b3c379825f0552374c067873f10661d9c5a942a38b8e161c2c18057054614c457886890bd23b4c34384e100ee2c440208c331ce6092276bc8d90c2e236a769c44d089e2bd665987c08d130a8c2e385831da214c457880571da61a1c270807704920c546ca868915e93b5646788cb11ae324446d4ed3889a113c64fcc9f0fa53b460288af109113b3e16582a88d37241434d889a9d8b1a547544ec192a2185c4ab42a380ae0a8c760844d089e176c02483189d83137426c812515e23aee02983188547171c2c3858300ae0c5c75c8685089a113c017801d005a3abc13784df020203cc02080ff06ee30cc1e385f301a20a8a75cc68709ba136403b8eae9d6b214c1ab86869d6712945af4bf18d162fc2757caf106aa0132753c4411d46137a6ebcdd711253a8e08084629d431c1c4da4e9f8a5600340048b5e9d3b11ec561800301520e740184e858d2222fc46a893f10ea249c42b8945928a30826d2caf109b134561a983a49973253c31c894691f723ec46d86f31259323644b86f11109315e0bb81f498032d7c42940078bca001a590cc830f8125ee0c1897a925f17d474d480b8a621364371c44d089e01322f6c00d0012202c1be4333866615a21a6c3390699040603681008bd7255446f86f91261176e226844f00950d3619b856884c73b0c4ae89550dc624c202bc0570bb6253400582630b8e15c42c3892e850f25744aa86e511bd098e02b85db129a002c102820b042627e4220801305ce17ac2b8858706e618340b385ed15e2090474784d909060a1c06c810301fe141c4ad8b650b8217a42f884bb0d421a9c25284b3069a29bc686826311f62632537c8f1129e251c48b895510be257c45942639a1a26341318e850c2e230c43c88d9161a2df2131c8c104c6300450c498d928621ec47788b110ba32e4489495f812e378a4adc47507492536096812514b917b6220800f0bd925165ce8bfa8bdb118c0808e8e8bd717ac2bd87c88bd7013c2ed84410026003c74780f30202010424283788bb7015c00985ed11ea15c42c38903125e002c077812d09be2bc41f381db06ee18342ed85eb0cc524be122820f03ab07540b3490386220c4c00548f78db23ada413cec5128517b602b85ed11ea17bc75247c984263692385c6951a191bd64ae893f0c42255a2f6c01306f60ddc2b8858700820ffc143c287091304b409284de850f003c00589f901e6082c270868502cd069618b83150015015e02b81a5050e0f1c0288441001e320423181018202) (ReplayFast.packedGroup 6 0xe9a483c955128e245c478892f120d01c6038802c9cd31dec5e348b785e222da535ce6912a10806100860c8bdb29ac56088c70bda22f2771c11300893b8634a896f1101335e1f68cd692a7075c4a94cd587da3352072c0e502013b7e223805101ca14bc26e4edd9dba147c07284dc990b09041218c849dbb0fb428d84d892a718346bf89530cc53b6e6bf82709db3243c53e885883cf079c3344bb1909e21b45d888cc94c329842ce4ed385ae22da1a3c103068d3b464c48de49d83228c50488ac9d6b1a140cb827299ff043467f4d9f95e2367c29886d09d6715ec752c06b0059340e74f83e71a9e18340e68d029d3f182c10686109d3b19545bb418b8316059a072c04f0cc60392745c04f0cc539f632a81cd0c1939861218e7c9907002c6414df79d1215cc5a28ced0a661b0c67d860d041235f26f8c519158537be11483449b3f107c5784d7588fa01ac5af4d4f8af6075c3064bcf8af63a2a072c0e501da2f3c0224a6b91c2233c53588d29a0701140ee808500952d3e26c8b4f09c12f3e5e78048997b245c4a38a0911e12d3e093810096870674139492f918e0bdc45944d5918e251c4a788b30c7225ba21dcc4306f2101c26c43c5918e0bac46f416d82da226a190c22d0cf50abe00480f2855b13d421d42679b5e223a02bc4d5078a015a119c2330c6218ac4a04233928618e44a5405784ce13545a78e9b0b82135400985f702ee015c4978e1104ce170426a844d06ae2b945a7833306aa0d4c65e84f516860c84119845b193e004c00882ad1d6a0aba5a1c5f7040a1a1c5a182ac997b0c446818d39132a1064006492f84ce13545a785c100ae101c497817889ab17041338057080e19cc6a785c70b06161c2ec85f1186611047088cbd09a9353e02b84070b8219cc13382e70b72353c2c185870bb217c461984411c2232f45728687048e09147684c9f888238e464f847c997b0c4417f814d1979353e02b84070b823a6c339c5e90bea0de2336c20b040a07d2157c44d09c60aec15781f50ce619b25a7c35706aa113430887c912ca0aec271812d169d34e61888531001919c60e986108cdb19c40fa88270cda109c0064d0386220c4c00685310c92109a65ec2ad0d0d32de488850f1255327e2958002866704b41994c8b8d0e091c1228b5e968709140bb4afb922e226c4598b4110bd137e29886531685078629681e089ab1f240e9860d0c220fb433143238252000a156c2b7055a07d2133c057080e0b9c2e385830b0e099c3e484df193e17042f485d90bde30cc27a845f1c22098c26a8323063a2a5c34a8c8a952f227444b8893110e241c4454797917a227c43388c9110622e446088bb1092060c287848d196d135622087c915f61a1c54b84d50f2d327e0678d8b025a00325f8c4cf0c161094331402388b6008a2f6c7e31175137e13385c70b061f242c38057080e2fc406785c10bd217642f88c33088213d427e8e110d0e327c2f68309152e137a2f6c31919421a546cf85ec9943343444d4c9f862e1354120879784861e5a5f8c4cf0d92182a2edc4f51ba5137e1248ad913c20022067c44d00220fbc06742678b8e099c1e2c36f1ba50cc61b78ea4854713e402242678546015c26685c70b062fc427a837308be116c19885c10bb21b5c096852b0d0e0e9c23e826708720c6c14e8bbd06763a4a198c05717e2384422d845f09fa171c1b984f5054604b426685870b0614b436385310b8217c4356803b078a0c1c19883350016340a1e2c68704be04b463f85da8547015c1e28011089a137a143c2a3050d322e4788917128e25544ae890787161eba47fc8ff120e144c47e43c58b8e015c5f884f508b60f1462085c10bb2098c1b9844105ce1b5c23c8381191623c44a389550f5e2572645cec10d2a225c44987af110d31062e385e90b810f1602b8bf109fa171c220858306660f142e0868715b2138c578841f00a61b2c37f8318986b253c4788917128e32444aa43c5862a0f125f8c5c70b0e160c02b840718663a924a9c167009523766a78d948def240447c86f911991bb637b86ed12a61bc446e46f791be256437b8954878b0f1426a8686969f10940064b4d97b2365257dcc1114312a5e0e8800b0af62d3250cc129024a0124121807a929b002c4a649b98e16231c46f889b13330b2c2f6497385a20b3c442494d9b2a23de0048c82904f084c57d47e78fce24c437388de8fcf1b7436d88d28d1730d449845ed918e24c445988df128e25543f3887c8bb71a1c2f680730bb517b605a85db81a20a8226fc355019d1356120824300990f161998af10012033e06784e2866701440928af109c50b8e4138934819f041409280f280af015c067833305c6160c3e483c506de11044a684df09aa1f4c02685ed0bd2176433185db0c19137e22084d50d92183415b868689ab110452e82b914390f1606782e30b061f241998057078a04b43e984d50bde0dac64f44d5878a04b419980cf05c6160c3e484d500ae23dc26f8425001a25cc2f644d585c6160c19980cf078a1b2426f860d09aa176e15b8a1c878b0ccc06780571a8a26142ed42e38d160b8c4a68333078a26643e980cf00ae16e44dc8369191526e64a687d30a0e11041738c4309be138431384251cc20aec00686110f2217b42b98d830d821f5c5428a211d66174a345c2e3129a0ccc1e289990fa6)))) (q (q (ReplayFast.packedGroup 6 0x17c433146e1921a23a449f86e11bd2249a4a9c94112a223b4488892b046637a451048c98df62c0a3e9c0231a0605940ea8bc309c20acc620837b1d35198e5728ec682cb07542e08d030046015c0b28d35168a091470b41659df2198c12282bf02ca1a1a331cbc3069a2bd20eac5c11a06008c02b88c90fa6261426c84dd1c7a263c07782b503e6075478086d283ab0ffc33983ed0046198c2bd81d512a5198e1ff867307da012c331860d0b062c823e9c05700463ae462088c90b82340c3e9805700463ae45918edf1646015c0118eb90b82340c20e86091886178c6a586869647015c0118eb90b82340c2c185d919ae352c50e48c98046015c59388c90f33261465246638cc61e642ec8c429193310402b8023164e170468188c90fa7329c591852d0fa61e943b887e1002a1c845904edd857a1842390c3630b72160c2f885ef143a2b9403187911a4a10bc246838b03060ed439087749193310402b8023164e232476e8ede9e07184415e86869dbb135c76e48c99882015c0118b270b82340c2c185d919ae232426b82c10586091c0ec804911b93be62f485c69dbf0d345904edd8582091c5904eb995d6135c4c646098d06135c3044b27848a2c9a6a5c2470562012c6a5498d848a26323e9c533048e03c466387d29bef15ec590470184661ae2190c64b0e020c825a2c4d909ba0ffc074804496472d1402b8df70c9a0ef459183a49d2b15dc51141d58aee0754740c1990015059e0e7816694c3060c5304ac7958e37c650b8c349bcf39dc4a14d038882374a0b6c16d10f927c646b82f1115926360ed82c68f2f1f5c5428c3483ab075400545698c163a7c331453d80a614f20b1c691124d03962208b4f08c5008e01185c681af067413540238b8217bc2f8803b0bb217a42c38583068e374c22080e50046117c70884f504c6058c3cb81490296241c2b4829d177a035c069833f0682027c0fa8b5f03a23b12483c8c7128e255443e889b116624bc0c1863112de09e44f845699df2097634a88971126218c4228881030618c414082f713e225ba0a5c2630292241c71386950296221c246888e82c717a427a85f10bb21e5c4dc40e59ba60dd422085c10bde17c42ec85e90b060d1c2dc816301ca3ae4783846281cb039424184a50966098c0a4814b1262251c47889551bce245a0a5ce270d2a221c44b88931bce223a0a4ce9512b903962208efd19ae0224231807d01ca297428381490daa098c2b48519029609744a486d9128e23c443e8917113622cc6f8885e929323bc489889710ba12544c6425d929224620a4c44119ae039452e8507074e052476f847d1aea02346a786271a06251c43e895d116624bc0c186b915120972681ce950d721f5c54286951126218c54888808293110466b80e514ba141c03e803b02921504090812b1a060a7406a4d039e063a04498894711e2245c681895c9d033c0c71386951292221c449888f1a07123451341498882335c0728a5d0a0e01f404487091dba15a40a4814b003e002468186271d02251c478887d122e257444d88b3125e217c1c58279157d3a0671389490d721f5c34a888718a2224a4a4c94910fe23cc44e88b510c237c60c1803304f2025c24a8cba82c7374c1ba85c10bde17c42ec85e90b0e160c1a385b9050e058c6f88e8109aa2572740ce810d2a25cc44b889310c622145be88809e0f11045a78e8f15e201440804eb98bde17642528eb89be3160c6e9879788823bf20b1c44119ae0e9c77e8163094a2bdc76f8df108fa1a1c38684390b43030c356416388823bf40b184bb09661e5c7838ca082c711041438efd19ae0b842dc846301ca29742838ead00de09240b1860d0c4e198c10381f5008a021c2d0894712aa21f44ae88df1166060c4128a8a8b43389c2d08aaf0fae1d5c78488b918a22302784c6951126218c4428b0b11013c1e34a89989dfb1a1c56cc241048632143e04a9f91b222bc4a08b7d10f1232674f8cd7153d1686464894912ae21fc470832f11690dee2c18686868f170402b83470bb2178c621837906f60104203844115b22d3c34384630b423bf2782c9390d32225a780c6030d0d3bf635086cc868f0d1c2e34eef926a1a644494d9f8d2224e24afc87511aa0cbc45543478b82374c22080570b0617a42f786871dde1bfc6b086cf0d9a141c299852d0a620d1c4da8d9f1c22133c780895f14dd3bd645c88c11dfa23121a3c6ff00461a9c77a8ad9068e13824afc6ff00ae1b3436785310a5a14cc2838d610882160c34385ef0be217a465389b51b3e38442678f011dee257c781c8ef125a244c44b848d13193c0674f8bcf001209224afc695110e222c422888112be22526cfc44108c62d3c0378d9f04923bfe32a800a9ddf17046e984410b061a1c2f885e900ae329c77d8eff11363bbc4cc4eff990a1c2a77ec8bb1092227c4af88c29df7231c77cc69511053bde34a88929deb1a8435386cf0d9a367c29985310caa3b9c779c00900160922345c68b125917ae47d85ea9333266446f4ad98d0a13846058ad8994f1bf46534dfb830637ec4b74ef18c4e18344a74ed196163b443ac4b0b83062c2a777c24104861f020f0c1e11646108c1d34ac7928e245c4aa8931158e23c2769c9731da6220a776c98914413bae44e8ee99106308444244d59bda2a1c26a4ee7979a000c1384ee58842) (q (ReplayFast.packedGroup 6 0x4945ba84e2972b04f467b4b75878213e25b1c54900952c8e591853108692b76020804315b92c8e31e86ca83ab15e41f781d4964314b43654add95ba01123f9c44d0fe52ba604f802c95bb0f9c6f94ad3969e0012546c7d70eae31da3b7c76f0a2529a6078804c94c30fbc0254a0b847a0f324f5c67b17f2183a0b3c24502cd26b612282c4931f082c160483d801a20f24abc2411abd209e21a8826805308fc17c8e2100511e0e2bd82270f06002a4a9c0130af239723c1c6411a9d10c63c18430926715e457445498af62d8a282c2470a0910c64b38431026a152248cce111c7d23d602c805b065903a60048bf280530b0415f80e9005102e604680b88fe715e43f9402983a60112013c029004e166a479c0a9072600c208acd89128d01a67678dbb022a01a44b4409d813a00b21e0c481078211ea44cc72b1c2230fa430c07f02fd208e710882290a708cc35d4823847e39923b8ce1119011cae7088a5c8dc314c46e6466391e20e2c48b46398306355c56e45ed937627ac4d68513196d173e1238d3e8a7b11341f783610c16146e21185688a0b03c44c28c710582138c70882a30222100428244b98882384423384b908c105e63f4817902e913de11f8d24854713dc15144f99aa6120210dc00d0006086a113c3ed0c7e182a111cd510fc507be6388e1083d71cac3a58222834707cc172417983e60b0a0b2c56f0ae200b202bc0230b8217640d185df00ae05947448e9a82cb008c2e085e30bca00ec0b2840702f213f422085d91886068c27182271b62117c22d8379002203cc08d80d118aa38e427a8e110bbe139402b84f912ca25e431381ef03d60d0c13185ed16ba1a44534893e89f3177c269c5d91d35089e01185c102ca101c0bc84410bb2178c6998c430346138c2ef822688ff113400680ef09c50df6437890f152222921a4c8f9085e238a011c0231ba50ab634a88948047008c2e342279e063a6a011c1a3044e015c2e086d30c4e19ac0b284f508b611041b185b90be217bc1b7837b03c2008c122823f048e349400a87e10f221dc43d28063091a10bc1c58a60844f17040d18165080e089c62a8e3909ea310427e8441055a008c008835506ae0da427180f300a215a441142ad82ca089c62080571d3638441be81d312f1089e2e0816509ea3104708845b0882068c02b85830bde0dbc0118349044e03c434f82ad048a0dea1bece1106921a0c2bd8c7101e22c821a4c67103a6134c1f681cf18e2352c16142ad806200b423f422789c6073c63882471d5d068e0b284070b820ab40d181798bb2178c0bc41a382ca101c2e082ad0692089c02b81a3194e13e40bc85f906f913e60d1805702ca089c2e08ca7080e0ab41a485f106fb14142f5803f021604444c741a382ca101c2e082ad0692089c02b826309f234dc0bc837d0bf2068a27cc5c1044e059420382ad0692098c02b85830b0e17c461981a380261b54267854f09f2146c2a98663050e01142b4865b03450d262f485f502f10ab611386d50b820594203805708b6117c27a8349055a14b429783ff04c619cc00885cf16e90d2636a85d90bc6177c1bc8b2304c50ab60b284f51c2213f422d85c1044e1b54268840700ae1b8435686390bd60ab46b0829b16d217ec1b480230a7a38840f583488c7318e4339436b83de1842113c5c106d6089c2f788f4844f0dac113852b0a5a17046208165099e101c0bc85830bb215a475f451993162c2a266c87b128622c40c18ec886d7089c296851902ca1344266805708b638441b58369004631c40e7824718010dae0b285c1044e3104267840706d631546998cab11311c8624289548a7b3884161436b82ca384429585c109a2133402b85d906f60dbc21e80231132073c123804a868f28841c58ad2844f374c6208227055a059470885330a62015c26884cf06d60d1c0068e9d1d350dae63886830ce23a6a156c1651c22015c2e08ca709a213342ec837b06de008c0e782470f4a00543f087c10ee21c846594227988217040b28407044e0ab429e885306fa34dc0bc85e317e20daa429c22718823a6c15681651c22214c1b485c10dc2179401d835708be116c1138c410a0e139402b896512f2335431381d303de07ac2a0812b024203441a185ed8bda255c4998919127e23cc470887f10c212342c045ed8bda1f6c3d18e85126223c448b8a8d12a90d0e1a486a306851b8615681651c22214c1b48227188216e45058cd7172a254c30e86e11269214e0b284d100ae214a66bc165099e259430781d300450ab61138c4102ca133c15683570cc632ae74f8e9a844f31042e08165099e101c2c185d90bde089c505860b19560dac1bb4cab82ca134402b836f1c22214e01181cf18e2091c42942278bb605920d1c227136a0d240d181ef0429058e0b18930993f22e443588eb11462c2c4654b45841a08242db4b238a6214cc712800c839f09140e782c6931f1bfc1a48cab0d990dae74d85d906d61b5a44cc52f0fa7129464f46638a36147c00643319daa23620b2c16506aa0cc41ab81d51ba60dbc74d46398a6214cc366864b00190ffe3f3895d12661bcc47043319df20cc215ac6b90c720ad2198c1650662226215ac8d9145622ba0eac44d1816335c74f800c82cb1704681802303aa05943e984d909ba34d45a2898f07fe2bc415a8eb103e619cc0298e9b0b06) (ReplayFast.packedGroup 6 0x296a79ac5e915b53cce44b88c90df61b8441b8ec78a660c4c36746bf8a661b3a09cc1390a8d0c9e3eb87b90f3e152c35f83270cd129de11f8a7681370bc413b809a998f3b1c79884d116c72d8c12380f1198d3cc6077898d1e5d3b1e1888903062600347634f2f809e14cc23f83209e5b0c441898d809e571304742c5f91d0911fe1f7847e96c719540ec8b630af23ca61f786129b4f08fc1368da704e535262bc8d4899ef12f43f64753827a09fc533875319ed1d5621587549e4f29f43ad8a669e4b0c5478e4f238a0a245a4f5c205041627aa358c29b0bf21ac2790c9110ba636661838d989e3f0c1c78ec6fb0c961b323c8c009001a002c3c84eb5850a211a733c29f1639377e0058241034a3ad43434dbb9b76239a49dc8550de6212a36bc5d90dad160624f858083d7003c0f540598a5e24ea01ac0590069343618a8e6698471b9461145bd8b7a28824bdc5c512f528061218dde84ab19342b98ced14021b2c29b87c91af9026e12b809b0132095236bc5ef0dad077610081dc8dbf09dc36f4a29891a28a2505c01d1415251636d89448b031be42c041eb8486343202dc05b03d518e61418638929b00344a64035802e00d2733c6591ccd12862bb84a09caf043c72b4e93986e3a4a655c56d19553c1e22f8f069e37111423143c7825a0f1a2a2c6db0a893c662438a0896c719545b147038a521c0a067c0cf1a8934e60968d3894eb15dc53a4b678ae22d9a674c48d19d137e62208df8908306744204f0b864a3c2a6a8c5711aa1256e210895a80bb15ac02e4d0786aa341a0c2c7150e22259c0c2870e831b255c0c683150475061631a81850b313c5e31989669e2b143c5944a71862e29c276cced9115923ce255847b11e611e2789c4af0d5d372e33f8b4708692b466e588968e77304c4f78b4081c71cec071435f80260d7c5684cb79a3e22ca27cc14b0dfe1aa478986cb196e1b3c6ce865509f13c4e36586cf0dc2192c27c4f119e2217242e1887a9e2323bc2e2886a9e1f08e44964f0d921e244c43785c513152bc65788588843b12fc10e4f0b9d9e09fc4224d019d3e34043084d3f9daa092269bcd3f0c2e34da784cd030da539e6092833309ba138c2008e7907e53c0e42582e9108d3b7e3438ed582b6162a5fbcbf71da327bc5334b938e1212fc5c94a6784fe299a767c27704f6212a27cc4470956086c092812909f2138a742c29f0d5d37c62e488749b97221437c888e9a9700442278d4b09c534360548cd0991b087c4d1c9a30f6e19a25bacb9d1829052e0a588839dee251a0a5cc410b8216e42e380230bde17c40a58b751ba62a7c646888311e221f448b889b12620e2c24689991ac23a146f88e82910731047628c410b82171c0a58c8d0046374c54f85f10d2a225c68686ff0d9e1b2c3298882991b17042e380231ba62a7c2208c410bde052c5ba85f10b7239942f58c8d118e2554478887d122e226c49888df085e0e2c24682cb043e3b2425d846108ca38440418dcb186a253c54286290f7219a26e5ccb3179205c43e04c8d8b8e008c6e98c411d8a3216220856d19663214343498b86fa262c588427984f20a2442348839106218c4408dcb12e632345be88848dbf1b7c6894ec992aa087c498885f1d06326e64d87ea829717042e385ef0296397c6e9414b8b82171c2f780231882374c2208a9f0dae052c2b68cb31df901a61748068933326644634b75888e2dd42e04ec780121d8a75fc20f034d3aee4aa863112b924e649c8631127d3a2e0288e8a9bef15e46fb4c9f950a327c1be4eb9918a244c43d88ef1d9622c476888da8fe71fcc07983aa9d5f1b3c3658d031b2d257e310895f117d282e018804d14152a7e22084f509661182461c617153e230a63ccc790b2d3a7630b88ec96eb380c35086cf196e1b2c5ba8d9d0426086a28cc51915213a1637f86cf0d96194c62e44d180121342732c6ff149132d63d98281012e32d212dca8904b5397e2528e02970712fc5c14e5d890e12544274e4382ae00ba514c38b1451380e2238e0308f538fe2468ab69c7b110427a84b300ae118270bc0110159380e23c8d530dd537ce6eb889c8b5716ac49f4c9f8eae2a1464f4505918e23c443e88df0a0a22ca6ddc6f31195357e4a08e5f128d327e5108c9e996f1b2c3678cb71b2d355e22084f509b11bae26c86eb09c535460b8858e9a97107c1f94d3f91b622c4585887a9a6f250446c88af161621e2692c92b027a216a681c0511d75335e18a86d281e7014400883e901e6138a586c617153f2c3454f4cd580a2013c32f47038e06346a65bc4231c0532ce4a98bc903db07b44bc4cab9c222f240f6860c87830f043674bf18d9e084c5f84c838ca62d2a1e0c213088e2dd41e0837f1c06000a62ec30706123652591c00d0012320a56ec59b0f621c5c504450587163b42190c3130092089e2278504840315b411341dd8ada18f456e8b230c1a353c1008c5d0642077261fc40109c50b4641b82d11be930ce609889a800b29740028125020130062b687c90c1a2fe6680858e88570b3c39f842a972b08fc1878e431c1d1346005800d0ec50c8e296832317f107be26881ee8cd7237c49888b3122e2e5442f4323888e2c841e086e10cd6192c1914a71855e00345384bf9888e14b459086e10cd6192c5ba821a97e70c543664bf1862e36525bac52d0252))) (q (q (ReplayFast.packedGroup 6 0xc1c68c8f891a363192183cf891ac21bfc1838531190e292436786cb09f2052c17386270ca633643548275053612dc7868ec5128e21f447888b3069732d442f430794a20fa434189e11f12346c6b086ff00120c1c6cc834b0d9e1b3454085070a5a35fc4d88dbf16d126c62f789b096d329bc4a48e0512923a7430b8d1f122221e465a885a95773b145374a519a361bfc2208abb0a62321c5284abb95760fa47c48d1b1ac22da45bd8c17009615c474d4c1787d23e2455d856f1d352dee00586ff001a15f44ee8b7a95770fa47c4856d1bed278627a84b30a3a329c60b8cde87d3346c37f84410d0e0fa4007824513c2002c2988a518d96107c6da49e18dfe346c1f489e108821a1c0ad800f1f1235841838ca70d9a081c67e8abb14a133f667f801e93c3366400585311b350fa622086871a361bfc1f4807713c233f42988c810d9613ec6a54cfd88821bfc68d83e90d0e01dc4f0806f00223e246b080091b7a0c1c28e86cd040e2aec3548e9b0b12116c7474abb8882015c233846519fa2aea4f0cd9900121e4e29889e087d3346c22087930a6201341f48c871b691e4e22086871f12346c6b086ff16d21e4c6cc800d1b0636546f7806313ba2c8a6f7c8391ac220cc0068d050fc2025c00a85c50502060c12c8759131237bc73a8cb50f2139d62f78b2294b712442e28a5a9bdf003468287e10dfe1aa412484b705fe1b343c88de38c4e28825b4cd1b0dfe399418282950a5a1b344168eda8f273e2468d8d610dfe39d414d8ae119be129425b834b001a20cc6c1865f1072174c3c880150f261b2c04b85071bc50d2e14d86ff060e37bc11486cf069604245b44e7588823e2468d8d610dfe2dec183804b194e1b3c366852d040e3e3c1d58e7514723a6a73ac4410bf62e3401184cf08ce118467f86a71ce93e3e6b08369096e39c25bdc0e9001a20cc6c1865f107200543c9897b0d9a060c14087b305ce2dea7c4cd1b1ac21bfc3708e351e3e2c7c00580e9000600340048791106600c43e987e11bca360c3b98cb50f951dce18282950ee532d61c58cb49bcb177c7c44cb59bca060c65a4d1b8dfe14cc68d4d218ca234827c6c3a51d690dde2c5858902ea010c1bb4d8d832a0a5c6c68b149f17162474d40f389c6136408280f29f13190c7094f8791be21f447889310b02217a5b2c01300160e9432c8b649f0b15ac74d4f838cb2012c1ca805e9bbb0c446ee4ec991be21f476488f09b271c1c4db40c98ad61a041cd84ab1b2611f435780c9006d3e063ab8f569eff013c02482471e753d2e7a586aa933b26740054f7d91be0bc44594f7b913635a446f4f79884210942d74f3b9e760b1a101c207040616c27bbc209041a16c22a7c54f0aa21aa2528c58b1d3526160788a5113092d460208b509eeb24c461fc695111d294661f8a509ee73ad44fc837f0b613dc601780310b6525ae1cf896a85170a2c49e43cf930a136469a8031003a104c1e74b55852e2d5275ac5b31afe16ba4cbc5e5074a265c75a4f6f883e106c2d74f6d8b62108c2d94eb5874a00bc2d949039e163ad2378c4e301e20ae46f886868dbf0c4c18882e7106e240c79684f7001a00246c18d9501d2005416b821f03061bc436f4f6b882a159a7b1cdab00063d8a6d5c2971b5535de20d83ca985b30b442f4a35850e251c4ae895511be21f4459894f146a2a1c4bd473d928e25744aa88b31aee21f475d87590b8a1cf27b4c56f0ae2012a6f8c56f0ae20132507c247141d16fe2df88e91be224d27b3cceb058d37be14d8dee9ecb15b43384f63847e0a5c53b89f904d930b6616885c854719c41514e7f8c2e0ab20b2ca23047e2b942b781651cfd28d61198a348ba3245c4a388f110be21f42e888b29ec33d840778227131a01227b0c04f00a211fa116c29f16b1053e1168301029d2ece4a3887d1166060c1ef4b1f85361c1c58f434581460a641a28bb29eb717dc1dd4a238ae2288a4c7c98f058935de4a3889b11be21f46bb88b29ea311ec23c809f072605945118b5e815702ac0014b2596be02b4592476f928e24c442f88df1166253c09e827f05e21dba607c245181d27c615a89f10d79126e223847908f63d441cb8f5a892f125c471849b1099125e24b849f109d3d3e223847908f6354c7a7481d908a1a5442f4403903a22ca1e9c3d307a2100c11e48b784ae2e4445b442d8bf20eee14f8f1283d70eec21686250069022e0f5808a9ebf2f3411d4f119e22250c43b85d511d53d761788bde9e933d244964b1d852e2c727adcc6b1b7b138c6de84dc975f24ac6928baf0a95364e1e883571b250166295852f001601626d5c23f061636aa753cea714d93d6613b827d10c53d5e13b82569eab05cc2c84f538066020465d4f51888e11e423d83591e9f31ac2714f4d840e070a1a2c9f904dd053e1a583450212053a49fc93f12721f8a371c3ed0dc613827a5c29d09853d2611c89309e8f0a7461b4f4591921bec3708ec70ba53d0e18789569e830ffc35c43218a660c8257ac5710ade2bd2279c4f315513cfe2e48ab89e63163c02b858a8c032d8c6698f310ba5072e0e586009997170c6654aef96c6334c7988d8289ef2f340068003107213dc57746bf91921bec3708f2d0d7e360279ecb6319a63cc46c04f3b98e2077a79bc42f1e6d2cde2178b369e7322cc6bd88f09e6f08643344a5b8716) (ReplayFast.packedGroup 6 0x24446928097042d147600286fb1d350c8e01b89e1088212dc2f78c1f18e613ec11e421b90ba22c44968913118a082e7688dac83bb216443b890f118222b47688d6a800b00140ee83230436082c6d08b1d052e1aac0a585310a66253210dc3230cbe2a040ee8005060e11047638b63181e086c65386cf0d9a334c79e8aef0bd620f4283852d0c4e00244198791001a04f424f85d3002a170c2178c510f3e152a10dc0050882303c5b18ec70646197c54081dd060e0b9c28e86cb0c4e194c27b8d83001220cc3c8800d043620dc3f080150b862d0477687588a3b141c29685310a3a34e479684f71b06002441985d30f2220f42f5801507fb124409e838b085e2db41e0caa30a95082e00283070882082c36786cb029619543548319024a138c26e860308b616242e3420b87820c8c32f8a8103ba001418385310a66147410586cd0c4e19546fa8d95107236046c18009001a20cc2e98791107a002c6d680150b8631443b4420b860e0c8c32f8533000a1b2418c83fd0416287a1fec2e7060e077428e85eb07820c8c54083fd0c03231c46f89311166217c44d873b122d0ff60ee83071b72001436483070a660c641e08b5b1a06082c6a7851d03ba0ff424184411b661f244bc860f0d06012c26b807b00fa19ec310885d116224b43a9891287fb1ff43074323800a0c8c1278da107fa3b1c1878cd309ed0ff62208005064636845c281dd060e0f041fe8ca70d9e1b3466985eb0a66189c6fa8d951b02360c00480e9001a20cc2e9800b107a25cc00a821f0b8a1fac5918769136231443c843fd9b420c5c1fe86cb0296194c355800904be3c046da43fd862e0b9c298851d0d9237d46ca8d81001220f40068837034a20cc2f58c13002a1d9c310842b0ada1342191c1dd000a0c1c22083231d8e2d8c60786b30b720ff465386cf0d9a334c79e8aef0bd614b43138d95001220f4074800d0c02005410f8621198e26c43c8838b085e268a1fec0050646077418383fd0d96194c36f43fd8a621b7a191c323096614740a586a88647077400283070bd61acc0a5853307fa14c43668eff06450ff618386b30296077465089990bd6001436483fd13621afe782895f1ddd1ace35486ab09760a821fec44107fa12ec35485fb004632ac23043fd85421aac2fd802318010f065db852d0d9612941e08e0286471b3c3668cd30a6619546ca8d811b060024074800d1bea20e419780148457310c30741dd800a0c1c37083230c7a28bc36685330a3a0b9c0ee85f71a4e2bb43558677097609d411588331b2a174c6c0883d106e20e409e80970de6085a0eec0050c7a1b341738a2f0a660c8c71a86e1060e07744648f450d7e13dc3c88d8301d20e2c0c185c9106e344c4f3875883bb001431e86cd145e14742998e350dc207741fe831516990ff60028a2f0a3a38d431e86cd0dc20c1c4f583fc897322ec44f8867117232d442440058882001429886e10d9e1b2c20f84b90de23a6a32fc4bb192912e60028531060e1b8422086cb083e136427a85eb00a2014c367837f0fa6189c757814b0d521aac25b82971e223b144aa88df10fa23c44988c35079b1ea46664005879a001432f86cb0a663192002c323000a12ec1afcc4115d90c8e1918bb6800b38d41e680051a4e095c36786cd0a0e14cc3138d8310661e442e980e9092a3cfa12bc31711b9001633283cd000a3b1c6ca86951e65085e12b89ef1cc500161e684b9060e11041fe80050bee1aac13a82170d9e14cc6c08833107a36542e988391bea0ba45fb421786321b2409284e31b7a00441af4005860e00142f48b06800b0c1c1e683fd0c4e38d425c84410b7e1ef441385330d9e052c17383330d56001413a84fb131610d46af8c9f0ed2235c5b5867f042e22fc3598328917f36ec49d86f3196a21ca413cd8310661e442e98839196a03a21fec9950d9a14cc18c43cd89720f3471a8b030c963c74102882707f919ee4938857115622fc3a9890c87fb19dc220867b00ae10d423383fd169d235e46b884b119e232c4348cb51141209e27d88268f7b3c8c4a344b9888213d454f851d1b490f3618383cd0d961b345908311062a12e425d8c95137112e62838311062a0c1c52843cd84261b3c2968a0f0976292404380830d5a03343548c9508820f3434384b917b63a6a25cc441075617ec0118461099e2e343de804a879b0eb47b485fb00ae12e41e6804304792926354844100ae1192507c20d009e084c3138441141e292425b86a900ae39c2524c4411492013c31382131afe081c1068a0f0d9e14b441683ab1576377c138804b1d362bd61b785890d4e39c255dc4410d0e1b3c296830715762bd4122804b1d3617c473d4af580723a6c2f88e4704912aee283844113c2091474d804b171a0dbc26b84cf08ce34441614a49809e189c109820d141e2bd474d4a0f8d9e14b42838307141e292460c8a5194a22aec540c4b70bf21aa2528c2a10d5a12dc4f04a498d9e14b42838a811362292458e8aba94932a044d88683060e17ac367852d0a0e3c444f08e0f011a01ac52884831492251c4788347122d29267888a49128623bc1a3891294a31104354802308c929267888e231c0a185c46c88ed175e31443cf49e18bd63bd45378b0d07d33ae44a143078dfe346c1838d1909f200340048bcd00160fa40188cfa89f314c44ff43e98dfe)) (q (ReplayFast.packedGroup 6 0x23dc5f840ed800a110435784651ce2090c60c806b0b4a09ba01ac30f15ca08fc2bb826d1ca233ac79d402b800a12ec6248e9a800b110400286fb006a00ac29680ed11e6124c6088e9a81db00ac2968e39094a00d42208e5f061e2b941ae81e0805700d400286fb0dfa00ac2e384b70fda17bc1b98e3b1b0a180a031cceb04e5012611f81ee805700d4220802b00c603f460880490ada30643e0836f19650126015800500c603f446386fd1262245c478848d128e0e2c01a86fb0daa0c1c0c880ed052e040402440ed92aa251c47885c311be3b24165889a80c7001437e802b12621bec4aa88f1128e170c48b848d060e237c01a86d5129e30d45638629150a3a6c1b187b90372333443e85f1052e040424d402b806a093c00286fb0dfa1b54183844107fa03b460885c70ada06e43438c1900560a5c351825f1e222bd42c48cd30096398461287f5002a018c3c087a50fc20d8c168848d085e087c64d8bc68057171c0dc8039006a0ff42b68c1908821a1c608800501da063401586c70d862084406402b800a1bec78884410ada1a1c01a8c19182203b412786fd060e052c64286af06c60dbc2418c25101a1fd400a80630f0200ac3d282e70d8a10bc5e3842b0eed063601a80050df60c1c2f8810109360dbc025802f0475012600286fb006a11040768191044a1abc02484410876116c6a24049860e00d400286fb088203b40c882250072063437e8321008600fc21b87f30752137c26e83e91cc2309c02444dd862e0c547af42258bf604040a541918882001401a80ed0df612ec14c86af0bf6052c29885330d8e1b0c3fe8ee701ca06441128e1081db093c1878b63181e334c07644d78506210a24dcf550643110444c41b9806a001422084bb05321abc011846108ca020c0dc814b0a6214cc36384cf07563b9c5c68c07009506e61878164820314c429986c71dce0644138826b048620b202ac5310a66003201ac0050df61bf436a83070882015408088df126203f401a852d094a38e41c0849b12aa251c4a7862911e23d3c2e18a9b150a1ee46668e9b045a21f201ac00500aa040407e86fb0dfa110401a84b706423a6a07ec44116c6303c0dc82d71b2900d600286fd020224c437d895511e210bc4a385c3122e12341c588b3060e237c415883f10061b5461a894f0f621ecc5428e9b0c32186c31487370f461d743dc8c79199a226c01a887d04ee33142a6850d097219ac07e8f368937126c7a88e9a88270d4c21d43218bde0dcc24786030a6237c407884e3082635da080c44100aa0c8451183fd0d2a040225cc4bb04590ff600286fb1d890c8602a80050df6110474d8b63181e06e459182d7888214c432983ed1696138c2bc8a68820306e45b18441020220dc2bc8c8283bb0544083810b08c506e60288f2e82032d8c190878d106e03c43c940ed9e5e13da02ac0ed00aa052c25d86af053e001437e83070df626e2076c055029603b42528e5f0936311c2e340ed800a1bf436a830701da231c46f88b305d21802076c0050df60c1c07681011b7203b41fe8101896e01540a580050df61bf41838441183e0dcc301848f09f611940288d030ada37c40808d4b0da503b61838153007201540a580050df60c1c22083fd03ba06e436982d719aa15b434380ed16761caa16bc055060e00140a5803907fa07740dc86d30df61104762856d19a6195477986868373110468181b9024a1cac0b98a1b1cf106e66818441063227e40dc82050d4a06fc0b9872b1c223a8a0eec0050dfa1bec10d805502961b54183844103ba328425c82a105ae15b4357868709ae1954329851d01da137422d858881db15b40768d3e8a3b03a441c8b7d1be9135e2b68c1a8973086c0ee8b0d09710ff600286fd0df6082a124c0110026092441743e98da6052c1918cd3083e138c3d68db486473d7c6bf8f4c8373340c18c89f91b1d015600286fb0dfa1b54183852d0a6214cc36386c300aa0c8c25d889b12aa36544cc829f045a3a14357893d0c2a253c3fe80e509fa384463f8225037234aa112c1cd044a0852191c4bb06463a1435f85ef0c050c8e25d844106460fa42b686870ffe118c0418d4f04910fa625d87fd1e0a110459186211b22353c5bb85790ec6384475b432389760c8c74d822d11850f9e02b86ae864712ec1f4822d1e0901561838055038f237c0a9c695110901562208307000a1b5437e86fb0a0e14b436183230a3a15b43ff8c1f00aa231c4aa89311166217c48b88f1027a1244533842f195e152a02ac307000a1bf437d85070a5a1b0c191851d0ada015448588a9117a215453382e90ea9015600286fd0df614b410d8441060e1b5428386c3064614742b687ff183e0ff400286fd0df614b410d8441060e1b5428385310a661b0c191851d0ada1ffc60f80390d0e20840a982cf1a9e183430581c700aa0f9c26b85d305d20a9c3af87651b5a1fdc4198781108608240378f1b0be234ea2e9c5330a6220e43e58e7d05c201bc771451d8a3a236c6db88de8a3b082c46389311166217c48b84911e4d082e10d8db30c42249c42b890d041622aa1fec8bb1182227c45c83fd10910c8e298852d0a0e001437d86fd060e147419185f10c0629bc2e98ed68c07110425b8c1f06e6123c27d83ad047a0f2a2e9c0050dfa1bec296821b0daa141c77a8ea91206347c30b82e910b6) (ReplayFast.packedGroup 6 0x101c1aa836b0089180e2878509116a00144534601887e2bdc23285e786ea140a20dc41b14b5165610f85c3085e00cc09e854d0f3e1e843a187790f7629fc1dc85951995175e31885c30445174e28a8a268b4b27641d08bff0ad61764552815703660dda21ac435008608da2c6c03f0a0516064ae850b124515066f0860a82fb217c46f817d116514ee485891709d624220bec95d16ba05f2299c8570d22217a1c8ca8d14590d3e4868691122d05f65468a2a811f15d42994001806604f439987570ef202f40be83b9178e0e44047834f000114ce1a98c988a5b0e94729852c8a63206c484452d8c8a19d228ec85112162a4c467450d843619140f044f992ba3aec35c44f798e236a416044ef94560bc47c087d689db2574498885f1166226c46f88c7182a137e3b289bb0ed21d5c5578bb9116d137624e8e0089a3223c46988a905e23d5a250c4a5087e31844cf449d80a204ac21e8e38893710fc2328e7100d6004423fc99f1dca11f221dc0970922336a215c62312fd106e3ba878519d1104e1c089d887fb1c1c4f9413989da04e21f9c4ef124624c4273890487d3125c473849d10a90f9e3638e6e879f179435543cd8bca36321e5c12b077d0f0e2b58a0712c20c0c1bf43618d061a141b043bf8a7600142a04229832608a40e14395883210942b34207873216240298207072a19d21ccc589168e19fc1cac3c317690d3613e818313262a421a4c47908fa14d429b8073005a000c32a881883db07b44a943218b82015c07c8dd28633123c47843078caa335a16bc30f0d9d0b4632c86ca859b192c5f94005800a374a157c3590749097e1e68a90844b03bc6de421b8ad6175c2d740fb81f6259a10cc15d033d069e0ab81a683c7185c46f40fb81f6078a107c19512ed082e2b58dda83c723d410c8715059a0ca20f0c5d90ad63ad20dcc5730bca34820a6c5e7029906de1a48900833b34542c4419783ba03420c6c1951c29033e06784e282f3077c636417784120afa07ec315032e090413940f38b2e251a074c5f30b19033e20d83591b7902ce66a81250da501de2b5868680ab242c2de8926809b08bc59e404b82e2290a018c931118e30cc46f402f8ad63dbc5784005800a170200ec8cb11461fdc435401582f2163a003c56b06de288c34382471ee100160028007002a14b45584015800e12dc00285e30d521bf436a8441148a1fec71a8307002a00742b9864d12fa16bc2d88395073209840af802f00de01cc2328463077e1ffc74482e713f2047c06880e90c02188410588d4803b001c0028a451c6a3a6a00ac007096e00142f186a90dfa38d43fd84411d2a015400a8ddd003a014432b83991c2a291c725805f033e1a0c1e7804d1d0a06dc07880b307a2117c03d401d888226140258369003a00c41e9404b8882118427d8a0b047a0e541e5401580aa11040028e95000e12dc2f186a90a6214cc36386c31c263e0c12380f103de3a3c2304007800a1104003852d133e38e41d183a1002a012c326897d1d1201cc682831d1a9d012e37583f31b7a01046d84015800a14b471c83a1074612942208e9500aa26145af4007800a0c1c2208015009615cc3268055000e14c429980771afa34545a2860c800f19342b98e8901e6033c1d28cfb0b5e1284107800680ef012c02a8005088225f432685730a6214cc3ff8b651afa119c5a7806f14c10156002844112fa19342b98c0f16c6091c16b880700aa11fa025c015000a0c1c220804b0ad6176434380fd0b120dbc0bb80f31b7a34547c680770b66013c4cb8d6682ef14c42998f8c81fb110400280358ad61a1c2ec8e95048e00d2025c015000a0c1c07e8e9b0df6177c321804b15d905360c985b4809713e436586cd0a660c64107804b1ee503f60028e9b0df61b842ef86431d8e2c0470940f38cae3c22076c6fb170d03a64aa821b11b5035e2b58bc0809716d42ba895a8057190c4ca4015800a11040c880150ae619344be8c19100e0fbc5554015888200140c8802b053200542b585d918322bd47b840158056001422080151886012c06b85310a663454074804109f637e407282af0d4a0632074c3791a66015432c8c0881af310c209843b0aea03cc73986870d9e098435185b28097310c22080050322093c57285751a6610ec27d85310a660d3402584f6802b0a5c14c8441000a06441838a9f01ae03b435284f9031a03f4283853300aa00244198d81107a03a43c884d11bca005207ec005031a13e422083210d9e010c01f8a7081db1104002819102ee11842328e7109f63014121806b01da14c42998009062a2d0a076c011060e11046de8d4b00a626540f1814d0f9d035e14c824f000a0c3c11f80d70d4a13e4763818d09ed035e22084611ce207bc113402b888200140c8802b0ad6176460c803594723dc2015c441000a00ac66f8191060e00d462183e708b63a3c26c8c0b101633ac0dc8d150d563ad43638b88806b1104002802b006a00e466f8191060e03b407e85310a6606e435586c70d863b9c0ce8beb01ad06e629985310a0e17942ef86a1031a01544198d81107a03a43c884d1001200562c08014831b0c5471240fd888200140c883071c6203f435586fb02020534170818d064100ae00284bb139a00aa0c8c2411d6106360f18c568203065411d40fd800a177c35084f90d9e1b2c73981a5062e))))) (q (q (q (ReplayFast.packedGroup 6 0x22a430188a4930b12ec14f8bec8a2f111c25780a10a2d22de45b89fc8cfb179414b8b1b032200e4010cc6714b207c401041b58b6206d433e497f852e2fb24bbc203037d017e1d0805e85a31b3c4ff82d1062623724b6c54b154629f24b3c2c5131e077a12fc6f904bd248630b892092bf17a4576495b8c623d724a9c593110a218c44e8be5129b0bc45f0414380a2050c2928e0a8abf01841ca84190abd2066030811f823e382a1e6c6850d020f3226bc8191096135c422481990320a24142886890332214146886280c3382c40c80609277304c5cb8842925b1aa466086ac8a6b14d46e6492792aa237c42f893109da23c248ac6530caa23720d2c1a5074629d2481c43f1ba5169e23c847d0256169c5b0853e91ef3c2c767888491eb142c59448e1894a374a46bc3db1c3d23262b98ced15ce04b46c583be918b21144458df31a45230e1c58adc90ff21c428a887e918332d4445445188a2374a45fcf59130122f64748699110d01ee03d8ca4851f222c447828f110a3c9c42248b991ba0efc3258994814b04b4366402d814a00b2455c8810d3222aa1ccc4b31ba5081e1cc82070b1522de25585e3073625b421286b2916b1bfc6ae48199c1601040858dc4829f013c0a7427f827a09fc40c48778a1221da07dc2e90eae1da452f861901f522c6445828f0a1e001444e48ad812e0a0453e875b1721228e5438a9091330e0444c489f8fae1de45e383631f15206e2ea881a8e531ca426348998c4e276243bc6f91551219e3728ac09053025c414843a846f15c40ba4207840e07c411b48618702072a406c52710190e7e2b585890d560a845ea867f06ee0e7c68a485d8baa3332424c38112c120f6046800a81770a2405e80bb0266218241cc4ab17ad20de36786cd19aa20ce21283be905b1b745ef48278c9a2aaa410c56d1731206e66687d115810eee2f283ba903330f4276480d8a522372123c2471949202e0098577171d201e2b685890b1634043f48d07083e18323ffc56d181e28742c4824706de32923fec6af0d5a17d438645b39eda06742d945a98026003c72185a90b1518fe31f864111b91fde2ec8f4b0ef91fd6340860d083e1842225c44b089232923f9c6cb0d9a2c0c09688dc807b0c2c01e47e187463de471c41b1843e17540d847cf974a33a23e5c8ef185623c23e0c6311a111ef63eb8d548f6b14dc46e47ad8caa1d2a276c6f909d91ea644b8845111e2b44442888709db10bc27647a5910e3c64445479989661e3423187c3010b0214652479380d639c2328cd450f31122e2458c5908dd13e627c89468647076c4d6423b8476013c19140e9888a110c652868106e603a210ac11d0225075e46e819903ae194410a47918aea0e8423c85210d6711f435984788f1b37f472c478185fa23723bbce6b0b6e1ddc4fc46618b623db4330444f889e11346524777825a2bca0d3c5f70976349c01c81a703851916323864511b91dbe28a89228ec715cc631475f8dfe26da2e6c93d0b9a21f233dc0111ce1157e33d855e8eab055c0cf475399ba26bc671474d91c20014468418d862a0c5c0c688dc8157083c055819512c20dfc094826f074239823a5c5370a6a23723a4ce1115a51bc62f88cd88dc31c0c37e8d990d9323742938d9a8d13145476645dd8baa1d143bd8a7f167e0eda2e7c6fd0d51153668186cd084a1b3a289c49115510f4e252839b0bc62ac45b883d286b72e3c1ad85b2836306c448a8bc689db04f424f854c872f010c0ba41cb8bba15ac2d9400d8262312a005cce30a2a2e82004c00d0012002c0e5868885ab2edc6e942d3896e0ff20e5c4a503950ad628a8a8a854b021c0a380d0839710fc5af41898aa62b520c3c5cf0d59000e34d85c712621b2421f88df10be04f4459827f12ba0bc41ff883f1006226c2768cbf054a1c3433285e90d5e0a840d486e1128e000c3ab8f7b1eae061c0c4808d133e141c1cb894f19721dbc15a89c705a60b543ee87b50e3e0cb4110874b0e9a1d240e58714872f17a479a8c470941000e4a3889b10be22cc17887690fae2d4c6aa85130592248c4a78397000516ee1c58de90b75173e35785f70e190e5e18e852f1ec1000e21f8003072e303c6ca81d90b9e39c459280ad09410e5e21083971e9d000e23c847d0a5e14ac63580030872263a375c465080e2bda370c5df04ea2c7c375843f094a26fc3708aed08ca13b400385c68dd722cc58f827510be245c37584b30d4a24c43648005124610ec3c7875d13b60b9c4c146eb8bbe1bc2370c5df0dc22c7c3758275094a26fc57684ed094a10fc3438c8b00de39c439dc36f0b8d13b61ff84ec8de32bb44fa86c90e0a24c2370c27510be01f4459887d0dc200441508707176e1aa448b8483096e025c4788033197605ec5c786eb8ad6171a370c85f11661bac370800515da190c4918483094a12cc2d785b1122e24c41c0817b0a12285444d46eb8aea15dc3e046e180fa22cc43e827510be0a843838bb70d52245c24184b70966025c4788b5d006602ec65d873102f61e142d9838116d9069e0d381c48dbf29142e346c98a8605f648b83ff02f910d633b84350ce91afe050809f133a00b2359c47702563ad233fc56b13b237fc2d940ab92c20e840ca85dd0ad63db41078a011ee209045088b670155159e2af85670cf7042c030465f852e2d621b5c1110af2) (q (ReplayFast.packedGroup 6 0x92e4898617122d00362e383990b9e17bc4d280c1001a23bc30b88f0801b03042e38399134a295c44d80c107161bf41cc85c7134a173c2dc85ef0be2295c5578c910f661d1c3d887370c52217c5128d3100661254125850718f200345264aaf8732171c4d2895494af1a5430b88968c6b18d478b411f901a2374028811e8a33237c45989470a3221f240ac8f1102a217a460c8810f9b221c42288c110c51b463688d03103114a636686cb062220321bec6fd061e0df416b86cd0f9a0a64294880d0a4e08345574a4f8ad6176432185e113b206cc68a8a4e8113295c0444aaf847e3d9c707427984f221141408880833b22bc029804f033922be5d485b283c305ec567419d833a07823e8ccb5115d1dce2f28a068a231f44684414f8bbe1c1c14a814f0ee63994667842507950bce1798510955314946a14aa7880e34ca552c4a50532126a550c4291c9129d65de8aff176e129402b849a80133c7c29a8d1d001127e625d89f48fe70a845c342d18df60b4420b87f28aeb29d405482690aea16da2dac64513f216d2295c52f0a56237251bca89146d1afe1d083a30d7d23261d08ad886071c1c5c3430186020c0c46e4123901a1b42008c0110246003a008c071024600423c1c78315d11fe614c87f881570a5c055425584aa2322546ca8d03da162a3fbc7070fed2a6e25989a6952713b42ee87a0951b15cc36b49d589662752000c0010ed104a609480ae950f12ec6ad4a83896e2dfa540c6d71a8a0fbc7bc8c0b077d29ce2f184b70e1a1aa2538c15702e922de2f18447116d177614680330ad61d142ee8bab1a8d022e257808a94d317bc24746c98d92268a4d2c5e91349298624d836f146302a4250423d8a0e392211bc373047a123c2c88043046d0a0e31886e50505167e25d8d6288e72ca43eb8789150a11cc518859e94bf13ac5284a5b8df6349a52cc4a108c929462848aa719d1133e14b818686430c842b684cf14933404798494d89761aba141c2831299291e6768d0300d62b9a3c6c78d0096020a521c0f50d0d0616498842f12a9009e0138184918b231444944df849e137a373c5eb1d91022e064808a864f1b9c193451b8a3625721a4c0050691287e35b8f4093cb11ac4f2496d892225b24adc6e512b524ee37c893a84ff1be413f45958df21652279c6f309e514f6002853c8f3303d43cc474988821d22047c013011d02ce09380b28dd3287c3744a038892280a45dc0f51175272637389c881d703ac7bf485d8df2217251ec44b1ae925ae2278d3488ef110423b479188921e42226c44d12d523ce22588f2807b08fc01e49718c9a2a0a3e1c4430f8511164b88ad881eb110c07a40e781ce3292075c0eb194902a60548ca48107020c65240f181e23292037c06f194901e603c8ca480e701cc65240f5888a3292036c06d194901d603a8ca480cf019c6524011802203d2007c00f01e902b600780ac815f003c05740b5801e02d2512c955144a21f2516c28d192516561468594944b2894478430780a6013c1df8306944f248c4988509122d13e62c084f8943f1b544ee85ea941f091c50e4a0b8a1210bc654854b09d628022e9c95512ba251c49188f110be245c24a85d294133df44ae498b931622021f4c49707d223e2501cb7308f11ed637f8d99061236743da43098dfe366436586cf0ca60c2446e4a019262237c09e885e93ff1bfc4da40b19a5e02c22e8c5d111bd21de248887693e7021c25d80d093cb3b64760846f1412025c42646c99b420c5c36448bb8a021e62197c8a5122e243c45d886f065e233a4e1c6fd13460c4c18886c893471bf436786cd0caa20322b2cd031cb515862b086a50ac9205624a8f268eef257446388b3122e21f4456885e8daf30646088ca48cbb2fb44d1877c8a3718c4498891711e237a4565418b82de062a266c6951089091e1228246895b1a0c137816119a1022e05182990076022a23bc08709fa118a1cfc0a309410dfe28184010c16146c2d3437d9ae20c3c37e86cf0d9a14a42938d7e868b2a244c04343891e16ca121c5d913ca090a149cd611ba5090e3be8e670bb215ac5ed84bb073e2e9c2d942338976374a04fc5e3095a22dc04f8e54844f27342e3416580260e8433f40c98532028c0648685147a112a064c299095e06044b183a3019204b40b286830689032640a80c882cb12bc4b183a3030204b41a2837f0482090c3bb40c99cd611dc508406b825a3dca02cc39b019229cc22588b6803f1abc00285e91962374c22086af00ae119400286ad1c7a17a438687f116b21b542dc801f00d6052c36b850700b2126c180829302f63b141ef406b88820be44f4806b02c9007e2f48f491ba6110402b846108ca205c00f80c1855a253a00fc0050bd208cc6e98e110b7219741be84cd131207cc0f887d90e021aec28382e70296089c1a1801f0182267c34f465d8bd2379a266c5e90466015c2dc8dd308820df44c487d90e021aec28382e70296089c51189c319490df600282331ba637b4536838106fa185c266437d8a0e143c71c837c86e31104708846108c63a3c1b8865c93df12dc3fe49e18bee27824f3cce1140527863838aa0844724ac4a088ed044624424cbcb29132e29b24d6c4a5176e1abc4d1c29b0e19265e2838993870238e2010c5e5052e00824c7c8f7108e220414288a093172214178889c8c07) (ReplayFast.packedGroup 6 0x13b442d405f80be157c26986271d3615ac2d285b080bf157c7c2805e813f10fc2528af7154e119202fc4d304b6027c2af86270b5e16c402f899f0a6e1d2c42081930541017e252825b087e157c269862700be322c77d85b102f630a400685eb000a027c39080c10c5a18bc13a808d04ca1b24752818f01f6078c129887d10e221ac4398865059e13ac368c2e904fd094e65b821f05d2094c3ab876916de311449840fb90aa20c442587df1012211c4218f03043e03ec12946c9894a096c21f855f09a6189c02f8c290b62003404f80c10e422bdc23284e5080e0de42c581b30d92185c42f46c9838e185c49888f110fa127c549425b8c5632c204fc4af0c4e157c04f862b0d921bd412d870d0ef91b26313855f013e0a7c01d80c109a6017c3908ec50c2a24f42b589d90b620e8c2d2843f032e02847408ae88cfb1424289462b8c561c8231bcb75139118ae315894f0d6e18da328c9d31ba518de34a8be28c5312ec0ee808301a118264468845110210ec3ad898289a7134c2af45f591a213ac46f45cf893e16522afcec50abd159e2c184648abf251c4aa8629129d154e2598e3d0d5d0f1e11f8d49078d14a675d8946878f11045728c110ca203c401e84e1190223741e38608889312a42248dc308fa149470b41658bb205921e7c0ab0cf908a614b83cd03220f3c0ca870d045200842b58a810cc1149e3428460872b0e543764523892a3532282cc0509ed13ce25285d90bde126a1fac69504a10e66284850f0e990e56143800d11f508de1b985ef096e0f541e88415046d0df67568dd286630e2c24a8b6c862f025c1c08d2d1b8d027e2f189fd0d02027a152cb9b0359065e04f825b095e1df44e6856b08f614dc3a586c3159e01dc2d2819900de065a12dc4af134e0182128c5c100030a8444088851eb2218c12d831711160944000889c84a3211444282a5110e00cc002800d01da22344478897027a127c2ea8331094a222427387a90f3e1e9c39987430e3e02f453f825118890cc60768331112d0c5e4408885108a0a94443845111120c5c002800d01da2234447889715a2142409e8337885e25b218bc845110222141528887092a025c44e898b07220c5c447875309662a6c44689cd112e31bc6e843178daa1b945c38896854b178c3fd86af1112120c25584bd1116223c45884f31135096e6e9886311020a844428f59054a096c25b88910d5e17d46e0889684b7220443188851eb20a841528893030621144438cb51116129424d84a10d5e1ab404685fb0e0a1bec02b888f113a262c446825b1aa90a964498183108a1fc444385c9006632d444584a50936274c25085e9011a225c53f8cad0e8100061508dd30002224c08f85c70fe217a44e988c08003374c1508845110222147ac86b71316218c3f2880f0b261fec4438227111e0e4424f888b054a12944e68c491496225c31b8c45085e0002113cdd30966089a152c2a1108a1adc4c5888510c60c5c15288970dca1aec3ee871f188a223c2548331939a375218bc881110a3d6435b898b10c6224c44d8881030620b208fc8850d6e225c372811e854b0a844708c48849705c42b880ad00a22efc21e420d9ab635b451e418980de1a1a091ce011c2e0de423240c78b8e018648184a9045a031c354821d00c21e4409181890aa237f423d804b15d10626254879112062bdc043878c8247031c254822d043a01842b5879112063b7c1bb4117821a0b0a030c4a90d5e09d44eb8060818f12a4116803b1206031c36a87090d46045c05185d9001a1cf434a811f910a224c4408f5912a5045e51d847a80c3003403040c7977a12a411685d91706003425486ad04ea0186143873d0d2a224c4a98880801b1bf41cc85c7134a173c35685ef001a045c48189c5018e018208bc5c70dfa00345c18399134a1c84356829d0b9e17bc2f8877d0246092c08b8e770c2e141208bc6fd001a0e64356829d038e1bf42e3824b07322694390877d1cee171c1258399134a1c8473685c70732173c2f881170d2a21f208bc24b0732171c4d286fd0efa047c2948cd50c4e048c0068b830e42173c2f785f100761ab413a85b9000a087c30b88f1186a22cc1c587b303060d3438d875d1ba605a417382590d9e02344068527054a08341d5831709fe154c0c483f501a2045c5c68082862f1f0c12382c7001e01b403c84628497047c0604123823e048c488411f8b8e1bf40068b8307321ab414e85cf0bde26944e189a30ada15343e4811e8247171c1cc89a50495018629184791ed6382a006c00d00c21b8437e83990b8e1ab43be89a50d961b3c6cb8337072901861cc85c7001a27fc37086fd0b9e17c42f7877d134a141c291852714de25243818e050c2e23b443c885b0fa23c82006c5c70732173c2f786fd134a00344e189a30d9215b468187c9101a2062006c5c70732173c2f786fd0efa26940068523024601843688cd50abd018629185c70732173c2f786fd134a240c5548dc300c210542b3412387321bf41be8e06801b1bf41cc85c70efa00344a085c707321bf43be89a51bcd00362e383990b9e17c42f785b90dfa1df44d2800d11b6232c467833111b2212c434862907161ec40198495156e1c5c63c8507161e10a44508567009e335418b8122801b171c1cc85cf0be22694006887b10f2185c43e400d8b8e0e644d2800d1222))) (q (q (ReplayFast.packedGroup 6 0x56c75843199ba63a94041806f04e61bf218ac62700fa25744988dd302ae16b4752808308fa217c5008b5d093e29343e386b883132f142b585b102ae0622154c87d0ad616e46e989550baa0c620e4c69d0b81036e45988df118e0ba440187690ece1d5c39f8b09054e0aa40e4815501b5095e18a82568a3f23c448b8663114a285c60640f786ea0dbc022806701ee210a1f7c56d1a02163a1f1c627156a37ca199c57b0c210c364788955128e170c4a786631d4e0f144978abd0b81033e07887b08197110429580cf1c71030e06580c308c903be2e380158b8203bc027844114460054708872b181604b4112846705fa0f8c1f7804503be043464e42fd9446283c075422588820dbc5078e8e802b03bc220801506de091c507833318e100562208a2301de089463886830b1217c400a4225800a147c0778441025a0c3417e831d14ba08942ec85ef0bd217c47458cab0d1e28d23e4c0770742091a112c0510b122b6c2b782248e2315bc2b887c8889f113c07884e081c704ec09a80e30e21236634a888c91af18c44fd8bba91a711146e948a7896e374a43fc88b110e32d44224635835223440a488a703523c444a486310c6921d63a98efa90871c3c3884283926a235443a828311211d6e65c8878866321bc43f8863108621ac5a0875b066123461a5887c8a47222c44688450a46221a465c2c51df522ee08f86950e790d2e48b834b11e12166475890f123e216404b84950015229e0a488358db21c8231ac1831c5d180e30188350c69215e41a860311ad02ee41a80ba885720d42154027906a009a04dc8350135016e301805a80d320d403444318c0620d421840db8c0620d406d40e18c0620d4070470f8c061c3a023c603106a011a38ac8350e291c4641a871082ff20d40bf4641906a25a22dec391108908d63eb8a850f120cc42de8856834f1c1c4f08cf1053608d432084b7034d22962e48a2091431a54431487990fa22cc4a388f10cc62c12415c8870d2a23c2137caeb08021e32094c26f025209aa1f8c04107e1203e008847c8f3b15ac432459b9aca166a1f3c42107ce0e9a3b7c99114fd180e301882a8e4f14c424746038d2a203a298c5710ade1ea2168c8b1111d085e3b789168373085c0dc89851ba5085e2f285730c9a1dcc68b800d0daa17ac5238b8705a206d20dcc5e50ae619340dc87730b62063c393817b0b5e0e040068005103a085c48b8931124622cc43b889a842f207400685e50c9a345c2b987730b5e0e042d8817b0372063c39380050c06234448d89090a62229c446813d10e6085c28382e71d11180e40e800d0bca193468b85730ee616c40dc818f0e4e21e430188a111522294275813d0922151c3ce8761098e0f5c4b84879903a17942b9864d0372345c2d8818f0e4e05ec2d78381001a21e446988cf10ee221243cc00d1eea20742f2864d0ae616c40dc818f0e4e13ac33e8e2690ef1424439c491142920fe498892311be22cc42f8877122d1c9e2b9864d0b5e1d2c3e28e89063a374a012c74b1d0d005e41a8017004a1c9a41ac83f1069085e13b821690e3128c1b980e9102d0d6e340835a90d308fc70c41dd887e12ec3898a9d0242077241fc695107d0a8e2bc83ef0546075226cce1109b121962c4858b06ea05bc0b988bb00891e660b781730f31212e1c58785161d211e00380d690830d641a98a52906315b4798482d8b162f6240cc9130dde242a406c36f08a63bf22b3c6810acd202614d8b588fbf0e2c23946d78ada1b5a0f7ce1103de31c4635899e8fa30da46ad84648f9303c416247bf967638423d8c44f12d62f0c27044d998160efc26c451f89ea03bc28f8a5c8f53020c232478d802615ec1f8475384ba241a0e6c6410c1a073474c474d848e1a1a3a0c36f141d1cde1b18bc88e3b030c250471b8daa2ef41ff4717827a0a3405e4703894a126a37ec9cd15be0a8237ac4a515be126a091c43f094a38e423e812b02451bb63138ace8dcb020c231462f95ca08fc41780f503b60fc43fa862e824b049400746e194d2374a364c23f06f9199e34a890687e31834308841f07e118be5a8862a8a231444334462b857e0c3418588dc8beb1a5408f45a58e0a33d21a2c6b7049e2214449888b111a262c43186dd068a33722afc70913b911164d883c91e8e1c321e4c9b10fe21c3414d8037046d0e662f7837313a603345fa425b8b4a1efa11cc62b0e42017c00689510c2e18ac02f800d12b906360c68297088a2c520f1c00512b9017e2af805f1d3629146e9405f8e42017c1e4862709a61c842af805f04b600140f18931129e23c45138185091a0a2c2b589d9070211b43c5877b0cce2cd47c541e38e4208e43908e9d0c4e1c842af81e304b600142f583991242123428484eb19461e7c3c4846d0d2a18841c089d911210e6646c88d111a6232c46f85f507321234654879f0f1211b430e838113b2235219bc93111e222cc513885f14020cda316c48d1415169614680330baa04f424f842f0e6e1c743d180bf178e13b403e8a6284a70a644a641e38abe18ac0f18d171961078e269855f00be3a6c0f1856b052a189c2d889d90b1234540298ba883c7134c3158cd9196103ee14e894c80bf3a6c269805f0c5603ec5db86ff196103ee31384d30abe017c2b585b10e4218ac2d28cd914d5017e269805f0ca1030646c88ed1256) (ReplayFast.packedGroup 6 0x221c125836f0b8601cc03b8892832710fc2598897097216e45f4879915ee00e444385c3112615ac3f0845d1b92064c4bb445d88f6395c62f43c987ae374c63b87570fae28ac66e85071aae2232133c3951ba612e434a8845110a16e4447845d113a001444684eb04ce222c248852c84cf1a546e985b908ba227444b84b9094a274c32f8267110e0dcc61d887103760f22133cdd3094a10fc34a888f000a22342758845110a16e42e184ed11261e9c2b587e10e3e1acc3e482668a5b374c25c8845027a222c458867d0a8e22043cf8e370f12221c674846d1092224a22ec88f0972211444286b7135a1c344458b1d072222021e1cdd309721a542dc829b163e157c40487f113a61bc437484830292221c44b88450b86224c2b581c905232204117c88f111622c453e87890fae1f8c313860b00bd07262b58dd30536274c44586f1029212e43f880391012120c53d8195041e0a441e1822f101a1d2467c8627107a2232016c05d0d2a16e46e981c9090612dc25984a5097600b40f982659b26218c447888b108a220413c88c11162025c53e88930f1e15ac2d9875d165900b66e981c90966017434a802d110a086e379888e805b374c0e484b700ba1a54016814903e6374c25284b70d2a16e437d8863110e1724449856b0c86162410d836f0a5900b60e4805d0d2a09944428dd30d2a120c25b84b3094a12ec43185b9111e221c445884504a222c42e4813d128a224c77d856b0b6608fc1be8589033622341b7845d08a600b427583810a8e2a8c59c46478c4e2ad2295c8e50b92243a132cdd3096e09920e4c05d0d2a374c0e489a50a56218c44b85c5148a224a322c0cd006d14ae0e489a500ba099634a81f28393017434a83d7039207cc1eb805d03921a546e985b915da052435487070c8a0dbc1ba86af04ea218c4478887110a1724449856b017e055c10d85b1171605ec297804504ca03d4220819b111a0624440426582f609d46e9846309fa041444681891102066c13241899aaa2a244f640bf8d521c1c4428887111e218c6e98aed02920dbc35782750daa11645e281890c4e14ac03e8dd301063a94422813d093e00cc05f873113761ae4283847b116119162dc8863110e28fc142c5c9112507ce43188870baa225a0e4c5b90d2a374c0e489ab1125072634a85b9111e218c6e983730d5e09d42c985c5112e0ff4576889d01360e5c21f8c75068a38ec440409b8d2a2bb444e83fd110a218c6e9837308822fa424784651c221a0c2b7857100da138c0418a550a0e21143f481f3128a232a02ec5b903920f5c6e9895900ba251c2e382850d521b54322887d0b921714478895506e638d438283fd15b625744988cb9013611045f4848f08ca13942b7857100da138c0418507006e280455083d48137374c478837315b6253c0e4895907fa237c3548705126238d44ae889b0daa251c401892307ba0f6c47a87d70eae0e5c21f8c75122e00dc04d8f38872f374c1b98be9091e205c2b88503072e2952322c5b90d5e251c2e38dd30972197c404800312aa170c478837301d211842d4c817037601141ecc17314a90f261e480050a0506ee1b9840503762952001c6a90e0a000a142c1c912b201744a385c71006374c24184b70966129425d88f11262245c331885f0b92170c43e8955163e237c44d8285060222cc0be884b157e001437d873105ce0bbc491866b10ee01fc366863d129e0f741ed864086032c7c48b89311ba60a5c52d895d07fe2d7451482e7078a255c11f80f5143a11cc4a7405d8b8e07244ac85b907ae374c44d805d097208ec4bf880901b62694001caed0005036e6e983d70392256444d823b148a20244e682750efa1b5425c856b12aa036c432870c81b7237c0e4895912fe22cc6e98005001a06e44918a01129e0f741ec8301122e10fc3f086b30742322c46382cb01b61c92180c46b066d08ee6e984b910be120c25b84b3094a245c10389550dd208ec45982a9000a345c19b42a9922e025c13d856b12ba2d7453e878f0f121d743eb82590d7205ec376423b9ba612cc25c84b7094a081c374818f01ea245c01c84830ad60a5c3b9819512c2319c313842315ca203411d817306021d7c3a48cf912ba20f44914207807215ac58f81b502fa29ec3b9866f1a4d06d62b580ed0df6190c527821b082a06d20c7c18f1015017644d856b0b72374c43e805d096e12cc25288f10b6617542c4895506de1174229819f13b216a4016c50d0ad619fc50c8ad9005a2fbc13686a5040d067e43e8dd3096e23c425d885f0066129448b84b31262120c1c083a500a60aa40cf8ad917de237c29686d50d4a1bec4ae8b5d08da1e3c3c4872f0fae279c38b42a982f6245c498819b1166285428781e3144d017644d856b0b72374c3be89cd0daa0aa44d28adf15da0174522893111be257401d8a3f06de0c540ab821b0b6205ec5c5852f0c8a01140cd88b3054235a423b87570f7a248a322c95d11be2694498889b1ba603d42318175141a3844082810b0b02099445982a109de02344f9426595b2099403d452f907619e20abcdd3147e0dbc522805d134a15ac3238645178a14bc5c781570eaa03d477e452f9ba610fc57b852b02ea029c01f899f0a5e140a18acdd30efa28fc1b78a4511e22bb456f89a50daa21f444d856b08b22f140c48645062a16cc18e83190a57)) (q (ReplayFast.packedGroup 6 0x2ae143800d0bd501ae2e08dd30b8e15ac0358f75001a27540a480ab0966269c113872104ea039434a80db11be055c2d9817b045e290c758819b088222cc10b8a8a82af374c2e3856b14d103962e08dd30b8e15ac5348dd30b8e15ac072812183ee28e477e40e59ba617040358f7513aa2214055888b044e09d425989a70e42003414381490b8e15ac440898b0792211425c85b302f608bc15a8a431d62110410840ab8b8201ac7ba8dd313aa171c2b583d7094a274c24781930242269c0638865054101ae2e3856b0b8200b41eb8dd30a8601ac108800508821a1c05588b702922edc25289d303261f841cc80e50d6609d40908bb51c220e042c4836308be057c5678627040e1efc0ab42079df61b542a185c70ad6374c390865d0e1a0ec407d820711e2217c459849f181a26f44b742078d2a133477088870fb2127c59b415f8b8e0e6477d8dd3032615ac0bd815f0b5a01cc297860b133e08e4283832b0fae1d5c6bc8cb68157171c2b58dd300d608442208687000a150c2e083d70156052411784b9032a081c32e80db09061a541488844845f374c522856b0b120dbc03b81211acd084646c8922840f171c6e98a450a8612e458f8195036a081c0a4819f8d2a099a055c5c70ad60d0c6e9406b8b8e15ac6e9806b068601ac05585c70ad6374c522858906de01dc5d481219ba603460fb8efc80ef014c0278f8c80d70f5c2e080ab098a150c2e3856b1ba610fc2528077032601ac0af806f0c0200fc538858a80d7374c1eb85c7032615ac2e0843f1dfa1f8403b8bb700d61e2405580d1098a150c5678121009e196429f870d133e03ec21c41218b8e17042b583d7073201ac3c480ab01a2131419688070cc1034626285430b8e15ac6e98a450076067c5db843f094a274c03b81930fc20e6437d87070d663bf4150831b0d7e267c29f804f0242359c0688ed50631067e2e38dd3148a13142a1856b0b6616240cf88f1122e289c246846d0702276410881c9101a114c6b386868393171c18a8156833f374c522803b0a861a5427582a5110e2214458888b091a1bcc236846f070202344ec86270c86052435c87db0f46151c098813d108a12ec05f80d0815701ac3c485430b8e17041eb8dd30972067c77d822f148a2c7c05581b5040e0ffc34a84eb03922112055c5c71ba612940558047000508be6e985c70972150c2b583d701b61ba4390869509d621140e484a50156123c4048881110e25cc36888848393222c248843b0a5a22040e48884833f374c2e385c1097201ac3c4856b07ae0e640cf80db0d2a222c422843b11020f34572419f9ba6171c25c85430ad6291458f81b5040e063c0a4869515ca099a035c35b00d6171c6e9856b0b12001c5d380f480d7171c2e08dd306b629143eb879f0ed2150c2b58efb045e16241d8819f0d2a08ec39082a5110a27240a48aed0df6276c015880d1a0601aa152cdd30b3e1c1c56f8bb70906099211dcdd3148a1a5444384eb0ad616241b784c50a861bbc654888b176e10fc03b87e11dfa359c0af8881009e01cc6b5899f110a1bfc29f419f8b8e15ac2e0835b0ed208bc2c4836307623bec3eb85431ba6226c0cf87210476217c12980fb116617ac46f82e9172d08ee2a18dd3148a23c40c2817b0ad600b41448033093e2f1c3bf87470549067e44d85c71ba615ac2c4836f1df613142a1823b0b3e2fbc3838adf176e120c0cf8a270eee190c4ec423b8b8e15ac6e988df1392052457680ed09762034150422f8b8e374c522856b07ae12e40ca822f1136036c11d8b1f000508be6e984b90a861a546d78845110e220440489dd0dfe2c7c24f84a5045e05221adc5c106b60e441d8c8a110f90e463eb85c70ad62b3c1c886270762150c58f85e107fe35640a443b19d8a036a1adc5c10fae171c2b58acf06b60e4631385430ec619341c843998ad6374c21f84a50326322a1adc5c70b8215ac56786270fae374c1ad8721148a190c2d98149176e142c1cac6d50d710d6e2e385c10ad62b3c31387d70a8619941ad83918292142c195435b8cca06a42e385c10ad62b3c1eb8dd30cb20cb42d983731f150cb66e98bb7087e12944e980770326009437f8ad905410cae0a482630d710bce44b8699127900860108e370071099e133888485b7340450d41018ad629ec101810085b3203406b428f86de03d43a64267910216f4445422190aa242c454809709a1083e147888080bb0e6411b402d8b8e017401684da83ef03d421f819b06b5064e1d08b8c831f063c07a402d87ae017401683c31ba612e434a85b9110a21140c9824b111e1bcc09e8047090612dc2528887111622c40fd888114b605240fb85470a96139427583b1111a11b43c487d70fc63ba431383c7041e375a0fdc6f30722144c44e84eb000a22320fbc79f0f361e244dd8d6f0fc6224c313820e808f374c25c8695108a2214125888f027a1bcc33287e503521abc32f8aed04ea22044c581490722222c02387571c1a02344cf850714561f6c3ee87a30e3e0cb419581f705b20b6c35a813d1626151c1fb840d093e1c5421840478de61da43eb832d06560bcc35d840f03f60b64023874f0441092e25989a48327374c01684b900ba1a5442283d7078622142dc8395112e099c00684b30292197c440898b0792222c21f81930a0237f42a7817308f62b0c62f872308ca) (ReplayFast.packedGroup 6 0x2214422888b116207ea00bc5c70b82374c2528001049e01942f48003008e0ec2000c0650b8201ac000801701aa1a544428dd305a602d443f8892816b1c1c6e982d3016903566e9885f11be251c169870711e232d448b80b58dea2edc2e3837506de19ca00bc00100ca06a401b85c100d600b41eb8017016a217c46f89470502060c06a8917012e32d412c88f10eb226245488529001a034c2e340d5849e03546e940b580021a544428017049e01942e0806b07ae374c05a80d5887e12943da85c70ada182c34385691d1610e4211847c816b1a5403588930d2a01940d48037049e170401680b50e121bfc06a80d311810356348868b069e24e4451893e816b374c46089b10b8d005e03285c100d600b46e98239002e1b5405a885f128e0a040c18a910f661d7412c808d012e245c5db85c71362128427940b58d2a1c8437786d90292003444740179d3600b42e08239002e2a443d9875d030601940d4803700d6374c762885f050209640468097122e12944cf850707be003406984a10935005e0358114800301ac00080b5022a00b400080b50b820c9405582391d3601941278825035200dc0c18a910f661d744c089ed05de0bb40a4800d01a61c845488a850f721ecc3a38183049e209410f8a7f069a19a41fc81e9081a005c06a818511e103563d9871f0c2e04dc42d40d3846e374a05ac06b0b82019412781a9064a02d205bc6fb132a10d420b8674816b374c2e382a104a217a43f889d30d2a1742000c1a90b820f5c00085c70ada307441040018b8e1704032824f104a01ac01683d71ba615b43058a690c4e000442f894712aa23c40c18a9100661dba000c3250352093c34a800080cb170403583d71ba612ec2e3822d00ca0a6414e80d5016a02dc4af872101a61a546508a231b9e15b43a6867106de1cb2069c5c11ba612ec016806b0b8e02dc4af8721045a019414c829d01aa3dd41d888df128e22cc069823901b6087c478834d06e617bc59940db8e4208e412f40d38b82019414c88b300d6251c14e88df016e374c01685c7097608b406a8f7507620f5c2b6860b14d2189c31e88f104be1c8205bc06b0b8200b42e38dd3097608b40328299053a035405a83b1016e0f5c0a483ff01a617a406d869511be251c4598639129e15b441087ff1a01036e0a48275112620044c5818307c62f7a06acdd3001a092c06940b59ba610fc2e08065053212ec016806b0b8e08b41d880b71eea02d414880db0d2a224c4008887111622c406a40db9ba610fc22088f1144e251c48b88b301ab12340c188c2816b374c34085c10b8e29a46e984550b8201ac2e3843f01ea019414e829904ea12ec11683d7016a1aa42f480d30212134c41b82e71d8a21e2069c8bb029102d66e984550d02171c351858880cb374c2e084bb00d6171c11683d70fe21ab401d814100ca02d422b8e9301a6042c08e855b02a102d66e9894d0bd212ec35686d50fe208b406d800d0ab601840a48e931176124c0ab808314862b945c683ab08462aac762830c80cb050403585c10b8e374c4a685e9097608b43e180b5010615c4032800d0292035477e88ba81ab17042e38dd309761f0c05a80830ae20f5c22c81f50b8200b403585c71ba625342f48239016a116434280651c7a084400681490fe2018425d87c3010615c404381410e421ab436a822d00760ec41eb858f0fd2068c0b88045081210a42ae80d500220b141868e2d0d2a144410f888480cb374c03585c10b8e12ec3e180b50106021c0a0894d0bd21ab411687f100760f5c386800501fe10fc22c8d5105ca01140848239081201945ab841900a21b4c0a8800f05ce34ac5028efb1d8a226c47888df129e251c48b82cb040d042657583ee81ff15c477e8a23137102d6016806b0b82171c6e984bb0f8605044a685e90e421ab436a822d0fe200ec1d883d71d26159c0698af708c611a408e83a90d0a03d422083750b0e02d40848145008a051c07f870d086e28140b3826b17ba1e3411c8ec511e2237c0c289470cc632320b3c2570d8a1b1c213414581a6047401f8bcf191e00342ae85570cb6109c46e866d180d042608e82e102120b94007816704d2073a0a0cdd30b8212ec356806b0b8e0f5c18a81451d260cfc0a0414580d617042e38dd309760f5c18a87c31ac21ab4384894d0bd21fc404380830ae20514022837501f21a7c0fac33315d63a7c5fc414580d617042e38dd309760f5c18a87c3010615c46b081490d5a1c244a685e90daa1fc41168171028a3bf45118907179e199c75441459ba610fc22c8bc90d3d05066e984bb045a1fc401d86ad129a3a4c0698af708c611a40a0814506760d0434280f506ea161c05a8045100a07d218acdd309761ab4384822d0fe200ec06d86810d0a03d4220843f08ae11540728e9301a6050419d80b504d629c42c740db9ba612ec18a810f08be036c0218acd0633020c2b7872c81b7140c022801f1eca036a18acdd3129a12ec74984650216015c2f342839156047c34c8282854f12444f242a59d160c7a148c3730fe2307c2f78c7508d203a4322423b90f6244c47788a5128508be340848e844f089c1b78aa4844f10fc55284931461081e0168a210f561cfc2ff82a68327060c0c4415f887e30e20abc56f013a12b2072c0430b19036e2b68a4880d7170403585d90b8d018e18780631409)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba40ca41b38be207ec05d800d0dd223c44aa80050b86251c2b582a706de162c03284a5122e2e3c0cac195066d01960b7856b0be21abc35481b3171e2b3c0e586c300ca266a153c8f112aa170c51f8946854b014c369429f82060042147c2e70d9d09ae34a82d084cb011c7ba42418a1e14240a48005042101564738055125108566f083a70846182a103c39d162d07c61b98ac50d0214c20e1c68108c507060e081f10385064607c8af709423a344b28eb280d703e40358af680430f340c8802083f70a7c4a641f58e2a180a0f4c43f094a03e440b850283c715b421f85d9141e1f0c1b7837f021e2fd427941cf8ada17c42c5858902de0a3a0b8cd7b095e197c01d81dd0115059e6e985ef096e0dcc00b83d50ab203e20abc36f01a315ac2f48a4501a105462b6862e828f2a145654145861e1b342128f25172a04ac0938da682730f046b7412986c2091a029c053009e0efa08ac4c90e7204e207fc5e904c902ee14d86f081371a4440f88d5123a1bcc09e8a50812b0a9c4f2848d109901ae26e84a080cf2ab45dc8b9080cb029c4cf402d87623bec333888117ca37ec44940018b8e0004016840280bf1ee43db8a851376265a016c0650b8201ac1eb8dd300ce15c42498241087e00b45758bcf0c163a7c3088d0102ba20842c7837508b21154022805f052a0b8404a827319d608540574095854a194c12b405f848204a2016cdd30b82019c249843f0882026c032806b005a017c0a28ec50b82374c1258067092610fc04d806500d600b409b85c10bd2374c1258bef005a01ac032809b00ce124c220843f00be1a544af86fb059a120c04a80b704223dd4443888b1126211404886270a120d1a02fc85f128e23c44a789170cc6248c24a8689029200340a3862700be2fbc52d85e90df602ea033c09b00ca1704035802d07ae374c07a80db022a0a540a880ff0ade019c0ab800d04961c840558e7f0ba62a7c6298f0709ea033a0abc137000a257c11c8ec5028f217c4a388f1122e289c69141379eea05240ab869510be251c478891719722d7469140678b82019408a80ff0ade019c1eb806b0136374c07a80db02a20a5c1d88295005a120c25986a70d4a3dd404a8149028e0d8c0ab869510be251c65c851e812b17046e984b31eea120c1d8809b00ca01ac0168005012a1a54443888b112621144588d231a1e189c05dc2cd016d025610885c11ba612cc7ba848301360194035802d1006217c4a3894f122e02ec09b83db07ba02540bf41478b2205d402181f11b961a7c11c80051d8a051a07fcdd301ea3bf41b780ff0d4e16220a8cdd30ada3bf43058b8d08460eaa08acdd300d61704032809b01b600b408a85f10cbe05142b6880d0b1105166e9865f09663dd40a2869f02a21a540abc887116223120a8cdd30cbe12cc241894711e2198c18041459ba6197c2598f7509062c7436a800514b61bfc1088239028a051e4a388f1122e289c55c41458d2a13ac2968884826f251c4788917144e230a08acdd300d61704032809b01b603d41eb8115096604dc2b78b8d06de1a1c1d58589084610842f486a115561b2c34f41378b82374c0358065022a12cc241809b01b603d41eb8ad91dfa33442b6808d19d6051422d84e104220ec47ba813709d602ea0a2c0651ba601ac2e0809b01b62b646688ea5011a03d477e856d022a119c272813682830b1c1048f3a826f17046e984b30906026c032806b005a0ec47ba81370d5602ec34a8887112622c468786fb118902ee04d806500d600b4401885f128e23c448b8663113600cc2388c7b0f161e3c3bd872f076e0e1c1a880ba826f374c2598f75090617a4350869f0e4220dc1828ec510be251c478859511bd04566e980f50d5e03fc56c8efd06f633443c9856681ff374c074c36f0cf5036e2528a6081ab0dbc24d40d395b202a4668409b800201942e0806b07ae374c25b809b116638dc01b85c713621fb41b985ef0daa0a541ea83d1002e10a41c9843f01f203fc24984e50ab223cc4988a01072e141c0f18cb91c91026e2e0800100d60f5c2e386951ba612dc4d887ed06e617bc440865f1c760f5400b843f01f2205c2ac840501a63dd404d8502802f0dcc1e883d5082a0eb424740018b82374c00085c7076217c400b84b701d21fb41b985a9183d005e00b87210b8e0194035802d07ae036c34a8893108a221c08a888b07162c3c3c5898901aa129a08ac0db0d2a01942e085c700020ec42f8801700d60f5c6e9843f094a126c1b780ff1d51036e2e085c700020ec42f880170e42093c032806b005a0f5c6e9885f128e226c13d80db087e129424d880906de128404680ff129e045471c8381087a382421182e70da6282208acdd30b82036c127806b00ca129424d84a10212380457b84e5015a0f5c2e38001076217c421f836f01fe253c00b8239011a202446f8bb70daa226c4a388030e4200b4283854f09de249c0f1879f124603941fc861b150a0f7407bcb2b01ed042624e84a081ff15b450782da81b723c4035894700ca217c2e38017005a0f5c48b8663161e1e2c4c48c3501ab191c51040b9880e3154091407d95ee03e403e80b90941005e00085c1002e2c7c1d84017849e01942e0806b005a374c00b85c7049617a447b8f75008e217c4a38003122e05f424184b7000a1bec33188f1144e322455f40478d2a) (ReplayFast.packedGroup 6 0x12f44d280ab1ba612c444d821709dd0026002800d001201cc2e380ed01ee037c01580650df61bfc4aa883f1ba630dc2608373002e0334117846481ef13941f984b7052103b606f85c700560024006800510722a5425586ff1ba610fc1b9848f17d207a429881bb0541037e2e3802b0012003406f80ed152a0a5c71d889b046e3af2076c0090b8e35ec039802b1ba612dc71b8037002d037e0048e350d3502de25b869a80e70024039802b0ff23cac06f80b71ba5037e2b9864d0b6218341048218816f002405b86fb148a34f2039c0b7001201cc6e9839b0df6003471c89b307a61b0c0a6803680e70024006800500e61b7c1f94073801a24c442f89170922001451380b70dfe280446f86fb12aa01cc01580090a8e20fc3cf818d1ba61d0c43e8037046e24f469e85cd02da15cc3268a33145902de0048a830d3501ce36a80658056002445386a8805700242f78bac8013002403285c68013037c03986fb016e002401589db01da317419a8b488013002403986fb128e1aac6c9829d01c3234445940b790fa037c006893111e2002448b848d000a289c0398053128e32f42e4878b131203842e88f251bc602da070c0730df608cc3544053801a190c0158053016d037e06f807280ff00cc38b400980e61bec004807f01c2189c324864b11ba1d2c3678bf106263bec07b85b90bee146207bc0730df60b52070c0730df62654366874b040a19dc06fc5e9175901fe37d85df0c8627d403e89950a6a14dc23a85b480fb1bec4ed400980e61bec004407380e601f4070807f0f6a3a6a03fc0e10dfe01cc03e893d00fe255447885cb001a24c442f849f000a08444018a27122e348c67488c30c4e18cc54c87870f1622d418287610ef63bec4598ac906ca000426580dd01be1902070c07f001a24c4478807310be127c0c2800501562804070807300fa374c03f859301e7129474d80f30ca6195446e8109093503ce74d800d000a064407984a5080e126a079cd2903d103864988a270272245a03fc94711e201cc03e807f1d36038427289471ba601cc03e893d12aa00340028573037219347c38e8d01f2289a03fc85f001a24c400282110dfe0a2c4a7864d00fe1e2c07940e1928e01cc03e80e11d3503ce68c86cd0d960c143a588b30876245a070c07300fa217c478800d00fe1e8449386ff04a901fe0dc887d0066255449e85cb001a24c424f81850e8a1dec1dc838119f605ec43e889b02da0a240d6407380e60a4c46f40739ba623c44aa8073128e170c0068931000a01fc11c80e1144e245c3318e3e81c301cc4a3807f047223c44aa85c3064a00344988e9b00ca05c443e825f116501fe039807f01c2027e079809f0af215ec04140f381e63a34084891481e7003400281e901f210043058e9f0ca61d2c46e80a1133d038603f84bb00e60c94006800500ca05c42b6889b1ae626641238245017b0dbc3e180e50e5901fe25d88f112aa01cc4a385c3001a24c437c8185000a084451389170cc6123409c8ce9027604d43c587890f761dec4c4879f159232a4274836309ca1184340807f00ca163c43e87e915ae217203fc947100624f4079862503e901ce4aa8dd300e612ec49e8615129e15cc3268e8d12e2183405e80f900fd02f63268573001a001420085030a82205c2db815d01e901fe2b9846108d203d4221808702ba074402285b707c20e9203ec95500ca21f4478800d1262001442f849f00fe237c500807d0bb201cc1f98a9280fb0a34006893111e2127c4aa85d5030a001410889470b2a106c27283f3122e01f407c873506c639a203fc89b0dfe003449888f110be127c032887d12aa17540c28005042201fc4a3841b122e1ed44a78dd3176e2744279829506c622cc5e38a1712f501fe75e807380ca21f447889550baa00340c2889b0bb215ac4988005042201cc48b85b3091a05ec2c4836300fe217c0198289178e1dd43bf87850e8e10ec53f88b30ebe237a03fc5d90ad601cc03285b30b120dbc03b8253175101ce44d85d90ad6019401d800d176e129421f87e10dfe1acc46f83810742322c77d82cb00e6065c0128ae903321964567407390fa23c44aa85d51262217c24f86e680cb374c03980d7000a08440328917001a289c49888f10be207ec42f849f0176280446f8cbd128e1e1c3c787890cc61d84397875d0f3e072c58e898f116619ac57d889b102a025c43b807f05ce07f405e86cd0c4e0d1c1d9800108220382039c00500ca245c0068a27126223c42f881fb10be127c05d88df06de01cc65e878f0f121d743cf81cb163a1aa44598afb08a62054147407380ca17c40fd856b0329019600685f103f602ec4e98bb7052e1bec039892709ca03e4035856b00c901ce478800d0be22edc37d818512aa274c44d829711661b5425280bb03f6280442f88df0f3e1e843d387330ef22a143dd871f0e4a231c0e7894f036608e430c81e700e6035c24d4073887e288c478800d176e1bec0c289d304ea24c424f800510060d8c00383b500fa251c1c280e501ed01962f881fb06de162c0b780f5054e129403284a100e61a1a153c00d126223c442f849f0176237c0028a27122e065465e878f0f121d743cf81cb163a22cc57d8a67051f0b9c14788c70d9a0bf441941cb801a24c400282110daa1bec3168954832b001448b80bb0be200340da8b8f12aa)) (q (ReplayFast.packedGroup 6 0x54025800302fa245c01588f1126212341ff808912ba023c2b580bd0c5a16240ab8954811f0024108895d0006245c00a88df1262012c42f889b0c6e231c34d817d005623c424683ff16ba251c65e87890fae3c540a8894e8097022402588b304a6374a040c56b1b1a281c4b083cd10822b62025c089009621f40fd8dd2809700540d4824f0112000c01580090096251c2b582430e1a28fc047805f80ee22ba025c01511be09f40d4800912ba0bc412780030056164c05388790eb6189c2b68bcb10410056001802b0012012c4a380150112029c5f78b1f0e0e22cc43e86ab053a0d2a00ac04b128e00244ae8003002a085c015855f10fa017c2f48081120a2af462d863511650206025800900be17a4294802b11e2251c2af887d0b921c240018663002a257410b89171e321e2c3c489890fae1b042ce82e702f6060c4598295170609c442f889b00660204144808d0915017e2af887d0e12012c4a3800300562e4c4db834b1165012e0018917005623c42ec856b016e22cc066887d00be27545c98905113616cc13c885f1cba012a02fc0cd10fa02dc459856b0bb200541088003122e00ac498805f0fee167c2d9827910be05ec414405f8006245c01588f112621234066887d016e22cc2ec8009002a08444ae895504c6175405e805f01f6217c21d80970f16002c3bd862708263a0a066c0b7116615ac2ec8009002a08444ae8003122e00ac4788b1f1012157c4aa8263090624c405e805f01f6217c44d843b04f6025c3c7800b0eba189c0f08258817b1e7c3cd878913762ce444c8d08816f176414a89b70e121764357823300561764357856b00060b6426140158006245c01588f1001225746e9844100e624c404480fb0072217c05b89470ad600540c280bd019a21f40688ae5151903464aa85d5091a253c44f8a78819b0a54039804d1c2208a205ec8b3002a02dc4a38dd300e6022407d885f0012098c0018917005623c4498848d0552226a00ac0b7128e15ac6e98073011203ec42f8003122e00ac498800916ba25745f783031166226c2d98275012e05ec439825907021d5c4ec850d0fae189c00a892f0d8102de6e98073011203ec001802b0012029c5f78b1f01c1029e28d89548113000c01580090bd217644aa851b128d01ce71e89d4809705ec04b8f528007012c044800300e62b7a001c89b1d7a012c04480a7120617a42b58a41094a000c35983a101a1029e02580890056029c2f489bf126200244ae84af01923c4c56f88b304ea237c0568211031205ec0e4820a815b03240b284af15be17a42b58a41007626fc22385170d66267435f862906ed0226053887d009617a44df8931005623c4004895d128e172404484af1e26358c44d82750532237c45986390326253c491856d0402374c23b8517039a2372044c04b0bd202243838bb70d35022602585e9005602246e9822713a5029e02585e91eb62c7c04482970ca102260018073894a1a6a02fc931120a0fcc2c08a8e8097374c01584a50096017c4ea8abd018e1c2427985d90286160c2508439015a290a02fc00904c6255401588f1094a012c404887d0baa10fc4ae805f13a62edc07d8295067a0ce40398687011200d406a8246811324c442f849f1166274c13a800904c6255443e85d5087e12944ae8efb10ea1f8435983811d06019e3ba89bb12ea019a039c6830ade15c42b6856b1d22135403882c080bf1294015805f0ade15c47488ea50acd017e2ec800904c6012c21f84a512aa00ac02f807301120dbc1ba8057042a169a044c5d912aa012c004826300be01cc2528809087e257407c88170b1e0dfc0f686d7120d01ce01588f1094a202443e85d5087e00244ae84d5052a3bf4249801f0179017e21f86870bb20024131893112aa00ac47884a50096202443e85d515ca091c1b7849b053a017c5d9801f0b01017e21f8687048e0dbc2ec84a50a7a078a025c43f094a255401588f10012257446f80ab009624c438686a90efa16e42f889470a5221f440d885d118e1edc02f89bb129e13e42b68a0f00ae14f2025c009009617642f8873d0096176401580c701b610fc249404b887e029c24980a712aa02ac01580c700e6274c05b899f015a014408e80890ac2012c6fe40b7976e274c01c85510a42149403588dd1eee080c1508e470315029e4aa80ab0056031c0398bb7094a029c2a88af70f8601bc52140a792aa02ac01580c700e6267c0538a390151029e71c899f011a2554055802b018e01cc4e9827511be1294004895d1166282405b8791014e1f147bb80cd0fae1d5c7ab889a819b330c77886ba816f00244ae852915661aea039c9d3005623c4004895d0ada15ac113894f128e01ac50485c30a9e264c753402b801217bc015883909560194039870d1ba610fc1b9848f08ca15542b785711d4a267a039cdd3001200ac25580650bde26fc0398d7b14022a5471d893110721b544ae8a45087e0dcc5f48c4709262f4c2728cb911e610a411e4073805617bc00484ab00ca000c6e9843f06e61c9a015c02b0ad61b82015c02b00e60a543f88dd280e700ac2f7807319ee12f471d81670d5101ce4538009005617bc3fe8e3b1136005c75e402b801200ac2608f2b1e8e1cf40f88dd28057002401580b700cb17bc03283fd11a501963848cf2805722cc48b885f012e00244ae88df02fa) (ReplayFast.packedGroup 6 0x1f649a87df126d01de1348ceb03821dc203ac5f10bee3a6a031cdab052e0044001823f1ba6110434380ef16aa255c1368f3b01e20d743e9814319d5004611f8075061e018c14b8dab1e8609b403b8f3b002200fc081817880ef000c03a8077061e08fc031829704da374c7a180f516aa38dc006882f039e023c038809d1d4a281404d807d08c5026e0888503080e119403ec48302c614cc1a78eef013622f2031cdd300fa03d4031807500ee003407280af061e08fc6368a05020a00441398209034225f40ef407d80c601d403e830f00ee003407280a9028202bc50280b3020a003a057c11105c902a6593857b03b62682031c075061e01dc05480f71ba601d411f80a9105e0c3c03b800d01ea290c060897d143a141409c8af708ce12dc1838d3303422d4403140a980ea0c3c0068dd3047e02bc52180eb018a02a41ab80f8818b03d407e807119d60d5c06240fd858e31c479d81bd054903ae03a8dd3047e290c07a830f00ee003413682990a0a04e457b84670d4a0d5c16b86cd01d620ca057c07500fa0c3c11f8141015e09cc07e8b2f1b4e040c059800e815f01d403e830f00ee374c11f81511ae20a64282812b15ee02ba095ccd50256392a0a8c15d030a2cba0a0c075001a000c1878dd3047e28442bb819b1d2a35cc6b88e1b0796062416b81590d4620b203ac0750005030607a84bb0dc900864c2802080eb01d414a8bd90332022443480c1052a27a443482f91ba608fc0a88a430ade01c40a0415182ba2cbc1638e9705be003a060cdd3047e15b452181db02e9023e21f823f105e303c054407597b2374c0a8808f0332374c03a84450e1a2c746c4814904223c3c28584eb0e1a2e143f387010fb61e8c0c880c1129506460a487e704223c44787850b0e021f5c542870d170a29b41c08191087e129423e808d036506460a487e704223c44787850b0e021f5c5428a6d0a72185c0c84075811e06646e9819d00ea30fa0cec5e906e61fc425b8e3b002e2f4c21981e880eb0524108850b0bd2023c3f381991ba601d414b89d3033901d66e985e904a606640d287030942023403a81b38fae01fe3998695110a218c4228887093e01fa03ac1490422142c04787e703321a5403a41a583320524108850b011e1f9c0cec6951ba617a4129889300ea26bc29141378d2a04dc1d88285105506666e9823f17b229142ec856b03ee287476281570b11023e6e98abd09661a545ec89a502a23aa203ec30f00fa023a02cc8cd10da240447c88e30b2a213a00dc5e300f2016200cc019003609320cac461150e119a0c8c3811d9638e448941558afa290a09dc4a3185d038e31186250276038c21582ab02aa1c3a093cb27131a049c081800e831b1094745853e831717cc1ec4189847e18ac0c2c29f058d04b6109812d084a23720bec2fb0f0105de349800282eb18443068e8b083e35fa0b7c0ef03aa091c07882c71902076446e416d8fe212dc03282a0800f001c226824682cf17dc0fd41658d2a000a0a6c1bb02ea29520a2c5710d061fa40ba871101c9050e6e98bd909760a6400f41398a0a118c23284070a0604144c34031847e03bc2208c0f0c7e0f1c41780311c2104d61ba836f06e610fc002856d0d0e08541a4411d8fe226c471d816681ef076c5938b510f1903b624c8a0e81c317c42b6886481bf12cc27a8a9f088208943e18a2301e1036e25f8b7881ab3dbc15740d18e0a24b2025c56b0bb2275c0258709136d029637d854d014a22e2066cd9d0e9627ac36640b79a1a1d2a055c6570cb2393c12b88dd142239342258ce511921202053c257034a0e8c22585750901023e37d814505ad01e61e680c9079d01d611f86bd0d720b9c3138dd70a923cd42b68a1d0c1a259403c81d900ea369a044c70717a101de45a86ff052a0b5c43489e9084a368a025c55f0bb20672018c1d301e2183c01e83ed11b900ae51b8b90802b12dc58c400982c205dc0d040038b8e00244ae802b0006245c00a88df0062012c2ec856b1ba6092c2598955139a09d4044821d097216cc2c488b302f60dbc15a80771246359c1be4089809600c46e984b3139a005412580ab12aa15ac2ec88df0006245c01588f10012257442f8495011221f42ee876b0fb2023c0fb889b0b66308c13088c70d92287410882391a11023e02580311ba6005404484b305422732044c04b0062374c2b585d910c9012e6e98009002a012c504802b0006251c331803111e202244ae404b8056000c4a3866300620054004895d11e2012c1e28dd30113092c4aa80ab0f5d012e4a38031002a000c48b802b11e200244ae80890422012c2418487134a24144aa80ab0f8205443cb404b80060024018808912ba085c00a804b050e092c6e940899ba62a7c2ed844106de0f1c24980ce809708fc0158003128e198c018800912ba245c478804b0fae2ca44a78a1d08da1e2c4c48089043a16e42f48529144102266e98031000600ac004824b0882174a025c9470006245c0158ae311e100c600a8003122e00ac478800912ba24c45ae83ff091a012c0be869b0112110404789470cc600c411f8a1d129e32e42398f15052e1f5c43e85c918a100c60018009002a012c42f83ff16ba237c018895c811f022400a804b0012000c0be885f07fe2d7446f895d0ad61b24018cefb078a30843ee871f0061022600482110d36))) (q (q (ReplayFast.packedGroup 6 0x9ac31383d71a0e132c23487950ec212dc54287d50d723b0c36d863b1e6a0152022c011006a03d44c68441164e040c007811b007a049c25985630e1203da01ac049008a00444178579057a18441aa80351a16300a01ac045105e0af42bc861106aa0f9460780a1006a140c0ca4035808a20bc15e85790c220d542598465006a356a022c0110052030c4178c0f00ee02bc022846508ce12cc25d80a8808b0db404d8044815312dc24180a10422000c020826b001215e4058882f0052189c00884e508b6140c072872d07ca3a7c094838108460eac326863b029202a476181310d721f5c3ed87890f462ce42a3890a815f303c00880290186028403b85791ab612ec01a80af03a601141b680d0815f15e4161861113420d5423040a1815e25e201ac041054612ec0048403014200d47ac8277016500d6006814918b6000c25d800908061a5401a8345016733bc1168dd8806b000c54d8721006a2042050cc5b010f054c0014077802200a40618579181e01040048077021a043c0438107058605bc05881d90c0e1cec05040a9800609ac3138403029214e4097863f11ba3b0c32786b910b2387411a87ca8143004401480c3105e01040948817084612cc25b83ab11ba19340674077802200a4061807706aa181c685846680ef004401480c3008201dc25b80a112e2194c1d58b8d0b8d02860208009002200a4061857900ee12ec05884b30906303c30880af042220bc1588e9f0c4e100c0a48539124a02840898467000604c41b780a9027e287c1ff87d7018a1f6a054c003029212ec25984830c4e18fc7618e1d001702cc00540a188b6042c094812f0846237203bc0ed0b8d01060148011001210fc60780770082039c0614041887e129440b803f008215e41b4836f06aa0d4c0918e9f08fa11e423b8087096a280c05084250a7d01de21f8c0f0052004403b8045006202a406080c3848e18143a640c1887e303c03b8045006202a40148627105e15e41b683e501f204a4103872d1d3e37e46ad8dfd07020e4c1d088dd0142267c28387ad02921c6c0c686b91eb61f5c2df8a850b2e3bba054c06d105e15e41f28edc80ef10fc60784a50022074c03b846115ee02a404dc683048e0d543384077802210fc25280c103a6010c004807718e21a0c123867112f20dac1ac850308fa11e422480c30aa21ab203bc011087e129406082dd03a6010c6078009056620bc50e809b00ed03060e982bf05861a0c123867112f20d6440740298052030412386830a92074c4b280d18e5a171a067c539025d03163ab87a313ee0882060c54901ea287403a40b3812e1332057c1d903a603bc48c8e1111ba1074640844f057a3522014c0110a9200a404d86831e52091a04dc82f01e20b1a014c0110a9200a404d80a9905e01b4163409b813600a4008854901ea1a0c123861306aa118425d8d5b180a045a04dc029002202a42a481f90c1a3884341857900da13da014c09b005202a6200860e8053004404d8d0b005238840fc409b8a9203d42318467096e1d0411540298c1a152407a80090af215b4014807780ee140a014c1c308ce12dc115401180220ae401480f5143a171a014c011057220bc15d8c0f0af611041f88124802300440148c0f03b60c8c3c687f502fa2d42031c885110e2174431403d83b609ba014c011001203d401e8063105e15e415b80a9094a0c74014861306aa0d641f580f9102e119471c847d041a026c29f85510b4102a6031882f056e15e4308800300c620bc01e801105ce0d541f5809b029202a429384e5015e1b740a940af87ae084434a888b0a2a1ca466e40a98012000c20184b3013b12ec132409b86260c4446e408f8912000a03ec88b0f9e221a03bc00301ea12cc34a8dd901a216940608c4f0f51018e07a8049941e171a01ec03d02fa20bc2bc83eb056e184201ec0f5141e01d2018c4a50dd500a648a8cc8802311046078011088205f437183ed09f638442718e2103a604b416286831695004607780050012332422080031266283c5ec4009847e374c0088005088203bc0a48009105e0f1c6088a1d09ea13ec708803101e2000c01481d31d861c346dc868b18e200f41628b8505ce23741648c2d13c637645cf8e1c8013171c00880050006374c06f823f08821a1c2b580630092002414c8227026d01260048e3b05320a54008823f1ba6110434384b706e200fc3e885c70ae215ac61785ef01e2141400b830b019500260318011047e374c2208687000a012425b87fb0d5e0dc40218e3d13de0be44348e2100110126031823f0022374c220868700ee12944e9805701f2119440b804906ba168c6a0842101a62f9c6b640499ba6004407787d31c720c2c02440779ba6004411f84410d0e154c03185c70ae215ac2b784ad003e3a9403b86ab00fa116c067407d802208fc6e984410d0e15c42b780f100c6001423384fb09fa208c3868afd0346051203bc56b000a000c2a9826b029216e42f484d31d861c0411187d70c2e2a1411d407597b2000a031c011000600140a48dd301de08fc71b82971ec6018c17382f900ea094c35789d30d5600e424184b304d61b5438680771c8217b43cd808f09ca384428e8231055a071430e817300fa23a2047c0631ba638dc14b801100ea274c11f80ef1ec6094c01c807708821a1c53b816100063204078856f17b1) (ReplayFast.packedGroup 6 0x1da43b387570ec229945dc84c680e302dc05580a70da5014e2ef805280db18840014061804612940c3405f984618c45ce886680b7000c0118c3e80b3008c028805582ca223a028c0311c5220ac0288165108901460028211027a000c24686f314bd0116043846b11060024201800f007a059444b403d800a0844441803b004600f40ee800302ca218c4478887108a13ac2e7403d800a003c011808b007901061678002806305944494029800e137c6e9400f80063bdc01180871eea171c0018dd3094a257c0a485e9176e1b544e98275000e3bec01182eb0052094c201800f0d2a0ec46f98be08053000c45080031ba6171c38184a1011a12944af8149103a001c77d8bfb00fe1da2011c003004601140a940239ba6008c0148003011e1a540708eaa805312cc001803100ea021c01486950e42228430b88950ada01042208c5309ea20c43e1868702b601ba020c21f001a052423580071df6000c16782eb042233743ee871f065209d44e68a9680531c8400180310d2a222c06384d70006185c0148894806301d4001800d0292291434a811d023d00a601185c7018e15b40038efb001a052400186951da6218c4438885099a225c0f98033043e0bac19487690eca1d0c4dd8a7f10ce05ec3138acf17c9008e1258074801f003c13a8ef913a5003e00181490d2a003c2e38863110a223c79a8193094204241b787830421003e0018695049e0942004c24f0012003c014886f0062069c01140318012093c007802910de00c405d8e1c80630024127800f005221bc0028007006215b42f88a1b0b123404683841d0ac900c6127800f069e00a63da84a5008200a403580510062117c24d4051894a04d438140298972027a007c029001d013625289d1176e325c02485f10172126a024c4a5087e118c07c871d00d500a601480479d8a000a014c4a506bd003e004800d121621bc0078b1f02ce011c001400f922200a44894009801a0024283804900a21bfc0078183094a267c71c8bb7142602341c085b904b201343ac823917f9014602480090a0e060c0d4800d049e001c77d800f094a267c71c8003011a0e0402682391e2216743d9875d1a6d01360c181a90df6257c50985bf0b35012600485070352003412783090082003e1358002801306a4006824f000e003c00480230082242c46789130df20cba020c007087e1294020856d026a35cc232858f02b609240374041804617ec4e9809f0541008e0068007145e1bec31e80cd0149002600785fd030606a40038efb000a0844006824f064a1bfc6b087b500062144472853b121614ac14080330012008c332863d1c8a1b3479082e708162c443ac8745131206bc0d681e500b607fc2cc40238066242c24f881912262eec217879f0e861de40d68bc71c3a05a439b400f8006389c2528bd912be3b12004c13301260bd406e82590eae0462003c0030d2a01044428049009a000c349800d0292008c003800f0012100c008888b112a224c44484b313aa37ac2dc886303061c6428385150422314c60289c08093013400681490006001c00480230daa1b6402480111126225c67a8b1f1181013602680030d26001c00480230806012458f87071126222443182d3170221fa026c041110a013400186930046001c0078dd911121114346404d8046001c00786ff05fe20da024c8850083059402080450436000a022c00d00061b740a44041808215fc2e3404180062f64022800300460c940208149001a374c0048403013a257a022c0450e41005e25b85ef002d0116001800f1cfd0106001800908060bc419280410fae1d5c6e98695001e2f64004840305e20c94011800711263aa4125888f04ce12e445f886280831a4c35b80070012008c00788530d7623fc4f885ab049609aa011c00300462f6201ec3e900060fcc349805911f9008e6e9843f094a008c009856f06de1f0c40b80410b1217bc2f48061007a010e2328043063100f625c8007001e000c28180050292007c14e803c80831294011843f01d1008e21f8a23004500fe252843f08fd00f600380090be9008e01e8247094a10fc00780411d4a118c011803f0222259a011c43f00823a9401184a508ca2ba41238009008a0dec25289d3054227543004045894a003c2f880030c021a544df8ea880470104574843f1d4a04ec01c84a508c6119401e8247000e003c0048023003e07bc0658a43176e3afc19c82050b0a06fc1504041807a091c252843f000e003c004899f08fa01ec210808501060e9c4d887f106e617bc2aa8041000a0dc40c5816c80832fa4072814d0a0500f6252843f000e00f403680710276296201ec43f1445001e00380750ad6374c2ec8009148a035c1b7802f048e35ca01ac7e1063a3dca017c56b00bd002e4fc87f2800f17946e98985001e00d44ea89df05362c7c68b86d513a61fec5f681490072063c03a856b005e0134005837d000e1362005c00f000608e41088e33090600240058402806b374c01e843f000600d45ec4031894a10fc018846506f20d4c091403d9ba6179401e879d00e900f66e989850012100c1328002806b17944238dd28053185c00140118e12036a007cdd3008a004401a80f5131a11045938103001e014406c803d024e084402080290c4e000c13580f70612052457583d70092132c6b6876117021f541ca40498292)) (q (ReplayFast.packedGroup 6 0x12dc00089ff08060b4c6b086ff13622a0c57082750f6a0b8c11c843f0d5216e454881830f661d7412c808d13520e4c1de881708ca35b40378154802b005400786df096e0004169846b00320a6c14e8037002e006c00681628037000416984b700320a54003829d05363bec0a4800304ba1b646cf401980021fb435687090d15005600a800f000212dc14a87ed0b8d005600a80030d2a221c0008f470b8d005600a8019006e11ac36f80170b8d00662018015000e3bec120800110d6014c42687ef012e0a0400c821119b622b43c3878f02921d843ae86ff0992260c12c8c6905ce0bd40c188eb19da23b400184eb098e187c42b4019800e3bec002814900061b6c015401580020a6c00a800f82ca221a000c001010d002e004890e8003059400c800f080600047858021004a2242000c00f08060004445802305a2002c44b8ad1000e3bec174801900b6006c448802702923bac1338a8b0fae12e4795817b0f1222245d187a508da218444940278002222c00c800f00b600143048025897205dc4444021801e100c000888b00460b44005889715a200640d4805b000e3c2c7958887085e172c246802102923bac2dd87d70fb6224c3bc87a3130a152c444836703d5008600c8f2b110e0004010401b8002222c0078403000e3bec174801900b6006c0a480050c123cac44380218d2e22244c280391125006e00784030002222c01182d10016225c56887e5000e3bec174801900b6099c7748a8b00563cac3eb87d50fb6026444387890e7e1e8c21785bb18fa12341c1854b1126261444484e701c500666e98001001e006400d8a450bb215ac00ec58906de00ba00dc00b011d0066441800b000e003c01185930e16000a000cdd3010e0004235800f0806002c011801b0b26002400c870d009900660038efb001e100c00d800108d6164c004814900460ffc174843f094a002c7ac811f0052271c16587510e7e1c8400c84f112b600743eb87af0eae0e241c28068803705942e388930bb2006c0078251000200ec252843f0ad61f8435983a1006a1df4005802300061c340128197009e080c57481d71d51006e00088870016225c0078403000e3bec174805b00460eec4d68003108a00141088ed309d609fa000c0071df6006c0028211001e100c02d8dd3000200842168003103a263c27581c700ea36b2010cdd3001e002c011802113a60a8402e85c6804317bc2e3401b801e002c0a4801b0042178c2f78bd905060bca010c0231ba6002c3868bb68037374c00580230bf226b2007c451001e002c02d8023000e3bec010803d004e222437b88cd11fa0b2c06480790036213c24b8bb110da238c0db87690e861de457c856b0361009e007802700e200844414027807a00840188023001e129400580030e1a1df440940218082009c0108593008a05944444045801e0ebc48180450016129432f80f2808b0a5c05184af12c606041f386ac8083009c14b800f00c2374a013c00f00420ebc481800b00b6008c0038efb0076009c0a483ff1ba6077401e8631010e0bac0238ac1173a24ea01ec00b0e41009e01083af0b26003c0058087007a011448040219ba6171c005800f094a008c32f8171006e08dc415400f9ba6002c02d8023001e38dc010802702ca2214445889705a2221c24685c3085e00e40a48be5028e0c9a01cc00b1116008c1688ad1000a084403b8002804f003c01880219c6e261401c8297001617940808020801f003c0138b850daa010400282111106016c00184eb004609ac00587210b8e1a546bd807c8083009c5c2800b00461c32013c087006e003c0058023000e3bec0b28ad1004e05242e382eb002e2a5a013c05100b605944228491027a002c44b8863001e224c2e2802315a21f9412084d7006e001c77d80050422016408a8017112201043b4876d0e861e2454287a3071e06ac673846f07f60e34048802702fe05aa020c21f00b6001c77d80410fd5014601b800f0016001c77d890f1116233c437891300be052402c80171c55003e00785c70bb215ac090400f801e002c0118a72801f002c0078a45011d003e005800f0bb2023a007c1f700a2003a029c48d00f501462b9864d12fa16bc06a8826808f218c4438845112e096c031400f808e002e00186931662003c02886fb0bbe38d45db800b14b6014a005c003001e177c02886fb176e38d400581b517b1014600785df0006001c77d805b004605241ff80510b8e374c00086950762291444282eb00fe100c128827d097628fc1b780bf010210fc05689c702be08443b084e50a16131a040ca45005d01fe6e985c7001e177c0ab8a3e80a3000c3498b31001e177c028808100410146007898500460ffc0a480070006020c02d400f800e000c02d80231ba601440a483ff001e059c03f80838806263c04184df0d2a36ba041c19f00b501fe01183ff0292001c0018efb00b6133c71b84a50d2a2214449888711160bac514400f9df2008c02881491ba6000c02d85c70d2a0ec4449807f0a0e142c1358c31133e0844252800f183e123c09d837309fa14c462f407f910a008c1ff814900b6001c77d8eeb128a1f5c4228757129a2c2c40040519ba6000c01180071df6001471a86fb06be120c25284bb00a2349c0b2820e80a30fd402d8087170a014203dc491109901de02d84eb0f9e1c8203ac0071df6) (ReplayFast.packedGroup 5 0x2e08dd300062f64002800f075e00040038efb0bb215ac02580fb00121b5438386ff0006052400589cf094a10fc4d687e104ea0a5439086b308060e0434a8f75099a218c0f9842f093e00cc03383b880170004002800f075e012c7ba80031c4e001400085d90ad6003c1d7804b01f6002436a80030dfe05240058403052a273424187070d2a1c8430b842f112a004c10880bd0a89002e1358005001e001c77d8aad0fae1d5c3c486951116223c422848d062e2db2004c001000a176400783af0ad627745db89b70039001600783af000200246e98003000a1c1c58f8b810016171c12585e90d52120c34a80fe8017374c000870714e900160048007001a004400280550016052c19085c6802300440044005801200140018149001e01540b2888b1126175c44b40138882001c41881ed0dad0036004800d0023374c0398000801b01540048003000a003c1d785430d1e00246e9800f075e0004252800b1d36007c02b829d0935002e00480050292000400186db0a86374c00380fb13a626b414a88748013374c0018ef7001200342a18011029200046b08003001600540098403163e003c1d786950f99005600686ef0909002e108800d000613ac004854304d6003c00080110292358400580131dee12143e78e26802700043af8a5b029d002e00881490012003c1d78403001600242018211001a000c275854304d6000400881491ac2003c1d780950f121a543cf8883195221fc2428b1f10c50046004800d001e001c77d801108060bdc00186950db6222c51488928023000414a80090006004404485c6802300340078ef7090a175c713400980063bdc108800d00021294008800309d626d436a8ea100120524285800f0026207446b87208027000425280031d4210fc2a1800f075e028c4e58713073e00fc6a9818d03d2004c1ae80431b2100460068543001205242528001000e004407d8b810e36000c2dc87070d2a37ac0164011800e00340048149094a003c1d780011df6126c03584a10212101c70b83791012000c36d80b504b90026252846b001e0ebc00086ff1ac21ed44ff8bb70936100c03580b90012257c4a08d870005003600880551ba6000c006814909520004384800f075e001c77d89d117022edc55e80490536126c27f80b906de19cc41a875280231144108800f075e00040038efb00aa00340a481651116222444980110a2a2af42598845080637ac24a82f7115a0cc2007cdd3002a003c00b84b7000201942e3401780020b4c37f89b1002e244c036890c802f000437f89b105a63c1425b80010dfe1ac44d887b5189a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1836905 : (runProg 6 (evenMask 217) (s1836905,get4 s1836905 0) p1836905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  intro h54 h58 h59 h90 h123 h125 h126
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1836905 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3934,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z437,(R Z4048 u90 90),Z437,Z437⟩,Z1383,(R Z2222 u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z664 70),Z4119,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1565,Z2368,Z3299⟩,⟨Z905,Z1746,(R u54 Z2560 54),Z3683⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3966,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1186,(R u71 Z2002 71),(R u54 Z2764 54)⟩,⟨⟨Z507,Z4064,Z507,Z507⟩,(R Z1422 u90 90),Z2242,Z3095⟩,⟨⟨(R u71 Z721 71),Z4135,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1585,Z2413,Z3341⟩,⟨Z947,Z1786,Z2621,Z3761⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4012 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1257 121),(R u121 Z2096 121),Z2836⟩,⟨⟨Z554,Z4084,Z554,Z554⟩,(R Z1477 u125 125),Z2269,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z771,Z4153,Z771,Z771⟩,Z1633,Z2433,Z3508⟩,⟨Z1001,Z1833,Z2652,Z3854⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4031,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1350,(R Z2164 u122 122),Z2856⟩,⟨⟨(R Z601 u5 5),Z4101,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1529 u90 90) u126 126),(R Z2327 u125 125),Z3270⟩,⟨(R u65 Z834 65),Z1687,Z2483,Z3591⟩,⟨(R Z1054 u69 69),Z1881,Z2680,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1148 71),(R Z1952 u118 118),Z2745⟩,⟨⟨(R Z468 u90 90),(R Z4052 u90 90),(R Z468 u90 90),(R Z468 u90 90)⟩,Z1389,Z2226,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u70 Z673 70),Z4123,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1570,Z2383,Z3309⟩,⟨Z916,Z1752,(R (R Z2588 u118 118) u122 122),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,Z2011,Z2807⟩,⟨⟨Z516,Z4069,Z516,Z516⟩,(R (R Z1451 u25 25) u61 61),Z2255,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4141,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1609,Z2418,Z3375⟩,⟨Z951,Z1796,Z2627,Z3784⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4018,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1263 u90 90),(R u121 Z2104 121),Z2840⟩,⟨⟨Z561,Z4089,Z561,Z561⟩,Z1481,(R (R Z2299 u41 41) u61 61),Z3257⟩,⟨⟨Z781,Z4157,Z781,Z781⟩,Z1637,Z2459,Z3517⟩,⟨Z1013,Z1841,Z2657,Z3862⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4035,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1365,(R Z2169 u122 122),Z2884⟩,⟨⟨Z616,Z4106,Z616,Z616⟩,Z1535,Z2331,Z3275⟩,⟨Z845,Z1721,Z2487,Z3616⟩,⟨(R u54 (R u6 Z1076 6) 54),Z1889,Z2684,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3948 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),Z1979,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z478,(R Z4056 u90 90),Z478,Z478⟩,Z1406,Z2230,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z679 70),Z4127,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1575,Z2392,Z3318⟩,⟨Z929,Z1772,(R (R Z2593 u118 118) u122 122),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3979,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1202,Z2034,Z2811⟩,⟨⟨Z524,Z4073,Z524,Z524⟩,Z1459,Z2260,(R Z3104 u122 122)⟩,⟨⟨Z739,(R Z4145 u126 126),Z739,Z739⟩,Z1614,Z2422,Z3432⟩,⟨Z977,Z1805,(R Z2642 u123 123),Z3791⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4022,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1339,Z2117,Z2845⟩,⟨⟨Z575,Z4093,Z575,Z575⟩,Z1488,Z2306,(R Z3262 u123 123)⟩,⟨⟨Z789,Z4161,Z789,Z789⟩,(R u1 Z1647 1),Z2464,Z3564⟩,⟨Z1037,Z1849,Z2664,Z3880⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4039,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1373 u123 123),(R (R Z2194 u41 41) u59 59),Z2903⟩,⟨⟨Z625,(R Z4111 u126 126),Z625,Z625⟩,Z1541,Z2340,Z3279⟩,⟨Z878,Z1730,(R u121 Z2523 121),Z3620⟩,⟨(R u70 Z1095 70),(R Z1900 u69 69),Z2688,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3956,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1172,(R u71 Z1994 71),(R u54 Z2756 54)⟩,⟨⟨Z490,(R Z4060 u90 90),Z490,Z490⟩,Z1411,Z2235,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z709,Z4131,Z709,Z709⟩,Z1581,Z2409,Z3333⟩,⟨Z937,Z1778,(R (R Z2616 u49 49) u59 59),Z3756⟩⟩,⟨⟨⟨Z189,Z3986,Z189,Z189⟩,Z1212,Z2061,Z2817⟩,⟨⟨Z550,Z4078,Z550,Z550⟩,Z1466,Z2264,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z752,Z4149,Z752,Z752⟩,Z1620,Z2429,Z3439⟩,⟨Z987,Z1824,Z2647,Z3828⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4026,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1346 u25 25) u59 59),Z2152,Z2850⟩,⟨⟨Z580,Z4097,Z580,Z580⟩,Z1496,(R Z2323 u125 125),Z3266⟩,⟨⟨(R u65 Z824 65),(R Z4165 u126 126),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),Z2475,Z3577⟩,⟨Z1045,Z1860,Z2675,Z3884⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4043,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1377,(R Z2217 u123 123),(R Z2908 u118 118)⟩,⟨⟨(R u6 Z642 6),Z4115,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1561,Z2359,Z3284⟩,⟨(R Z896 u90 90),Z1742,(R u121 Z2531 121),Z3654⟩,⟨(R u7 Z1118 7),(R u54 (R u6 Z1915 6) 54),Z2693,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3935 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2738⟩,⟨⟨Z451,(R Z4049 u90 90),Z451,Z451⟩,Z1386,Z2223,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z667 70),Z4120,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1566,(R Z2379 u126 126),Z3300⟩,⟨Z907,Z1748,Z2570,Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3968,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1187,(R u71 Z2003 71),(R u54 Z2765 54)⟩,⟨⟨Z510,Z4065,Z510,Z510⟩,(R Z1427 u90 90),Z2251,Z3096⟩,⟨⟨(R u71 Z723 71),(R Z4138 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1586,Z2414,Z3353⟩,⟨Z948,Z1789,Z2623,Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4015,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1258 121),(R u121 Z2098 121),Z2837⟩,⟨⟨Z556,Z4085,Z556,Z556⟩,(R Z1478 u125 125),Z2271,Z3245⟩,⟨⟨Z775,Z4154,Z775,Z775⟩,Z1634,Z2435,Z3510⟩,⟨Z1002,Z1836,Z2653,Z3858⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4032 u90 90),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1353,(R Z2166 u122 122),Z2857⟩,⟨⟨(R Z602 u5 5),Z4102,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1530 u90 90) u126 126),(R Z2328 u125 125),Z3272⟩,⟨(R u65 Z835 65),Z1693,Z2484,Z3613⟩,⟨(R Z1056 u69 69),Z1883,Z2681,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1150 71),Z1958,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R Z472 u90 90),(R Z4053 u90 90),(R Z472 u90 90),(R Z472 u90 90)⟩,Z1390,Z2227,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u70 Z674 70),Z4124,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1571,Z2385,(R Z3311 u126 126)⟩,⟨Z925,Z1754,(R (R Z2589 u118 118) u122 122),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3975 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1196,Z2016,Z2808⟩,⟨⟨Z519,Z4070,Z519,Z519⟩,(R (R Z1454 u25 25) u61 61),Z2257,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z4142,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1610,Z2419,Z3382⟩,⟨Z973,Z1797,Z2630,Z3786⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4019,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u58 Z1289 58),(R u121 Z2106 121),Z2841⟩,⟨⟨Z563,Z4090,Z563,Z563⟩,Z1482,(R (R Z2302 u41 41) u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z784,Z4158,Z784,Z784⟩,Z1638,Z2460,Z3545⟩,⟨(R Z1025 u5 5),Z1846,Z2659,Z3866⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4036,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1370 u123 123),Z2170,Z2890⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1538,Z2332,Z3276⟩,⟨Z858,Z1722,(R u121 Z2516 121),Z3617⟩,⟨(R u70 Z1086 70),Z1890,Z2685,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨Z480,(R Z4057 u90 90),Z480,Z480⟩,Z1407,Z2231,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z682,Z4128,Z682,Z682⟩,Z1576,Z2393,Z3319⟩,⟨Z931,Z1774,Z2594,Z3735⟩⟩,⟨⟨⟨Z161,Z3980,Z161,Z161⟩,Z1204,Z2049,Z2812⟩,⟨⟨Z525,(R Z4075 u126 126),Z525,Z525⟩,Z1460,Z2261,(R u58 (R u54 Z3176 54) 58)⟩,⟨⟨Z746,Z4146,Z746,Z746⟩,Z1616,Z2424,Z3434⟩,⟨Z979,Z1818,(R Z2644 u123 123),Z3792⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4023,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1343 u25 25),Z2145,Z2846⟩,⟨⟨Z577,Z4094,Z577,Z577⟩,Z1492,Z2311,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z790,Z4162,Z790,Z790⟩,(R u65 Z1670 65),Z2465,Z3572⟩,⟨Z1039,Z1850,Z2665,Z3881⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4040,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1374 u123 123),(R Z2195 u59 59),Z2904⟩,⟨⟨(R Z627 u69 69),Z4112,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1544,Z2341,Z3280⟩,⟨Z884,Z1733,(R u121 Z2525 121),Z3651⟩,⟨(R u70 Z1100 70),(R Z1901 u69 69),Z2689,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3958,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1174,(R u71 Z1997 71),(R u54 Z2757 54)⟩,⟨⟨Z493,(R (R Z4061 u90 90) u126 126),Z493,Z493⟩,Z1419,Z2236,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u71 Z714 71),Z4132,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1582,Z2410,Z3335⟩,⟨Z939,Z1780,(R (R Z2618 u49 49) u59 59),Z3758⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,Z1213,Z2062,Z2833⟩,⟨⟨Z551,Z4080,Z551,Z551⟩,Z1468,Z2265,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z755,Z4150,Z755,Z755⟩,Z1623,Z2430,Z3441⟩,⟨Z991,Z1825,Z2648,Z3829⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4027,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1347 u59 59),Z2154,Z2853⟩,⟨⟨Z590,Z4098,Z590,Z590⟩,Z1497,Z2324,Z3267⟩,⟨⟨(R u65 Z826 65),Z4166,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1681 65),Z2477,Z3578⟩,⟨Z1048,Z1866,Z2676,Z3885⟩⟩,⟨⟨⟨Z417,Z4044,Z417,Z417⟩,Z1378,(R Z2219 u123 123),(R Z2909 u118 118)⟩,⟨⟨(R u6 Z647 6),Z4116,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1562,Z2360,Z3295⟩,⟨Z898,Z1743,(R u121 Z2532 121),Z3656⟩,⟨(R u7 Z1120 7),(R u6 Z1920 6),Z2696,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3936 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2739⟩,⟨⟨Z454,(R Z4050 u90 90),Z454,Z454⟩,Z1387,Z2224,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z668 70),(R Z4121 u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1567,(R Z2381 u126 126),Z3307⟩,⟨Z911,Z1749,Z2577,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1190,(R u71 Z2004 71),(R u54 Z2766 54)⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,Z1428,Z2252,Z3097⟩,⟨⟨(R u71 Z726 71),Z4139,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1587,Z2415,Z3372⟩,⟨Z949,Z1794,Z2624,Z3763⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4016 u90 90),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1260 121),(R u121 Z2100 121),Z2838⟩,⟨⟨Z557,Z4086,Z557,Z557⟩,(R Z1479 u125 125),Z2276,Z3246⟩,⟨⟨Z777,Z4155,Z777,Z777⟩,Z1635,Z2456,Z3512⟩,⟨Z1003,Z1837,Z2654,Z3860⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4033,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1356,(R Z2167 u122 122),Z2859⟩,⟨⟨Z610,Z4103,Z610,Z610⟩,(R (R Z1533 u90 90) u126 126),Z2329,Z3273⟩,⟨(R u65 Z837 65),Z1696,Z2485,Z3614⟩,⟨(R u6 Z1069 6),Z1884,Z2682,(R Z3907 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1152 71),(R u7 Z1962 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z474,(R Z4054 u90 90),Z474,Z474⟩,Z1392,Z2228,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u70 Z676 70),Z4125,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1572,Z2387,(R Z3314 u126 126)⟩,⟨Z926,Z1760,(R Z2591 u122 122),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3976 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,Z2022,Z2809⟩,⟨⟨Z521,Z4071,Z521,Z521⟩,Z1455,Z2258,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z4143,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1612,Z2420,Z3384⟩,⟨Z975,Z1798,Z2639,Z3787⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4020,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1290 u25 25),(R u121 Z2107 121),Z2843⟩,⟨⟨Z567,Z4091,Z567,Z567⟩,Z1483,Z2303,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z786,Z4159,Z786,Z786⟩,Z1639,Z2461,Z3546⟩,⟨Z1034,Z1847,Z2660,Z3868⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4037,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1371 u123 123),(R (R Z2191 u41 41) u59 59),Z2892⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,Z1539,Z2333,Z3277⟩,⟨Z860,Z1724,(R u121 Z2519 121),Z3618⟩,⟨(R u70 Z1089 70),Z1892,Z2686,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1158,(R u71 Z1991 71),(R u54 Z2754 54)⟩,⟨⟨Z481,(R Z4058 u90 90),Z481,Z481⟩,Z1408,Z2232,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u7 Z697 7),Z4129,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1578,Z2394,Z3320⟩,⟨Z933,Z1775,Z2613,Z3737⟩⟩,⟨⟨⟨Z162,(R Z3983 u90 90),Z162,Z162⟩,Z1207,Z2059,Z2813⟩,⟨⟨Z526,Z4076,Z526,Z526⟩,Z1462,Z2262,(R u58 Z3177 58)⟩,⟨⟨Z749,Z4147,Z749,Z749⟩,Z1618,Z2425,Z3436⟩,⟨Z982,Z1820,(R Z2645 u123 123),Z3803⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4024,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2148,Z2847⟩,⟨⟨Z578,Z4095,Z578,Z578⟩,Z1493,Z2313,Z3264⟩,⟨⟨(R u1 Z804 1),(R Z4163 u126 126),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1673 65),Z2467,Z3574⟩,⟨Z1041,Z1851,Z2666,Z3882⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4041,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1375,Z2201,(R Z2906 u118 118)⟩,⟨⟨(R Z628 u69 69),Z4113,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1546,Z2356,Z3281⟩,⟨(R Z892 u90 90),Z1736,(R u121 Z2528 121),Z3652⟩,⟨(R Z1105 u118 118),(R Z1902 u69 69),Z2690,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3960,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1178,(R u71 Z1999 71),(R u54 Z2758 54)⟩,⟨⟨Z503,(R Z4062 u90 90),Z503,Z503⟩,Z1420,Z2238,Z3052⟩,⟨⟨(R u71 Z717 71),Z4133,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1583,Z2411,Z3337⟩,⟨Z942,Z1783,(R Z2619 u59 59),Z3759⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4000,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1214,Z2063,Z2834⟩,⟨⟨Z552,Z4082,Z552,Z552⟩,Z1471,Z2266,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z758,(R Z4151 u126 126),Z758,Z758⟩,Z1626,Z2431,Z3443⟩,⟨Z992,Z1828,Z2650,Z3830⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4028,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1348 u25 25) u59 59),Z2158,Z2854⟩,⟨⟨Z596,Z4099,Z596,Z596⟩,Z1509,(R Z2325 u125 125),Z3268⟩,⟨⟨(R u65 Z830 65),(R Z4167 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1682 65),Z2481,Z3579⟩,⟨(R Z1051 u69 69),Z1869,Z2677,Z3886⟩⟩,⟨⟨⟨Z421,(R Z4046 u126 126),Z421,Z421⟩,Z1380,(R Z2220 u123 123),Z2910⟩,⟨⟨(R u6 Z651 6),Z4117,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1563,Z2362,Z3296⟩,⟨Z900,Z1744,Z2537,Z3658⟩,⟨(R u7 Z1127 7),(R u70 Z1935 70),Z2700,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2742⟩,⟨⟨Z460,(R Z4051 u90 90),Z460,Z460⟩,Z1388,Z2225,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4122,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1569,Z2382,Z3308⟩,⟨Z913,Z1751,Z2583,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1191,Z2005,Z2806⟩,⟨⟨Z513,Z4068,Z513,Z513⟩,(R (R Z1450 u25 25) u61 61),Z2253,Z3098⟩,⟨⟨(R u71 Z727 71),Z4140,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1595,Z2416,Z3373⟩,⟨Z950,Z1795,Z2626,Z3764⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4017,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1261 121),(R u121 Z2102 121),Z2839⟩,⟨⟨Z559,(R Z4088 u126 126),Z559,Z559⟩,(R Z1480 u125 125),(R (R Z2297 u41 41) u61 61),Z3247⟩,⟨⟨Z778,(R Z4156 u126 126),Z778,Z778⟩,Z1636,Z2458,Z3515⟩,⟨Z1004,Z1839,Z2655,Z3861⟩⟩,⟨⟨⟨Z368,Z4034,Z368,Z368⟩,Z1360,(R Z2168 u122 122),(R u54 Z2860 54)⟩,⟨⟨Z612,Z4105,Z612,Z612⟩,Z1534,Z2330,Z3274⟩,⟨Z840,Z1707,Z2486,Z3615⟩,⟨(R u54 (R u6 Z1073 6) 54),Z1886,Z2683,(R Z3908 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3947 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),(R u7 Z1978 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z477,(R Z4055 u90 90),Z477,Z477⟩,Z1393,Z2229,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u70 Z677 70),Z4126,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1573,Z2388,Z3317⟩,⟨Z928,Z1763,(R (R Z2592 u118 118) u122 122),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3978,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1200,Z2028,Z2810⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,Z1457,Z2259,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z735,Z4144,Z735,Z735⟩,Z1613,Z2421,Z3388⟩,⟨Z976,Z1799,(R Z2641 u123 123),Z3789⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4021,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1322,(R u121 Z2109 121),Z2844⟩,⟨⟨Z574,Z4092,Z574,Z574⟩,Z1485,Z2304,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z787,(R Z4160 u126 126),Z787,Z787⟩,(R u1 Z1644 1),Z2462,Z3550⟩,⟨Z1035,Z1848,Z2663,Z3875⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4038,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1372 u123 123),(R (R Z2193 u41 41) u59 59),Z2894⟩,⟨⟨Z622,Z4109,Z622,Z622⟩,Z1540,Z2335,Z3278⟩,⟨Z875,Z1727,(R u121 Z2522 121),Z3619⟩,⟨(R u70 Z1091 70),Z1895,Z2687,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3954,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1163,(R u71 Z1993 71),(R u54 Z2755 54)⟩,⟨⟨Z484,(R Z4059 u90 90),Z484,Z484⟩,Z1410,Z2234,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u7 Z700 7),(R Z4130 u126 126),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1579,Z2395,Z3327⟩,⟨Z935,Z1777,(R (R Z2615 u49 49) u59 59),Z3739⟩⟩,⟨⟨⟨Z188,(R Z3984 u90 90),Z188,Z188⟩,Z1210,Z2060,Z2814⟩,⟨⟨Z527,Z4077,Z527,Z527⟩,Z1465,Z2263,Z3211⟩,⟨⟨Z751,Z4148,Z751,Z751⟩,Z1619,Z2427,Z3437⟩,⟨Z985,Z1823,(R Z2646 u123 123),Z3826⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4025,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1345 u25 25) u59 59),Z2150,Z2849⟩,⟨⟨Z579,Z4096,Z579,Z579⟩,Z1494,Z2317,Z3265⟩,⟨⟨(R u65 Z821 65),Z4164,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1676 65),Z2471,Z3575⟩,⟨Z1043,Z1852,Z2674,Z3883⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4042,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1376,Z2214,(R Z2907 u118 118)⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,Z1547,Z2357,Z3282⟩,⟨(R Z895 u90 90),Z1741,(R u121 Z2529 121),Z3653⟩,⟨(R u7 Z1116 7),(R u6 Z1909 6),Z2691,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3964,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1181,(R u71 Z2000 71),(R u54 Z2762 54)⟩,⟨⟨Z504,Z4063,Z504,Z504⟩,Z1421,Z2241,(R Z3077 u59 59)⟩,⟨⟨(R u71 Z720 71),Z4134,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1584,Z2412,Z3339⟩,⟨Z945,Z1784,(R (R Z2620 u49 49) u59 59),Z3760⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4011 u126 126),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1255 121),(R u121 Z2093 121),Z2835⟩,⟨⟨Z553,Z4083,Z553,Z553⟩,(R Z1476 u125 125),Z2268,(R Z3236 u59 59)⟩,⟨⟨Z768,Z4152,Z768,Z768⟩,Z1629,Z2432,Z3463⟩,⟨Z1000,Z1829,Z2651,Z3831⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4030 u126 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1349,Z2161,Z2855⟩,⟨⟨Z599,(R Z4100 u126 126),Z599,Z599⟩,Z1510,(R Z2326 u125 125),Z3269⟩,⟨(R u65 Z832 65),(R u65 Z1685 65),Z2482,Z3589⟩,⟨(R Z1053 u69 69),Z1880,Z2678,Z3903⟩⟩,⟨⟨⟨Z424,Z4047,Z424,Z424⟩,Z1381,(R Z2221 u123 123),(R Z2911 u118 118)⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1564,Z2366,Z3297⟩,⟨Z902,Z1745,Z2541,Z3660⟩,⟨(R u7 Z1129 7),(R u70 Z1938 70),(R u54 Z2710 54),Z3932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1836905 ok1836905)
