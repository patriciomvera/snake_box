import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2173217 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131954818023496) (lf 286739) (lf 286739)) (lf 4094009381) (lf 128106595147913) (lf 7047028777)) (node (lf 118209782145171) (lf 32989107224596) (lf 53331750395977) (lf 7583965233)) (node (lf 2214846491) (lf 11658630518499585654812) (lf 4501428942933745877066) (lf 141304358904033)) (node (lf 56627600613411) (lf 141300197744801) (lf 53332689952801) (lf 3178833))) (node (node (node (lf 13423149193) (lf 126458870415456) (lf 13423149193) (lf 13423149193)) (lf 7449468971) (lf 129206509478091) (lf 130857655943338)) (node (lf 119309428007063) (lf 1515577) (lf 1080987069898670284) (lf 811091)) (node (lf 12819095707) (lf 69823350956087) (lf 53332555816989) (lf 3350935)) (node (lf 127005338427555) (lf 5570617411) (lf 8302034753247350751392) (lf 100065759117336))) (node (node (lf 1812111379) (lf 35737416622121) (lf 6241755205) (lf 69826438324327)) (node (lf 102815008792731) (lf 3825541145) (lf 122609976533143) (lf 70927023726655)) (node (lf 123705863954585) (lf 140200686117051) (lf 69825498701911) (lf 3178773)) (node (lf 128104447402121) (lf 56629748359235) (lf 57181181870116) (lf 131952670539816))) (node (node (lf 1237015) (lf 132504104607917) (lf 4058707078566841499718) (lf 131407411994831)) (node (lf 2214830101) (lf 105016045559963) (lf 123709622509721) (lf 1153061708313116862)) (node (lf 11208532131) (lf 9371810785588751483038) (lf 123710025162911) (lf 3309867)) (node (lf 129204361732267) (lf 118211393151171) (lf 1071984270166769830) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 1884262) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 128107668971721) (lf 132506789159081)) (node (lf 963870386419851410) (lf 34638307581975) (lf 12396644407632502292552) (lf 132507192074417)) (node (lf 2080595991) (lf 12685107373) (lf 4501428942383386017818) (lf 17248952513)) (node (lf 56628003266595) (lf 141300197728417) (lf 4722803383716721393696) (lf 3277149))) (node (node (node (lf 1679517) (lf 128658296356966) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 120410416439491) (lf 876621)) (node (lf 7969714099905612644488) (lf 4362543159) (lf 6107586627) (lf 8523833451)) (node (lf 14966841503) (lf 34638576148511) (lf 15101305051) (lf 3178765)) (node (lf 1035923583082487970) (lf 13624729795) (lf 9445746396616225063072) (lf 1245208))) (node (node (lf 5570224147) (lf 62126769446953) (lf 13758980293) (lf 69826438291503)) (node (lf 120409073885339) (lf 106115288604825) (lf 999917878962077846) (lf 576530579479969886)) (node (lf 123708011454621) (lf 140200686117039) (lf 69825364451415) (lf 3227927)) (node (lf 6789194545579406164104) (lf 56630151012419) (lf 61029808136231) (lf 1490998))) (node (node (lf 47832447000599) (lf 1080969475564880044) (lf 16040730831) (lf 140203773452495)) (node (lf 6241361941) (lf 104466222637210) (lf 123159866687640) (lf 8658083937)) (node (lf 1351717) (lf 35738356260897) (lf 140202699612375) (lf 3277117)) (node (lf 102816082649251) (lf 963883583378350274) (lf 860263) (lf 109964048269376)))) (node (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 846773498580123812) (lf 8560262138234951729288) (lf 131957033337000)) (node (lf 18143619751945) (lf 105015777091735) (lf 123709085573321) (lf 1153054011731804368)) (node (lf 6375596055) (lf 864795044787617948) (lf 122610245001371) (lf 3162371)) (node (lf 10847144907794660253730) (lf 9445602264933595545760) (lf 123710025212113) (lf 3195245))) (node (node (node (lf 647199) (lf 139653681234026) (lf 647199) (lf 647199)) (lf 11745452199) (lf 981897982156300482) (lf 1639371844128178220)) (node (lf 1269787) (lf 4362543129) (lf 52232641470535) (lf 8255266875)) (node (lf 53330676293663) (lf 69823216672815) (lf 15101305037) (lf 3293453)) (node (lf 3837174995301750325284) (lf 5167980613) (lf 811043) (lf 131951596797976))) (node (node (lf 84672462880915) (lf 97318524526761) (lf 14832738501) (lf 132507192090831)) (node (lf 120409073868947) (lf 1531963) (lf 6510288983) (lf 572024230268092478)) (node (lf 1008911880453079196) (lf 140200551866551) (lf 69825364418591) (lf 3277083)) (node (lf 8560118009301034123400) (lf 12027736546106405347394) (lf 495453140528185382) (lf 128655075131446))) (node (node (lf 10256777031044749778962) (lf 417811) (lf 14966972615) (lf 8855513644349823500462)) (node (lf 12684861595) (lf 1548349) (lf 52233044189267) (lf 70927023611969)) (node (lf 335909) (lf 4722659250934311747616) (lf 140202699579599) (lf 3195205)) (node (lf 837765199746654370) (lf 3837319128084159971396) (lf 7047274569) (lf 126456722931776)))) (node (node (node (node (lf 145140367032329) (lf 139652339056726) (lf 145140367032329) (lf 145140367032329)) (lf 4228259887) (lf 58829979607107) (lf 4501501008774590709802)) (node (lf 3246879176145877762056) (lf 104465954168982) (lf 132505178579145) (lf 9445818464106941382832)) (node (lf 10805829783) (lf 35738356244511) (lf 120960977551514) (lf 3227907)) (node (lf 100617059377319) (lf 1597507) (lf 141302345474265) (lf 3342703))) (node (node (lf 1695919) (lf 16040452263) (lf 630859) (lf 62129856897103)) (node (lf 50031738707987) (lf 466969) (lf 423386749323591750) (lf 17248788669)) (node (lf 53330676293657) (lf 96114251522628260181950494) (lf 53332690034775) (lf 3244303)) (node (lf 128104447402149) (lf 13423386818) (lf 7181459523) (lf 117659019165736))) (node (node (lf 1946361877) (lf 132503030849705) (lf 7449747535) (lf 132507192058031)) (node (lf 2214830107) (lf 4501284810151336230954) (lf 53332287234073) (lf 140754603065566)) (node (lf 2886000675) (lf 140200551833759) (lf 140202833862875) (lf 3309863)) (node (lf 58827831861283) (lf 127007083520195) (lf 130857454854342) (lf 1523770))) (node (node (lf 100615985504407) (lf 4093943829) (lf 1712209) (lf 7584211049)) (node (lf 14832378013) (lf 4094124077) (lf 67626206978123) (lf 70926084087873)) (node (lf 11544076450) (lf 106115691421881) (lf 9371954918371161194654) (lf 3211591)) (node (lf 3020251173) (lf 128106595147973) (lf 860233) (lf 1638472))))) (node (node (node (node (node (lf 548883) (lf 1753174) (lf 548883) (lf 548883)) (lf 499757) (lf 128107132035269) (lf 132506789404873)) (node (lf 118209782210711) (lf 1499191) (lf 62127843418185) (lf 4722875450107657584688)) (node (lf 2214846487) (lf 106115557187757) (lf 4501428942933745877018) (lf 141304358904001)) (node (lf 56628003282983) (lf 106115557171361) (lf 53332555800657) (lf 3342673))) (node (node (node (lf 630813) (lf 128657893703776) (lf 630813) (lf 630813)) (lf 4228243495) (lf 120410282221763) (lf 15772237994)) (node (lf 119309428007061) (lf 4362543159) (lf 6107619411) (lf 811059)) (node (lf 14966579355) (lf 69823350956079) (lf 12839366271999406604316) (lf 3178761)) (node (lf 127005875298467) (lf 6644359235) (lf 9445746397716005191840) (lf 102264782405656))) (node (node (lf 3422724115) (lf 62126769446959) (lf 630853) (lf 69826438324303)) (node (lf 120407194837147) (lf 106115288719529) (lf 122060287959238) (lf 69827243663455)) (node (lf 123708011454623) (lf 106115691372719) (lf 69825498701903) (lf 3195157)) (node (lf 128104984289445) (lf 47834058006599) (lf 1892455) (lf 139649252048936))) (node (node (lf 30238247673875) (lf 132504104607913) (lf 14027448523) (lf 131407411994799)) (node (lf 4093911069) (lf 103916399583387) (lf 119311441666201) (lf 140203706269886)) (node (lf 11476967587) (lf 9371810785588483047582) (lf 140202833862863) (lf 3178801)) (node (lf 102815948431523) (lf 127007486173379) (lf 130857387475110) (lf 128655343566906)))) (node (node (node (node (lf 1597587) (lf 1917034) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 128107668906121) (lf 131957033582792)) (node (lf 1253401) (lf 279253966913945638) (lf 12396716465226540220488) (lf 141303419363537)) (node (lf 4228112411) (lf 12685107357) (lf 122610379350219) (lf 17248821441)) (node (lf 56628540137507) (lf 141300197630113) (lf 4722803383716721328160) (lf 3342685))) (node (node (node (lf 1679533) (lf 131956831289446) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 129206509461699) (lf 876589)) (node (lf 7969822186296669536392) (lf 3825655849) (lf 6107586579) (lf 8523833435)) (node (lf 1318945) (lf 69823216705591) (lf 123709890977949) (lf 3195149)) (node (lf 1035927981531660455) (lf 111063963566275) (lf 843875) (lf 117657945423896))) (node (node (lf 10134659219) (lf 11215908654132681343016) (lf 14832738507) (lf 110620845065368920025317422)) (node (lf 102815008776339) (lf 105565532897432) (lf 122060220711062) (lf 576530579479969854)) (node (lf 123708011454617) (lf 140200686117023) (lf 69825364451407) (lf 3277079)) (node (lf 8560118009301034123428) (lf 56630687883331) (lf 495453140528414790) (lf 117659958689846))) (node (node (lf 47832446984211) (lf 450611) (lf 13893198023) (lf 140203773452463)) (node (lf 6241624093) (lf 855787295844155546) (lf 119311374549144) (lf 8658083905)) (node (lf 2751766563) (lf 35738356162593) (lf 122610245099679) (lf 3277119)) (node (lf 129204361715875) (lf 1035941177416278210) (lf 7047274569) (lf 1572928)))) (node (node (node (node (lf 40134926082057) (lf 126458199326806) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 8560262142083443769480) (lf 1925227)) (node (lf 3246879176145877778452) (lf 101717107859607) (lf 132505178595529) (lf 1153054011731804336)) (node (lf 6375858207) (lf 1564735) (lf 122060556427466) (lf 3187075)) (node (lf 10847144912193109418018) (lf 9445602264933595480224) (lf 123710025212065) (lf 3342701))) (node (node (node (lf 148439304618014) (lf 139654083887216) (lf 148439304618014) (lf 148439304618014)) (lf 12819226795) (lf 1053955576194228418) (lf 1957999)) (node (lf 50029725442067) (lf 532537) (lf 52232641470487) (lf 8255135803)) (node (lf 35736342732825) (lf 69823216672799) (lf 15101304989) (lf 3326221)) (node (lf 3837174991453258285064) (lf 1459208065542299714) (lf 7181492323) (lf 100066832859176))) (node (node (lf 1220629) (lf 106114751783085) (lf 990906280989769924) (lf 132507192090799)) (node (lf 837756402579759250) (lf 34638710399019) (lf 5973401673) (lf 141304358887647)) (node (lf 1008911880453079192) (lf 140200551866543) (lf 105784551419033653416149022) (lf 3178785)) (node (lf 8560118009301034107016) (lf 12027736550504854511682) (lf 495452590436827174) (lf 131953610063926))) (node (node (lf 10256777044239291965458) (lf 3959873587) (lf 16040714439) (lf 9372026984762097385646)) (node (lf 14832345243) (lf 4362575931) (lf 67626341212251) (lf 8657969249)) (node (lf 368677) (lf 4722659250934311682080) (lf 140202699579551) (lf 3227973)) (node (lf 1053937981860438178) (lf 3837319124235667931144) (lf 925801) (lf 128655746220096)))) (node (node (node (node (lf 110512261243017) (lf 126458467762266) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 12175256455500821782594) (lf 131407411765419)) (node (lf 101715631349911) (lf 101167352037526) (lf 132506252353741) (lf 1153054011328954544)) (node (lf 12819112095) (lf 69823350956091) (lf 122060489179290) (lf 3260675)) (node (lf 127005338443943) (lf 4765294659) (lf 123709890961569) (lf 3252619))) (node (node (lf 13825851550) (lf 16040583343) (lf 5436448837) (lf 62129856897071)) (node (lf 10404224882845128286226) (lf 35737953443865) (lf 423386749323591702) (lf 1810621)) (node (lf 10625612834976808796184) (lf 106115691405495) (lf 53332690034767) (lf 3260687)) (node (lf 101716705222823) (lf 13691822274) (lf 7181459491) (lf 123156577386536))) (node (node (lf 1243008891927830546) (lf 132504104607919) (lf 6375989319) (lf 140203907735759)) (node (lf 1946378261) (lf 4501284810151336230938) (lf 6510288921) (lf 140754603065534)) (node (lf 3422871587) (lf 7084410014100092207262) (lf 123710025195679) (lf 3195179)) (node (lf 10994520702001000833058) (lf 118211393167559) (lf 130857454854310) (lf 117660227125306))) (node (node (lf 118208171548823) (lf 32989107339300) (lf 53331750412365) (lf 7584211025)) (node (lf 12684861589) (lf 4094124061) (lf 67626206978075) (lf 17249067249)) (node (lf 11544101029) (lf 106115691421873) (lf 9371954918370892693662) (lf 3227975)) (node (lf 4094009387) (lf 119311039013063) (lf 860201) (lf 117661166649416))))) (node (node (node (node (node (lf 548899) (lf 1785946) (lf 548899) (lf 548899)) (lf 11879686315) (lf 128107668906181) (lf 132506789404841)) (node (lf 819742003801809042) (lf 34638307680295) (lf 62128917192781) (lf 141303419363561)) (node (lf 4228128799) (lf 106115557187741) (lf 4501428942933745811482) (lf 141304358772929)) (node (lf 56628540153895) (lf 141300197728441) (lf 53332555800609) (lf 3277139))) (node (node (node (lf 147339658756124) (lf 131956428636256) (lf 147339658756124) (lf 147339658756124)) (lf 7449468967) (lf 129206375243971) (lf 130857655943338)) (node (lf 119309428072601) (lf 466999) (lf 5839151171) (lf 679987)) (node (lf 12819095703) (lf 69823350956063) (lf 1567303803656044572) (lf 3211529)) (node (lf 127005875364007) (lf 13356277955) (lf 9445746397716005126304) (lf 105563317338136))) (node (node (lf 5570207763) (lf 35737416605737) (lf 761933) (lf 69826438324271)) (node (lf 102814874558611) (lf 106115288719513) (lf 122060287959190) (lf 69827243532351)) (node (lf 106113677893785) (lf 106115691372703) (lf 69825498701855) (lf 3227925)) (node (lf 128105521160357) (lf 56630151028807) (lf 61029942616103) (lf 102266795671606))) (node (node (lf 47830433718291) (lf 864788446912544936) (lf 14027448519) (lf 140203773485263)) (node (lf 6241394717) (lf 105015911211163) (lf 123709622395033) (lf 2105473)) (node (lf 11476983971) (lf 9371806279240076607646) (lf 140202833862815) (lf 3244337)) (node (lf 129204227498147) (lf 127008023044291) (lf 1908841) (lf 131953878499386)))) (node (node (node (node (lf 1597603) (lf 1966192) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 7969930299079227113608) (lf 131957033582760)) (node (lf 13745439023113) (lf 279253966913945622) (lf 12396716473473078771788) (lf 141303419314385)) (node (lf 6375596059) (lf 12953559213) (lf 122610379350171) (lf 141303419248833)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 4722803383716452892704) (lf 3318163))) (node (node (node (lf 13691617436) (lf 139653412798566) (lf 13691617436) (lf 13691617436)) (lf 12819243183) (lf 129207314800843) (lf 925773)) (node (lf 7969822190145161576584) (lf 3825655833) (lf 12470404365078690807826) (lf 8523833403)) (node (lf 35736342749209) (lf 69823216705583) (lf 14832853197) (lf 3244301)) (node (lf 1035927981531652258) (lf 1613893) (lf 876643) (lf 126454038577176))) (node (node (lf 10403094675) (lf 11216124826914795126824) (lf 14027432133) (lf 132507192090855)) (node (lf 120407194820755) (lf 101717040758936) (lf 1777753) (lf 576530579479838782)) (node (lf 864779649745649816) (lf 105015911309487) (lf 69825364451359) (lf 3162395)) (node (lf 8560081976655523119240) (lf 56630687948871) (lf 495453140528414758) (lf 123157516910646))) (node (node (lf 47832447049751) (lf 483379) (lf 14966972619) (lf 9372026984762366017742)) (node (lf 10805813403) (lf 103366643761306) (lf 123159866572952) (lf 70927023743073)) (node (lf 303139) (lf 35738221944865) (lf 140202699612367) (lf 3309887)) (node (lf 129205167055019) (lf 1646665) (lf 7047274537) (lf 117660629778496)))) (node (node (node (node (lf 145138219417609) (lf 128657222615126) (lf 145138219417609) (lf 145138219417609)) (lf 3288719403) (lf 1663051) (lf 7449960523)) (node (lf 3246879172297385738248) (lf 105015642742935) (lf 132506252353743) (lf 1085498367650955440)) (node (lf 3468267126628559306774) (lf 35738356244535) (lf 999920078253801626) (lf 3195139)) (node (lf 100616656707747) (lf 9445602264933327044768) (lf 141302345490641) (lf 3285391))) (node (node (lf 1433759) (lf 16040452267) (lf 1679437) (lf 69826572574827)) (node (lf 50031738724379) (lf 3825541145) (lf 47834326425623) (lf 2105565)) (node (lf 53328528777241) (lf 96111964126363120197550110) (lf 1008927827197264028) (lf 3162383)) (node (lf 3837174995301750308872) (lf 112713432342723) (lf 6913024067) (lf 102265856147496))) (node (node (lf 1677893651) (lf 132503030849709) (lf 1695823) (lf 140203907735783)) (node (lf 981871590655615122) (lf 34638710399003) (lf 5973401625) (lf 141304358756543)) (node (lf 2617548835) (lf 140200551866527) (lf 123710025195735) (lf 3277089)) (node (lf 1400875) (lf 113812943986883) (lf 128108608413863) (lf 139650191573046))) (node (node (lf 100615582834835) (lf 3691405347) (lf 16040845519) (lf 9372022478413690945710)) (node (lf 10805813397) (lf 35738222026797) (lf 51133398278219) (lf 8657969217)) (node (lf 95119098552483) (lf 4722659250934043246624) (lf 9371954918371161194702) (lf 3342661)) (node (lf 1053944579064422562) (lf 3837319128084159971336) (lf 7584161865) (lf 131954281152576)))) (node (node (node (node (lf 11275534473) (lf 128657491050586) (lf 11275534473) (lf 11275534473)) (lf 3154468903) (lf 12175328513094859710530) (lf 15973834954)) (node (lf 119307817394327) (lf 855785096552431766) (lf 132506252353737) (lf 1007699)) (node (lf 14966595743) (lf 35738356211759) (lf 1810525) (lf 3293443)) (node (lf 127005875314855) (lf 5033730115) (lf 123709890896033) (lf 3187075))) (node (node (lf 1204243) (lf 8781505959783715651750) (lf 6241787981) (lf 69826572574799)) (node (lf 10404368998033204142098) (lf 4362543145) (lf 396364601467912214) (lf 17181671612)) (node (lf 10625756967207516225564) (lf 106115691405487) (lf 69825498701915) (lf 3293455)) (node (lf 128104984289447) (lf 13691846853) (lf 6644342821) (lf 126455112319016))) (node (node (lf 86321931657363) (lf 106114751766697) (lf 7449731143) (lf 140203907735727)) (node (lf 4093878299) (lf 4501275802401721630746) (lf 5973286937) (lf 140754602934462)) (node (lf 6644097059) (lf 9371810785588751548590) (lf 123710025162959) (lf 3244331)) (node (lf 10994736874783114616866) (lf 127007486189767) (lf 1071984270166769830) (lf 119859250413626))) (node (node (lf 118209782161559) (lf 32989107339284) (lf 53331750412361) (lf 7584210993)) (node (lf 14832607389) (lf 4362575917) (lf 52232909905995) (lf 17249067233)) (node (lf 1368103) (lf 106115691421857) (lf 1843297) (lf 3342663)) (node (lf 3288703013) (lf 128107132035271) (lf 7584161865) (lf 123158724870216))))) (node (node (node (node (node (lf 141841429446674) (lf 1835104) (lf 141841429446674) (lf 141841429446674)) (lf 11611234469) (lf 128106595131529) (lf 128108608430249)) (node (lf 963857191877664914) (lf 30239992635415) (lf 62128917192777) (lf 132507192074449)) (node (lf 6375612447) (lf 12953559227) (lf 4501419935184131276826) (lf 17248952545)) (node (lf 30239724199971) (lf 141300197728433) (lf 4722803383716721393744) (lf 3178845))) (node (node (node (lf 1417373) (lf 139653010145376) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 129207314784459) (lf 925803)) (node (lf 6789122479188201341064) (lf 35737953558569) (lf 5839151123) (lf 67076786634802)) (node (lf 14966579351) (lf 34638576148527) (lf 123709890977997) (lf 3227913)) (node (lf 819750800968704162) (lf 13624713411) (lf 9445746397715736690848) (lf 109961363914776))) (node (node (lf 1812127763) (lf 62126769446957) (lf 14027432139) (lf 69826438291535)) (node (lf 120407060603027) (lf 101717107875993) (lf 118761685827734) (lf 69826438225983)) (node (lf 123705863938201) (lf 140200686117047) (lf 52232909938767) (lf 3277077)) (node (lf 128105521225897) (lf 56630687899719) (lf 61029808365607) (lf 105565330604086))) (node (node (lf 30238650343447) (lf 1080961229026328744) (lf 14966989007) (lf 140203773485231)) (node (lf 4093878293) (lf 104466222637226) (lf 123159866687688) (lf 8658083953)) (node (lf 93469629776035) (lf 1581121) (lf 122610245099727) (lf 3309873)) (node (lf 129205167038635) (lf 127008023109831) (lf 7584161895) (lf 139650460008506)))) (node (node (node (node (lf 13020446866) (lf 2080894) (lf 13020446866) (lf 13020446866)) (lf 12684992677) (lf 8560226109437932765320) (lf 128108541313192)) (node (lf 18143619768329) (lf 252231819058266134) (lf 114912858317001) (lf 141303419314353)) (node (lf 4228112407) (lf 12953559197) (lf 121510733373595) (lf 1157564758318907584)) (node (lf 10846928735012546469922) (lf 9445602264933595545776) (lf 4722803382616941264928) (lf 3342687))) (node (node (node (lf 385055) (lf 131957099724906) (lf 385055) (lf 385055)) (lf 16040468655) (lf 129207314768067) (lf 925741)) (node (lf 7969822190145161560200) (lf 4362543145) (lf 1761367) (lf 8255266907)) (node (lf 53328528793625) (lf 69823216705567) (lf 14832853149) (lf 3260685)) (node (lf 1384489) (lf 4899512387) (lf 811075) (lf 128653061865496))) (node (node (lf 10403111059) (lf 11216124835161333678124) (lf 14832771277) (lf 140203907735787)) (node (lf 120409073901723) (lf 105565532782744) (lf 53332287348809) (lf 576530578674532414)) (node (lf 1008894837821505688) (lf 105015911309471) (lf 69825364418639) (lf 3195163)) (node (lf 8560118005452542083208) (lf 12027664488512367419458) (lf 468430992672604198) (lf 126456051843126))) (node (node (lf 10256632915856673923090) (lf 417827) (lf 16040714443) (lf 9372026984762366017710)) (node (lf 10537361557) (lf 104466155389082) (lf 1794139) (lf 70927023743041)) (node (lf 3020234789) (lf 4722659250934311747632) (lf 140202699612319) (lf 3350935)) (node (lf 129205167022243) (lf 44535120453701) (lf 62129454243913) (lf 123158187999296)))) (node (node (node (node (lf 145140366901257) (lf 131955757547606) (lf 145140366901257) (lf 145140366901257)) (lf 3288719399) (lf 58829979623499) (lf 61030076801067)) (node (lf 3246879176145877778440) (lf 104465954168998) (lf 123709085556937) (lf 1153054011731607728)) (node (lf 10805829787) (lf 35738356244527) (lf 122060556427418) (lf 3219847)) (node (lf 127004935774371) (lf 9445602263833815416992) (lf 123709890961617) (lf 3309935))) (node (node (lf 1695903) (lf 12819226791) (lf 6241755211) (lf 69826572574823)) (node (lf 50031738740763) (lf 466985) (lf 52232641372183) (lf 2105533)) (node (lf 53330676293661) (lf 96114251527134608856825886) (lf 1826911) (lf 3211535)) (node (lf 101716168335525) (lf 112163609419970) (lf 6913024035) (lf 1376296))) (node (node (lf 1946329107) (lf 106114751783081) (lf 6376005711) (lf 132507192058063)) (node (lf 1286173) (lf 2287666513556575436826) (lf 6510288969) (lf 140203773386943)) (node (lf 2885984291) (lf 140200551833775) (lf 123710025195727) (lf 3227943)) (node (lf 58827831894059) (lf 118210990497987) (lf 131407143297191) (lf 105565599039546))) (node (node (lf 118207768879251) (lf 4094058533) (lf 8781650092566125297862) (lf 1974385)) (node (lf 12684894365) (lf 35738222026781) (lf 51133398278171) (lf 8657838145)) (node (lf 11275640994) (lf 4722659249834531618848) (lf 8265145767599913156766) (lf 3162439)) (node (lf 1417261) (lf 3837319128084159954952) (lf 7584161833) (lf 139650862661696)))) (node (node (node (node (lf 13423018121) (lf 139652607492186) (lf 13423018121) (lf 13423018121)) (lf 4228243499) (lf 120410416455883) (lf 15973834922)) (node (lf 119307280507017) (lf 104465886920854) (lf 1008921229322191048) (lf 1007667)) (node (lf 10671579287) (lf 35738356211743) (lf 53332555817037) (lf 3326211)) (node (lf 100617059360931) (lf 5033746499) (lf 9445746397716005191888) (lf 3219847))) (node (node (lf 1543675923) (lf 1450033) (lf 663629) (lf 69826572574767)) (node (lf 87421711769747) (lf 4362543129) (lf 423386749323493398) (lf 2089087)) (node (lf 106113677910169) (lf 106115691405471) (lf 53332690034719) (lf 3326223)) (node (lf 128105521160359) (lf 1630279) (lf 565285) (lf 128654135607336))) (node (node (lf 10470203538) (lf 132503030833321) (lf 7449862223) (lf 140203773485287)) (node (lf 6241361947) (lf 4501284809600976371738) (lf 123709622509769) (lf 1153061708313116862)) (node (lf 3615787041520735256611) (lf 9371810785588751548574) (lf 140202833862871) (lf 3260715)) (node (lf 102816082665643) (lf 127008023060679) (lf 127558852591782) (lf 123157785346106))) (node (node (lf 100615985488019) (lf 30789681315860) (lf 62128917192783) (lf 62129856716849)) (node (lf 1302559) (lf 4362575901) (lf 52232909905947) (lf 17249067201)) (node (lf 30239321546787) (lf 141300197744825) (lf 53332690051105) (lf 3195211)) (node (lf 401453) (lf 128107668906183) (lf 7584161833) (lf 126457259802696))))))
set_option maxRecDepth 524288 in
private def p2173217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc47082ef0dc6003c18283030c6600b40f985d1084a0ed41df83aa93eb00ec4fa89f78dc618cc39b85cd0b66202a4fac5370ada12ec4f8c4a3100922761618297033a20244f885f1113a1fe24f8c2c3052e0674404817d11ca018444e87f9078e173c4f6c6a10979227616188e5052e27a444e8633033a202431b880d0c82202c13184af00c218244f687a913e6201c27482b913e127ce386849d0d3127c62a084bf077e27bc09580970b1a004423c841293df0e341828303005a126434a49ed8c120b0c14b819504c6006c0e9861f03ce05e24f5c9dd0c3927a637286e713cf203413189e3860e0e3a44ec2c3052e067440488e500c2278c2f288370be2098c3fc897d0a82227440349e5893a1a6a4bec97d0d91278e14b89e182fa277e2d585cc93bb1084215802d001e0c1406282e893b7187c40549d98462187a4ebc6e50dd21af4299880693ab16ac31b85cc93a7067414b49d184e60cac16d49cf90961b2c1afc31b0f8d068e0d1829e86bb0d7c01a835c939b0f1c25f49cb8aa21b324e4c69f04f514ce29885330059271e014802b062127162f485ce93870d1403c8298938309cc18a828a937f19741a986da937b08b434949bb845a1a5a4dcc26d04d61f124dac03b10f626d24dbc359136b15cc36e49b3824a132a4d8c5ab0b5a20a24d7c79d0e6926b61d3843293571aa436449a984da09ea4d3c351053d269605680af009602224d1c1ef0c45254e1df8952934318cc486499f84d60a94146499d80c2132a4cdc6a90d95266600583e5010a132a4a9c9530c39265e146869f0d9526560428993809e0ba24c8c3bf0985228637d88a0931f1aac37486c8931b179c4774965899e25924c5c01303652626319861c930f0c6c3654985851a21d414549838e7200ca2ddc5bb0d4d2606384869692ff1bfc48f497d8d3a12ea4bdc6330d2d25e6339861c92ef0c4c36649758b66172a4b9c6f3090e135c2c3497184d609ea4b7c28b0b9a0c4c4b6c6330db5257626d895c92d709c425586a692d305c42e049678d0a18724a8c6a912a12596243858692c705c413d496180fa0b14056495f80fa02b24aec1390b11256e0b8827e92b305c4140495780c212ea4aac0690975254e31985ca92a318d436449038de2240a4a7c1a30bbd253632085ca929709cc14649498c8217324a3c4a50e25251609980590125250e3cf8714928304dc395c72b0065080610081fd06ed24fe30c8439083524163548641120924f6098831f06e924ee02c827c92730acc13682f304f524de30385d890ab067414f47298e520092389c71310a924d61e384b88f2f00cc325873d0f1a1e5a499c3a7126311241dd492f833a074244fc30f113d24b616182969257052429985a2921f0f9c487492988a20eea493c6590d31026615a80130131249626283fb0995248e08c812507252176297885c8dc30d2432e86e09243196c2498698923f0d1c36e491d8592052c056491b87ba176248cc659110d245e131838e922b08e40e849138d562402488c55d07b61322487c6570bb124360be85e292170efc2f1490982fa0a2a483c32b11bd241619086ca92071504480c3210d990cd601983350ed71cec3ca876a91ff0f1c2e548fd860e116629486bc88af115c22c478f84ae0e3239fc78f0e4300cc390873e91f70dd433f858c91f3121c2c648f78c8e1b2247ac5430d9d23ce1ef84c691e316ac35348ef8c6e23b62d585ca91d716ac2e748e98b5618dc473c5e70b99239619d829891c706742ed48e186a20ba246fc5410d9923762b888db8cd21b6246cc3df0bb1235e32486ca91ab05f414f48d3846e00ea468c54b0c861b42467c6e90a86163422cc4590d91233626f84c49197155426248c9893a182434d48c787be13222e9c6410ba52316139828a8e9b1e743a648c382520d8a460c6cd08be1b2a45fc571007522f62af86dc8e9f1e7c3a748bb885e146222ec4b908ba1b2245cc5490d9922de1318394916b159c216851a91670c1c17448b18caa1b6a457c19d053522b6135827e91571ba429e86cc915314dc26248a78ad6132a452c6330bb5228e17982d89143195436c489f861a00b244ec49d0e1a1a6a44dc3bf098d226637386370d95225e2b484ca912b0f142e548938f361d5a448c3cd0972117c2e5488f87be177a3bdc79b0ef522362d986a68a8f128c2a383cd0971222e1df85ca8ebf1d443ca875e911311cc44248878cae00ea442c23b0075107e06480d1019e221400781e303d200b420f803a910b03240678423085200b40ef803a910710bc0f7800e910316b430c487f830a173243ec0cf007521ee1aa8353007521e632d88778df61b6243ac06d00d6210a439c2e50a3521c61aa85730dc521be07982e890cf1ca4433486d85d204a428b486b81a2145a434c1850515219e317802490cb1334261883490c71b5c17448618ade15b401d485f8df6193c36d485d8a5a00b242dc46f0c451cde333866500751cae39b8717804a1c5c3954859847200ea42bc62710452156388800690a710bc3114851800e0094388879d0e51213e216884d8ada144a425c32b0d9521261ef84c2908f10a41d548458d6a1b72421c18b031a210600380330e2a1e7c39b483f8e6e00ca41ec3a70c3920ee03e84c6907320e440884d70ff520e626884d30ff920de2f485f3105520d640184d1100d) (ReplayFast.packedGroup 6 0xa1411f826304ae203444e89ed123a201c37988bb1012181c470880f14260c1c1c848e18db6197c4e648bb900e1bcc2d588bb101e27544778637079a0f2c43a833691771b6c36e86330a6e218434185cd0b96201423f83cb094621d425d489d8112006c0a284af00c2227440789e911c220d419b88bb0c6e181c40448e189ca052c05788e107210a1600d808900fe1f240a2836705a20e3c178826b054a09ec0b481d30392181c304817d1012203414789d5051616ac03682850b99265631986c71329013602680ef00bd27f640383370a8218cc4cac4bf077e17720b1c16302f122fe00d80a6871704ac1c642ad82ca0b9a044c2ad04c6203404486e500fe1f240a284af132a24741c587a900d21bfc407870b11770cdc31b8a1b10110e2e0a28089055a265437284af123a098c40683870716097412b801b13da029c40386ff101e15044a8880b117e05f44ea8809032e27f41ec85d90c6619844c7803b100a217406788ba93fb27f40074a1b900e150419b84bf0c660efc2ec48bf8dca1bfc4078541117e20242ed85df0c660efc3648a178d3a12e245fc6e500fe1f2437f880f0a8222fc31b89d505121b3a4c9c5e110110ab618382ac8eef01a43d442ad932a0224372807f0f920514257838d025624744c981d303a205a437f880f141205f409583ed035e2754404819b14261ea403482ad012e0a3c00c86a30d4a1c8c2e084bb097a1e742a7839b0eee0f42509c9ed027e201c01d854107ba254440586610bb1265603f87c9028a1824406860710121bfc40788ef13aa0f341e58875117d264e008801b0f5201a415680968113284c1c38145095e01fc4c989950111284e03f8145095e284a470c04b11c1284e183838d1326046404448bf8dca22fa4ffc6ff101d22fe31b88838e160cde2578807106a15044be41459006051440483df0c0e22fc19b880f1106131c26584e309be201c4ff8257143527fe1c78395060a245608e814e9107200c45f81451012181c03f83df122a095c5098882922b0f7c303838f072a24541828303023202140a7800909be05e426181cb0aba066c01d48bf9006051440483df0c0e27fc12b8a17098e132c26f8807117e203c50dca01143318cc2ec48bf8da622fa50bc9ff070e095c40181451012181c1ef807f142627aa50ac17d051d284e271801b00f6104c01d8a0788ce130a4ffc803028a20244ff89158c0e0f7c271801b03a2104c0cd84c7098601ec233803a8ed7062c2db85cc866f1b6c36e8a070ae2006c4da825712290a1631c863b00661dac19b4145828a0a145064a11860a0c0c0168a0f89321a6a506c307071e0e4412e86bd0a66282e4fa82e8940f1b6c36e84750ae6157c4da8257071e0e54182814e850b051414288030dfe203c5038a098e122032503c63711de0efc4ff82570e16281c40349ff860e1c2c4ff48bf90e222fc3714a079402132a4c7c53d131d280629b8a01131e00ec502c56b1009280e0f782e6940314dc2b3898f100927fe17489f507190516142880309c6006c056813f028a138c00d80ad00fe170c1c5838913fe18240e881d302c206b411882e693ff138c00d80ad07161b9403f87c906ce203437f880f0c6e16ac1f681af0c5a18bc4ea88ef02fa06341df81c902d217041d6839b076610343b984790f361a0c3b2824a93fb013417449f982d209ea4f5c993010a265608f82e8850b01fc14289eb11070c1c1c88993023202120a2c01b09c60c1c1c7839104ae09740a2803b005a0f6c247840d076a24a435e428580fe1f244fc880f0b56018440189eb0f520ab4441880d132a182413189e900fe1f244f7838d0c660bc42e6899702fa0a1413d81690395265608c83891329220e40789e90c6e1c2c403830700fe264c0428883023e049c08c86c9071a14f412e880510ba145a441c6ab100a02142b5811f11060baa4fdc537098527ae2d5880309c6006c03b89eb101a098c30481d303a205a40b0800f07ae10441d685c091071aa4355880b100a079c42e88830a2527ae4fc880f1006138c03d830705ce189c40588ef03de07b40f383bf0076130c23a89ea93f3200c37f86db0dba15c44da822f13c527de2b486e293eb045c076814e93db006c0a584e50159247640184cd106a13543d4801b12392736313880a938727b42e549218e16201a2f8c80d07ab098c349407f85860a5c0ca819911ca01fc26685f1100620d426984d50ff21ea403a801b1386052c00780af00760f542488413037a0e34470c30500bd17c6266807d010602043d4803b001e136c1f088070aba130a03fc07f10060b0c14b819d101205f449087f90be2238431989de91c30b0c14b817d033a20244728083033200ec470880f032a020400789f50b9a16cc4e649f585860a5c0ca88e50102003c0cc8083007606744048641139b202c215861c92430b0c14b819d101217a41618297033a202403f880303322394041803b0b5605f4470880f0b9a18cc161829703322394041803b033a202431b880d04c61824249869491c315c44fb489d8db61b7423a85d1824e00ea03fc89d101e0b0c14b819d101205f4472806100fe1fe42f883c7139a14dc37186330ba101fe44e880f05860a5c0ce819911ca01fc2f288370e06098c1ca8921023200ea03fc89d101e0b0c14b819d101206540cc817d11ca01844fa811f024e)) (q (ReplayFast.packedGroup 6 0x1dac0a481430e72238440586a913360ccc049428989361692049c26b1216202c48c88090b6622342e685cb07420a241e2884300aa024a485c65311fb194401d48e18d2e1a4c24d8495038a00b401d81df042122760dd880d04c6107c164808f0c660c1c1c9876b0d2e167435e41bb81121fe420f82c9011e06ec18388e1100e189c40587398d7a14cc0e3c1e705cd06ee20f82c90e22023c31986370c6a20244058739038e06ec2ed4739860e1dac30f86bd03ce14ca20fc41f100e023c44e808f13c5107e047841f13cd14d64d78032883f02243fc808f090e107c341823f13c5107e04487f909ae121c2be8711011e18cc31a880b083e097430e83070d7a0e4407c844b10ba14d220fc3950256107a388c08f00fe1f2404487f9101e1c4440388bd1006134c39c82c912161ea239cc08f101e1c444038307071e0e4412b81430e7200ea388c711011e15f4379880d04c60c1c1c782c90ed51c46407808f00fe1f2404487f90e220b243d484dd11fa201c45e88031217242c25188050ab21b72485c9550a6e1b7247ec0890ff2203c38882c90f52137403f87c90542023c135896d003e15f4470880d04c623f44018069051e05f43b582f104f605a40e6860510120f1c4e148fd8dba26fc2b889b491c315f42438683047e0c1c3b54711811e01fc3e48089054a1c4440388bd1006238444ec25d11392386135838f072a0bc40a5827b0f52007c0b48069142a07223abc3c712e91c4604487f9011e0c1c1c78391047e098c095871110191ce62b186dc8e23135c24386830b1a18cc29b86de811f023c504438b8b920a2a19bc227044a0a2a097c5450d99023e03f87c901121fe41c582a105921ea413589ff011e200c034828f02fa1c2c03484dd0dca201c19b85410c6618dc25f890b1011023e4ff80890ff20e2c16487a900fe1f241c2870b09ba1b9440389d5090e09ac15086330c7e18dc31e86351012202c20f812f00661ce43cd87570e22176c2ec817d077e0a3c04783f48e23202413582a1035e06fc2f183bf07ea023c048828f04fe05b40c8438b81121fe437f88e110061c4438584d3101e1b9440384870a820c1c341858d047e0e2a388c70b0e211e76074827c8e231bfc4078635101618dc40486330dca02243fc88e11006134c3888807090e1504183858d02560e3412e82e70c3a07bc2ec89dd0f39238637f880f0e220c1c385880713aa18cc31b86351012202c2ec85db07ce0f9415689d911071cd401d47118dca02243fc86ff101e0c1c385880709ae121c3888683047e0e34095858d0a8227aa388c0890ff2135c24383070c6618dc31a880910161c4440185410b1a04ac1c6825d037a0b9c30e81ef13ba178c3cec3a907d11c4631b88090c6a202c31980890ff2135c243841f02561c441c647358d820ba220fc58d0b1e14dc29e851d100a144c28b841f0c3d1cc6012878d0e611c8e2a484a309711c4612b81bd0bc60f9c1f2803b0c3e0ba40f786c18196003a04ac11d0729022603f87c906ce06bc1f6808905420b243d4826b11061c4440788e109aa01a41468331066601644aa84a3100a02544be86e911fa201a04ac08905921ea403f87c904d6220c0d7836707da0a84388880f11c201a426a828d051e05f4198833300b20254406860904c618cc4b586c113e627f4404409589aa1b9c493897c80b315042a780330e761cd43ca879d0eaa1c8c00c8095012e016409e492789aa25ac40486071329238604482c911062794404860711c220341318926910f1ba44038307110e0e4a493ca1107261dac443c49d13e6050c493888691c30224150807f0f9206bc1b383ed05921ea44418711101e1b9c183880313ca202430383df11c227a43b584df132527a60dd85de93cb0224164888313d220341318609142227943b549e9900623840d7836700fe1f241f6808905420b243d488830e22203c373830713da137c4f449ed86ce1ea4388880f100e27ae4ea880293d323bc1df8993932627ec36449938d5625be4028555098523860d7836700fe1f241f6808905420b243d488830e22203c319896b10120f7c30385e111c206ec349880c92d718cc31b880d0e2b098c30486928e2309ac4b6871509aa01a414787110519250e4a180068ed7282c1c9471180d21b6c36e853712aa12fc25284a709462014430866b10121dac1e6800710861c44082879d012e1c8c00c471584d625b440186db0dba157c2b985710ad2201c39b89b5100a202c109865d0cd61abc40688090de616cc4b7818b111a25ac2e584a9000e1c6438a879b0f3e1d943bc83cf08fe1a0c0ff824a91771474289488381120a8403f87c90dca09ac16487a9117627a426a8069051e0a344c986ff1106203a4c9c17d00d218cc37f880f0d8e12fc1df85c9132527a64f48a088ee71e6c3b949e9900622ec04483850dfe203c470870b100e27564c788050c4e202c17381ed03ce280442e8513083e145a470c6330c6e236440448bb81120a8403f87c90dca09ac16487a90c0e1824404880d0b5622ec26a8069051a1bfc40788ef0c6e25f436284b10d4d22ee304880d0c0e2024044807f070a0b24401870b100e1bfc40788ef0c6e0efc45d8a0113d6132a45dc62710161dc60f682e6828b1e7c3b8408981120514506489d860e0a1629986bc8023004404b4145811201fc3e48145095e) (q (ReplayFast.packedGroup 6 0x278e13689e294171edc15b88050d9a1b2431981711352271417882d5082a202a504c51f0e2d105630e84150d79280631b84fc93ff0efc4c649fd89561c624f7c31b0d99105620a89ee93f718c4012879293e7189c3e049c582e20adc4e289a893df147428249ed80fa13122dcc5b913d712a435341818306060442049e98a3e12042c349e784920dba4f2c07d0531278e17c816f82de09ea4eec80b12a220324ebc32b0519275641f86290e2d271636686c90c8618a431582fb13870cbc196872a935f16b43534851817221424d6c7450e5926562d585ad1012197c405499384da1a9a4b6c96d0175207e35686b3103d25ee3a4898292eb1d4c09d496d8e9e20fa4b5c2b70f6d258e15b82a50f6525762bc87c88f0b0bcc3c249498d5a0d7a4a2c1e10c4124ae2b885730075249e242847f0e55248616080130369247611a823902cd06860d085e2920f07bc30f490588da1872477c6030bb11e6e2d9894886bf0d7c3cd47c786360cac3e3435f8d9a15e41af48e18af21f4c4a887d08f3f048c069479b8fae24043e2457986561b322bac579006e15d23cac08105311e4601480d28f1b1a9c2e784b5051d1e1613682af12c50a9e18a82a706dd1dfe09c82bb06ed1dbe1398315054e21a23adc33b116502261148088804b1dbc01240078ede001a019c78d00651c763c6871c8e5f1e54397471f8f2a1c7a38dc7950e351c663cd87188e931e6c3a447458f361d12393c79b0e4d1d0e3cf87908e7b1e7c3bf473b8f3e1d6a399c79f0e8512b63c284ac80671cf4019472f8e7600ca012c73300491cb639680248e3f1cbc01240078e3e001a38ec71d000d1c6e38d80068e331c6400348bb8dee257244ec5ab1389221e158894491071bac482484b8d5a241a2e9c5b30ba51dae38186e08e731c2c49544fd8d5a212a0b1c20702c50e1622489ac81130814134407f82720ac41b84069803602b202cc059067a0cfc01d808900d201fc13189190c0a1a6423285d880ff01641a0880f101a1b9c406806900b20cec3e48341101e0cf419f803b062601fc403826b054a0e1418986330c6a202c2fe88050d561b34145854902fa200c20fc3e70bc506ee2d2859f029613aa03fc80d00d201641a0880f067a0cfc01d807f06261b2c4cd86ab083d01fe3198635101617f440286ab037501a6044805906761f241a0880f067a0cfc01d8313101201fc13180690e720de43748807092a25ec374880704d6275c34d86970d7a071448585290422202c40281d50d52220436884fd11191ce6034807f04c6202404480590682203c19e833f00761ba44038495060e0e5c34d86970d7a052c304888908ea14a42cd87a90ff2201426184dd100617c61e3872280d301fc0448069100e016419e833f007612541318341101e0c4c4bd838480d3202402c833b0f920d0440783130bd216ac13582a5051a01842f885cb0d9e0efc25b853700d117c640480590682203c19e833f007618cc32085f110161aac388c8050bfb10b430e45f1901201641a0880f067a0cfc01d86330c82202c0ddc31311be1b340dd880289cf11d42338698870f1a4c234869a80ff01641a0880f101a1b9c03f8807101201641a0880f101a18dc19e833f00760c4c1c2c6cb0d9e266c35585371016201421685290a2501fe404880d00b20d04407833b0f920c4c03f40898e1202220e0c9090bb50226490880d00b202243728341101e0cf419f803b06260e143fc84d7070e139c0e08a1889cf263c4cd841f900a202c1ecc42d0cc218720e0c05906260cf419f803b0682203c37280890ff2135c1c3838106fe18cc0e085e2870f0efc1f388030a82285c46f41c180b20d0440787f909ae15f419d87c9067a0cfc01d831303820e1c40184e70a82237c4d2869d12aa1ea21c3c635101618cc18983870d9a06ee29e81ba870f18d440586ab0d8620144b98567085a22ea1c2c3dd0c0e2864367899b0a82202c401866111b1022638480888377201421688b505ca1892044c80900b20d04407880d0dca0cec3e483130e16201c03fc6370bd20a9447786cf132e0efc29b854100c201a6265880280b30224388838700b21b9404485e50bf217cc3fc880d1162221c407405980b21fe42fc808880b30c1c0448711070a0e1c0348393011201fc3e481bb07b20a8416487a90cf219543268919101e202c491811d0d5201641ef84ca87b301a41c78711011101a63848679011101661f68367035e200c48e806912fa154402c83310d950e2600d80ae870f20242f48088870b02242f28385070e1fe42fe85f0870f0c1c04485e5070e098c1ec8388870f0e1404485e507b2107a1c2c089070a098c40683870bfa1fe21c3c0890bca1ce41c2838707b11ce61c28263071320dc044438581120e143fc85fd14110e1604485e50e720e141c489ef0cf11ce639c80890bca0f662ed819b07b11ce60448709106d06ee04481bb0e23098c33cc5f3101906ee04481bb0c66179434986791019107e2f28693106d06ee0dd8a0887b3176c2ec82ad07ba0f6444141bb8cf20222047c12305d1022603f87c9011e1c4404486e70dd220344038263060e09ac1c986bd0292050c29485930b361ce4174880501aa202c355804f0b5a131435380938946200a044c711011e01fc3e480890ff2107c15082c90f5213740dd880d04c6227418383930256) (ReplayFast.packedGroup 6 0xb141c8481f941a0adc136880502e2285c13f82f105f6014c50c4751809a1ab436685790d9218f43a880210eab200c3e48065096a1ea23a8c6ad0d9218f431b86330d9a0cb419785790ff220244c184d302ba01943a48964896b052c2708960827b294c52c813d101a013425a87508e731ce429482b50a2e050c069804f11951d4629b880309be130c1df83df131a202225ac54904430adc4028529044106d60da81b3042e093a110ca25142d04f652c880d009a04f411042b58a5215542d142218d5a1b342bc8313056e1ea43e4814b058a285c1788390827b1ab436686c90c7a019615a893b13c6293a020c2b700ca295c020409989c227b2020c2b70d5a09b43fa831b05e6278c49c827d05b60b6446086cb02d6043402080db044200cc397883f12861d843a881dd0b7202f2032c2b70d5a15f41688099027a1fa403287a50d9a15e4364835f06260cbc19686330c6e18f43f8872f0e9605741df84b50fda138403e829f034a13142b08a26896b134c51f415d8c22176209ec31b14a9019635689ef0fd21b342bc86c9065e0cb431e8a470e5e1d2c3aa806481331ab44f787f480cb17fc15b826d0026137449d881f027a120c04b809907ea019425a816b0d4e05740d94a59809a1c2c529c2b714a6295e52b8a550fd5295e18d87ea94ab0bcc4f34a53856e1fd41798a1694a3137c4244a4f8c5a270a4b9c31b12e529362e586a10971292e31f86ca947718b438b4a378e4e1cb2026c04d101d28462c381070b1d2826058851a93bb04dc074858893b700fc03849d58ee60eca4b9c6ad0d9925961df8a3e92bb128c353481f856a24ec51d474588d610ca09dc13b0a2510f63a2805a886f082430f43a3890a161a072c4cf090e2594072858c8133004c04c809700aa01ca120c503086e14220bfc64313a904ee091851881c304ec397875481b3163421e8588812306942f1406580ca250c25286a7074612e2026c807103e013450887b70d5a1b3418d832d065e1b2404882b5100a1fac26d8709141a203431e893b148e1c5c493851f0b0d024635686cd06361b2440287eb056e1c24406863d148e283404885211411024635685790f921b2431b88090f5225cc3fc8091145220d2048c6ad0d9a0cb419786c90c7a1cbc3aa831b04da05fc07082fb04f9013640f8091009a1edc35686cd06360cb419786c904820ad43f58a0d0e12203431e893b01b220fa3cec6331499090635686cd06360cb419783130d9215e413687a90f921fac15b8709058a203431e872f0eaa279441a8a0d02fe0bec3ce417f8276249c2c6404d8f6e150c2a285370a3a1ab4136804d056a283412085170fd602c449d8709101a05fc36582df0c6618d40ea89da82ff291c06cc4450e2d01362a085430a8a14dc28e86ad04da1ea440182b7141a090428b87eb01620134384880d01b21f2419584fd118a0cdc16f863502fe20fc39d81dc81b301f426284e30042036213cc2f305b5036603e82c5014e0e044f240918d5a207c048895d0f6e150c2a284ef0d5a09b406c82b50f92283419584fd04821fac49d828d118a0cdc384806302fe20fc406874f0e7618d405e81dd05bd03662a085430a8a09b43e482b7065613f44bd828d007e256a048c81f01b202443db86ad0d9a0c6c196832f056a1fac26d8a0d0e12203449d8a3681231edc2a1854509de1ab413682b509b6283412087eb0e1220342ff893b13ba1b2c31a863f107e249c3a7873b0b1e256c15a826d00aa024405e82db05be09e40ee8159036527762a18545065a14d43a9493b84da0bec49d47538c5a1ca206cc7b70d5a207c52586cd0d920cbc196831b0c661ea43f58709101a27744b9863d0c6e1fe429a880914521d4c41a826d0b1204ec17d80d905ba29360ea861e94971ab440f85370a8a150c2a087a910060adc03e84c50482133427187eb00421fe41628709101a121c2c7812b014e0134524c6b50a2d291e197832d107d291608e857a93af09cc4eb4975888e127a070c4570b1214d407089749487202431b880c8213042402380bc948316ac2f685c0935b26b402d4a3f897e12e4024806e947b00fc25384ba9477278c38b46178c2e077251cc17d11d111762a7845c88af150c22b4a37924e161a46cc60311b128d61ef85e2946716c42d78942903f207c4034a31863628b2517c16503e122a614686cd00c222a2516c2f300fd28ae3fb83150fa928a603e88f389c623ca513c3e70075289617886bc94471af428b8a2185e202c416d497b851a0cdc4bd807088af115c2c34a1f8c6e1fc23afc0bd0ebe077250ec5ad1029286e0f2861e938b0bcc0988370903f207c356880e903f271440f4619823a0e4a21cc4390c312716407826d0f6e0adc0b885fb142e0bc417982fb05f21fac13f8053138a15142a18a190d9613f4189832d0f9220fc29a87170ec618b440686bd0a5e217433b8261049e0e4c1c781b1058a05f40a78923053d286631989d51432202a4eac64513a9271615b817104da09fc0298a1705e61fac17889c50d92202c3198a198d7a217430e861f0a1e10b4217820503c20794007803b12460142120c26d06360bcc1204a1782e226a2120c27d05b60dbc03f837100820364120805b0e8a260a50ac46d0709207e40f880694270f7c301864d0bb1282e31a84fc903f203c40f8a0b142314f44024a0d856e)))) (q (q (ReplayFast.packedGroup 6 0x144c07985ea811f04a40474b3b8472069a49ac00b00120eec0158178899f133c49a4b398dde0c8436741f18c46187411a81f0966f0c5459ac2a913092cce11981f0966311ac1d484308a5714ac28b4b2f801a10ac0f9488f8c0e223a596c081053d17ae08f85ea964b04a45924b2b81920bb2594c1e70c3d2c9e2ae8adc94b3182452c4b258242145a591c70d07a9120e24183b107e12c8632d86d892af255c14f4b1f84aa1a5a58ec9e1053d235e130839685a70b4c299432d865a235a4bac46312e92c6e093812905312c661028264962f06644964b15834a176a576c64115d90f1e2d583c68897112c2194b1382e21ed2588c51b0a2603cc06945eb809e034a2f3c6dd11121b620a9c5eb0bce200207ac463088e1282055c15102a603d400d80aa961f08cc30f4b0d86ae2c1a585c5711613199436c4b078cce1b6a582c23b0ce12b761ed84c2878f0f1c2f585ca88231044209844d07752226092888883a7006c0e94a59803607424d0c083098919be13989a080831afc020466d8cda00e43374a318df22b720b5c1af02d5273e37c8a5891c31ab4470494985a2252247ac6ad139d1bb637688f482df0abc0b745ff8dea17fa4a6c6f1146116e635785b8920b11d448249218c0224822d9c5b312992b4e32c8ad2894b1aac25245798d5a15e24e8c6ad13a12c0e32f85e294af0b0c52b4a2f846228ba574c46b15d11e6602787989237246c01d4aa7809e2a9a580c32b118925c61518970928304c44a04aff86a20a5a57ec5430c7a2a1257dc00b01a52be62a188f6952b134454a488b911610320cac195052d252e18a894a8a231444174421986e20ddc10c824c95ef09ac1474af58dfe0d6a579c34712592bc618986ca93fb021c4fe4aef888a10fc2c74aed8b562bae2f6887e92271bc429e891295d30ea41f54ae78d9a12ee08784ba848f090c1234ae580a601840544ae382ca0bba570c2c313a52b7e2178512837f178c2ec81bf0c212b7653d858c95b707fc1b74ad9853e06fc14c4ad781a20bb2280c5010c2a1b2256ac0d10a31256e15b895a950b1b9c36449fd85362a1414c496d895227f2085c0ed01a9037e28485010216037c4b64ad38c0a2b460cd85da959f0d2c36e4acd8dfe2b2e3358ac986921b6a563c70904c61a6a562c49d0e1a16a24d0c32b09fa26841454ac38d661a9a123c2470e552b0635585490d912afe07880d2957b18cc2f140f981f2053a55dc2a512e12ae60ac8190956f154419286ce897b12f422d84ba956b0b0c19d89d2956705b4137827e9563020c14c4aaf8cc6294a556c65f0db52aae37d86da9553193430e4aa7823e021a552c54912a12a8e30288e285030bf40b982809543020c14f49d9835208e44ec4a9b89462a6a54fc64113352a761d785af0b812a6e2a484ba95330d4436d48b98d5622e254bc6fb0db92a56251853909752a4e21686510c392a462898a8f88ea1872546c6650ada1b8a083c105020e1b32545c6e30d0a1b72544c2c500fa2392543c3510dc52a1611b81a8950709c43534a818e060d1c36d4a7f844629fa0aac15b02aa09ea53fc21706dd29f62c78a7b8d020dda53cc4870d0505be17e816e83fb0bf413d81fd06dd17860cd85e094ef1bdc53ac2ff026e0dc2539c1ed05dd28de51b801494e3116c2e54a6f84d60a8c1464a6d89c21312535c23b06c529a60f6835305dd01b613582a3063e01b41464a678c6a266a110c6cd11820882199c6430a690446199828d02221b32532c2e7046207ca3b4c33300ce0a32180c3010e3e1da248bc709122d298e067851b0c360bba512ca2504f5298618382e6938b0c644e2432f8d5a0cbc09748f58c7a23d252fc37501c60dba52ec6fd0db1296e27184c494b31a0c1b5858e94af06641a1829c94ab05cc17e827a866f0cc419b86ca94a707b430f49878d5a261a09ac1350b1d291e2b18878947716bc2d88712854f09241534a1982420d6a50bc11d02a128361e583cd10810876174820905dd076e10e815903b517fe12485ff0d05278e146864b063e14d24e1c11d029925961a882e692c3145c28d80fd089600b2465c5b104de1a9a40fc5710cd21b8a3ccc11f01091d5622d8113107d192e1468223051d015602a827104f912962a588f6882f19342ed4415894a250a17cc2b7142d0b562a586c88483126c2d4416b8082013415b816b142e1c1c15b831b06560c4c13682f105f60be412081710bf609fc02a86bd0a5220142a58a47138628cc22185c082d70adc020804d02d6285a169c2610d2d09063d487c90fd61c1c465416b8d5a1b2416982d505f20bec196832f0cee09b43aa8415148e270c390879904821a8425584a9128605ac0af81810c96105c2228504882b1ab4364863305aa0bc4321880b0e0e105239cc5550e711d56178880508b31c1c22c41f985b2055c0fc81dc8ea30e44115820d04cd1cfe121836e876f0fe41d283b68aa7189c40a42218e7e154a09ec3a908d60fa2032c6c912a218dc41440418f6e013409e8041027a2964406804d0ea2008403286110d5a1fe440f86cb09fa1d542a58220903f17fc2a7863308be18dc40f854d056e283450b883f05f628ea40fc2b70a6e0b444018809100a05c439c85db09c205f44c587a88a9f1ab41968a4a80cb15242a78551103e0adc35686cb062613f43e48a1700ca0bc43d488cb8296) (q (ReplayFast.packedGroup 6 0x1941d685e512520de41dc8405080618241dd8933005214642f580b102460e0438385a90d7a2bec17883830532203c4b1822c880f0cac3e4422d845a26a44e881710f650e061dc860301e626c430483ad0bca203c116804d0dd225a43dd43799266144a172c7ab09a61e9a148c1a5053d08b61bc87e282ef1f8c18d87f281e701945458aab10c103be07786370c6a20a2077c82b0c8220ba032c065178e03bc1d38623161e20f4172851b02520e02077cb9f178e0e9c03280ef10ba03cc0a8c1e70c4503ce03280ef10ba0c24297852908a20ef43048603080e10144428bc7074a0e9c00683ad01e6054419e8237007611d40bb851b05ca1a3a0a8c30917961794116844d06c60034005834f02a2017c5d182cf13f908b6119822d05211a3e347821106c21a2423b803a97970d4c1aa803b0ada196c23b40f3825203ca226c44d06c6049409484c8889b0d3c22684c2979315a42614bc7925203ba5e2cb0f03ce187c311842d0ce52efe092803a977b142c30e84750ce51456005842f0a292eee37586e70fe92ede405880f153e20221aec03706b92ec602687d89377059c00749058fb20104407438188ea00ea032c06501de0e042858bb902521b5e482803a87032eec0774361847626ea1aec03906c903ce01b8121070a146a032c0ef08a20eb449983f9110a24a41de800b080a101c079851b0bca1b5c09485370a522174032803b06c211d41c0823784c22602032c52f0a5221742f2823b046e08b42f18bbf0c1a0dfc11d82370bc608b4119806506ba227c148cbbd0421019629b823b046e04a401c857b0bc608b45e0831306860544263895f052207240b48bb100ca2eda5dfc6b50d2d1b5e094885d0dae15b401d88d3046608b42f189b10d7608440b485c0977724a4499800b0a2b146c079c0f30242034a077c0ef126614545dc8a9100752ee611d861c8dab21ac36a8512975f00ec2368ad49753134c3fc427984da09e25d1c0a9052202ba589c03906b51b561d3800e889b159c01d437996262e82043c04f010d0ac6201844d093d03be07789330a260de436a86e50a6e0c4c158484d906216b45d4437997761af2158c80f0d9a0686354880a81df24cc28a888501de06841b08ba30f2200ec20282b10a2614dc23a837907032f041898bb906ff0dfc37386e910490dfe41986f3104d0dee3f186270fc90de6384898106f61af20d0c9330a2a213401d40ef910a0fe449981a1007200d411d8237045a14642898791080a101c5d78bbf0686260415880ef0af50ac638586bd06fa16a2077c5e30c1a03bc35e82b106f20722077c37f070203ba5dfc0351266146457d86e50a262ebc5e087910a6e08b411d888506260eb45df8bb8978703c42f54bc197821ab435487e297831f9c3588830977f179434b86030c121b9438389b1009a2c4c2e04baf806a0d2436a8afb8d7a271c0788afb077503be263804f0f3203bc057479187720ef40058790910b100c22683bc87f30fe41d283b883d307a40b341ab86aa00ea0d0cbaf035600341d6893307720fe42898129110a00ec0d08129007607a446989a30bca059c5dec169136217025ddc2e10a312ee63668b68976f2e844184bb5974a20aa587c23b161d2ebe00683bb126600a45d74bb38e1a1a5a5d7cbaf0a2b04a40908514975f00245d740ef81de034a3d6c8210fc21fc451687ac97631f943fa8825145a1ec20d5c1ab006e24cc004800d077600a45d7c0d30a312e8e499851883572e8c00683ad0bca0eec49983b9005611343018609134600e428c851305ca14dc2b68475035605ec0b341ab93620c4c0d5833b04ca1a5c3728ba917561b3c3208bad92d21efa5d5c9690f792ea64b487c2974f20842a08812974b189c4144ba39266268c5cf4ba18b5a17025cfc80b173b189c40645538aa6205a5cdc30b00592e6601682af884e18720d9c171055e06ca194c5e913bd0c9e1938329107d09063868240972f095c1a18394972b098c30281d09727128c29c84d109712e4632f86e2946f04dc09c8a368edb189c3e943398eda0ce2428c0b510a1279e37a82bd13cd2e3e2af88a0971b01d41674b8b82460bbc047820903e52dee0d2829f16f613040d04295852a178a5c4c07d058a0a72555c65d15552e1e0cc829e970b0d5c5c1c35900752e060ce888e96ff0f940074b7d81062d7a5bdcb79165a2d7c5b8800e96f30d645504b7787ce2dd61a6834f00752dce0418345053d2dc61f285e296df0b0c4574b6b833a0b0c3028b6a96db227c35e4b6b91122b825b4cb671065221623a812911092d9e313883096cb198c330803a96c71fdc37a883296c308fc34b498b8ae6020c2eb84ca84d303dc0a6420b8fda1bdc40841cf83a2073c105826885830b044c54b5f8cd219ac01d43338c8a0cca5aec605158d1a3e347821096b7145c28980c9084e00b20e3c309038d22f637e88bc938716a44e1859e8fbb1ac435787dc96b307ac01d4b5786fa1b5c2d24b558cd61b6a5a9c31b05b11a3634685a2860b0c14181802c96a30c2c184802c969f0cec14b4b4d8d9623043cb4adb84062b6a5a5c653007523f630e8623046a23f25a4c5e90bf61ef25a3c2e705d2079c5a2c0c900592d0e0b9820304f5257e163895e8563083c0bc4055856201525a0c4c30996138c04248898536177c44485da967f11bc59ec51b112e) (ReplayFast.packedGroup 6 0x18ac111845b0d5205ac0b8841a8eeb1dd41d94145828a0eca20dc7550b8218a439d873d0736076c20d8880904f1ea426e87f88f8f1f644c387ea8f3b16d42e547918f220ffe26583ff09891e460408083001e2d642168a8f16210fce390878307e5123616c879d0d950fce1f983f5087612323b8c0ef0d951b562b68b208d1b10bc1d5861d08e62f3a2d1c3d707550c0e18182ad17b110262d284090b451a261f584c28cdb2c3c3b84429952610a41898b0f0d9600ec31981250c3a14ae57484ca885307c401d80cf14c614ac10e8b9883e3194c529413b867a04ea079c429007501961d681f100ca03cc5c88a8b173d0eee01d80cf0a3503ce1d680f308a214a41de860306fe0eb40798451077a181c29483bb1761101627e87c8877703cc42e83ad08a224cc1de81510c062e7a1dcc4c309c226621d6c0f303e20194422893301e611441dd81f10a3614bc00583ad01a600dc1dc8bcf173d0ee649980f308a20eec0f8851b001614bc1d680d3022e00d401b8529077a217403286090772259c41e88530d1208241c983b687730ef430488850cea08dc1dbc46717610eb649980f308a207c428d885d110a0edc032830902a2033c1d6860d0cda11dc01d825107710eb649980f308a221740a883bd075a179430489b109a617021d2c7c714550bae40384870ff10b8e2d588fe85630c1417542558de61fd20f8c25503e22e7a12ac0f30a5214bc42e86d5074a114403282b105c61b4c12a879108ce1a3420283bc8f2307c415880f308a217941de86030c1214dc1d68baa8d1b1c2444f8393071e245404d84c685c70ac4079852910ba143422880650d1a1b94233889f04c20e4c1718a44856303cc294885d0ada15bc37d82b10076197458f468d877a182410e8bb083e31b5400680f30a1614dc2288065107a214c54787ab0d1a00ec2b78127023a1e440f88209040a209c5e783bd0c0e2ec4372839308cd21363ec86ad0d91209e4b3864d07260ef4233860903520a7c1c0479183ce217236ac92901e51b4e2b3856b00751a362ab855b00750e9e1738229071d077e18281df005904ee12d839281e703cc1d3813b0a251966161896312590e1634685a0827703cc1d3800b075a0e1428c813b03d22afc35e87910cb22e7a342c7f30c4e1fd232cc6e50a6e179437d86030c122f045a2884c876b1fe426b880682ef05dc364438581e60e9c0328519027603241c286e50d7a0c1c224856d0db600ec33583b48a232eec5b1446788ce1bac37487ee88cf209c37b87f68893203c1ecc6eb0fd50e1607983a703d204ec03283850ada00ec5558b9e876b2aac305860d076a00b418482510d7a1b4c1dc438581e60e9c0f48b9f01e6112401583a7110a07a409d83a5001a01941ec860508ce0e1432c85e304561adc34b4385860e1adc1c244d382e21eda233c6bd0d0a29942f1444981e60e9c0f483bd173e180c1ecc0f3074e07a429b880f04a7202c35489510d91077e0ef82528773077c5ea8210870b00ec13282e388ce11d434b41e982762a443d5803a81e707a407982e307b20e140f4893115220ee45e7861d0da61af21dcc06501e614444984385870a03cc0f482e385c611245a8438583d21af41dd844912cd0b8e28c82e30c4507a607986d5173e0e143728931142a04ec35e8309060e0ee4442860902f607a401c847504ca1a5a1c2cb9f09a60e1231ac13704310e1631a853707b20e141d685e5175721344d88b450d522eb25a2c9b10d9217045d581710c821efa31ac0f30daa01945a24385973e03cc1c280cf00ca18d42b68aab007518d60328634968b2f6c5a246d581e61b5450a8bdd95aa003a5a2c5130a2e11245a243d981e601945ee83d9155e2f7c0f7803b019e0bba5efc0f3001e24cc56a49319262144a5eecb9f0c060ee220ac83f094e10525edc1e306120b9a5ecc1e302cd2f5e32089aa97ab06e411e41bb8e1a06ea5e9c7f106421f3a48ec6270fe507a601d81e9123a08ac34b419f8076067c0f44bd190121edc4058aed0f9107a60f4803a979f18743d58672979b069414b49798f562a444bc47bd8f7a1e143f84bcb8fe20c543e74bc78c6e261a26ac6ad12e6287c36442e585ca137426a87fa9747202c4a8c641101105de36681770c822e8a470c8e112a21f8a5e1c04f001d28ae51587e697471f8418d87f0971b0c843eb495192a21f92548c42d1521094e129821096b32d644dd4a8f885a2a3a50fca1f0fe913262aa851717861322116c037045a15ac28b4afb93fa156c116851693fb10b42ab85129377187c42c89ba870b145c28c856d0709255641087af91fe1ff2165c2cb03911e7e4aa87ae83ff07fc341421f900613543d441dd85ba0b6c10f81dc818f00ec063879e92c706f41c644cf9012200c40384cf0ff12526063800e928b1fd418a87d290c321843e443818fb2252440740f3870203ca025c04b001d0e0649489330702144a430c3150fd5215e37988568edb1db43e840f381e62e7a3d5c61d046a188a3d0c2a505721e823cfc79f00590e0649483bb126600a401583808f4f199c4a2422d806a19cc116479f8cce1a3e0f0861e8c6b1b8c289846f0709134e30483b881e724a40798933027623f2226c7d706421f12201cb590c3d0e0628c879f001207c2116c0c3019a08b40164379853e0a5c5c6800e845b286c00740f381e6))) (q (ReplayFast.packedGroup 6 0x1f142068321167216544cb83fd096e1f6a025c0ad015e00ec02e804b03d626ea0b5c16b00750786032868d13fa25e4213802d15f6022410881c583c200ea0dcc0870c1a01d40b181b9038a2a4430f86330ce619b430c41c38fea0eb40e1825100521a34548848d15f61f942b5c66d007509463fa8979091a109c3f2802d03ce022410841c382d2058c0e189390fca2b5c429800f165607944d1802c80eb021c305860d10ba1a1c03a8309041a188c16382510ad5188e00d81c9101a094451c87f1130e1f82128c78b101901d6343808710ba182c306801b0da61d543c5808903ca084403a81c9058e15aa03ac0870da6019434685290c1618342f2817d001e08c40d68bbd0f2201d456c831313be2e9c36740898112094430f862308de19ca3c5c633143e18dc30f87e103aa1ab4179826d16a51d563fa8743891a1f92369c85d0a5a2f143a1448d8d5a0c6c179826d09191a1e043885d0c1a058c0dc81c5041e187c311863308de143c33982ed0c332c3c14b856b91ea1f62293c4971265148e077882b0fea20bc35488830d91133e4418bd6895b00943c58522883707bc0b343fd89be130a1c2c3fd09850e0e3d187a5178e1ec216ec27d056f011402d42af8e121af2043c087101d02f616c82dd063202f211bc2af046d08ce094861882d72cac064815984660ba2043c1590dd2201c043816b02b21b942aa85570ab60e1420d82f1060e227c24d82b70c1e00ec13183610d2e216449689b9095a052c1c1801f0f4227e40e444ad84c609041ca82c909d50ade17886090f6e1f6426982b71351106e0ac86e502d61af21ddc6ad1325021e0ac86e9100e05ac0ac86e5070a145c289808715d21af4183889f061e17ac24d84cb0375021e28b80b1093a10242cf814b0286137c35e808705e20c1c1c1837d05321f644e887c887570c3435e438587b2056211bc41b005a08dc35e42af8d7a0c2401385170bd6082456f89511526187c1f586870ca6132c2d2859f00760504275423781e2145a0b5c1590dd214a44034159901208dc157816b046e26c430481af0bca13bc0ac42af97ae202a0acc1a10ff2202c3208158846f0e140b58237101218241d586890c120eac1dd86c90c660abc3ec897310fa1faa1d5c5ab0bca0eec03284ad0a4e1a74267856b12a60eac3aa86530da50eae21383ab17b91d5630e842f001e2ebc0f68b5115ad149e36486cd0c660c4c3a181c710e512b6383841b09032d4435e43bb90ba142c0a8868913121b2211bc38502d6182411b86ad07761f6211bc2370d9a0c4c1dd8513084e1f645228579095908de1dd86890d9218cc293852910ba14b411b4385870a05aa11bc2371526127a214c2f305660dba1c2c53700ca18242f28429070a17943048065085214dc2408a1b174d12062f285370c12286c3fe84810d860b8c401448189021d52520c26d0fb5288e13687de8ffb1fec2a087fc8eab14dc1dd8754890314dc50d80650c1217942408541100d286e294870708361af4549851701e200b4104861f0d0e194c2d28839822e00ea1c2c4cd05ca20e4294870708360e142cf814702821a1c24a868f805a1a3c01d4429901214dc1dd84290d131ab43ec44298a6e0eec34484af085212043aac513084e1d5429b83bb0d8e145c05887d904da09e451187090fd512063fc85370b560eec29683ab09021d5636583130fb2291427e84ad8fd61d543e4448190ba184c319845f0c92286c403854510ba07dc2d5867709de1cbc39087930fb2003c01e826d0d4e12b41d783c107e212043184755913e0b0c48b43bb8776258c184825f03ce079456b800e885314a438389fd0d7a2b7c28b83eb01e2132c21485ea8d1313341da852913fa2b7c34445278fb225cc3f5441b8936149a0acc79b0b662a7c111845b0eaa0f0408989830e761cf4449893f02b2063c195841a92a72a4c01d865308050eae2178953075507960ba81e5042127ee00a83f693df0b240a583969347109c4d143bb885e2a4c0f883ba90e700a45cc477f8192145a2d1c8730c4108a632383cd0b95060e21785a282df1dfc02d416b9012060c0b5860f0f6e08a403284990c2619dc4f7869f0d5a1f64269816f056e1fac44f8b4706260cec43487c882df0af413d816f14820bfc22189fa93df12644f787eb0e12227c35e804d10ba1f640f381510a1e0bb24f7c9ef0fb21b3418987428933109c24c852d08a521f63848b6c8e872d1c0e38b9a845314a4383849d12a21af4293855b0aae227c5a586970c3e08a41068264830705ac307853712a2060c3a1804d0fc1060e29b895103061d0c02687b48e87258c0f38309152619b443e82ec830717940c1853712a2184c33b88070a86151441f8743009a134c3ec8a4112c6110c0fb8630948b0c4c18d87d9038e258a50ac13909b62bba4ccc1c710b9149e03285268307060c32489de92cf079c0164527884e149c229496390ba2d6a4a8c5290e0e127435e84090b3e03dc27285170a26045c213889f029924ce2138452926304dc2c748838c821aa419485b3153e220c22d8323022600cc4c187590ef6063c1d0815b0d4d0e8622d84b107420f3a0b5c16b101524a618386bc82d705ac404491589ca221608b80ed81da0532422c49d09be167a41ec26b0d4d05ae2f2879b153e190435486c90b6626c4277816a883718ac0ed416b8f6e) (q (ReplayFast.packedGroup 6 0x1b941c0422d90f22e0c54b41e18096030c3728145038605ac105804b01861b940a289b10bca08b411b81e10c66255447f86f70fd105ae43c816a828b051418840fb81f61eda1c0c38115161b545c140af87fe02ba202c3851609100637f86dc85af20a43f987d10ede1efa10aca5d0a521bf4289846f160a1b72061c06501862e7a0b3c0371625030e03280c30c19031e294840914ba199433388390a2d030e02580c70cca199c06186ff019b061436e40c38096031c3338665042a145c56f8513084e186c01d8b2501861adc36e40c3818603340168167001d085602586670cca217435a86bb0dba0c4c20089b90fb20b5c3f5410186de0dc410a81010ebd10065c186dc85af10a41798939047e05a410881d50c36282416b40d38dfe1b62063c04b0db21b8c35a861d0a2e2b7c4278b25084e031c20180d287ff00dc01a8670875b1c1448f43898e0a2b3a1c2c473167d07961ed8bc8837b19942fe417584e62cda056c11b024a02b20b3c17502ce06f40f2438384ba0e3208cc11905310e061ab8a8a856b0d4c55541b98df606e2155c6b1132505162ac870308b214a444f8a5d1516126c5ab406580960514032428780760d245554185869600ea0a2c7030daa05ac2b782b5028905ae3818a8b0db20d2c15a40fb85560614139878c80cb012c0b582870ade15b403282b5137e03ec36d4287809605ac0328a8b06aa1b5415a86d883eb173c14386a680cb0194025816b03ea1564188c529045907d60fa860905970b2c3ec42e38f0a1eda165c7b70f0a1faa0fac04b02d6183c0fa856d0ade0ad40f086db0fb20c4c35e89c7093e1fac34b823f08510ad632e803a83eb012c0b5860f00ca08b442e825f03ea1f62128c80910060b8c3fc4237806e00e432d835b0dbd07d611686d50db22a2c32e852d10ba00ec090851b086600340fa86bb042205a449c87ea845b1b5436c8a8b0cba1af44e38513164a03cc21941c38ad203b436a8a8b0cba070c01d42098cba07ae1ab86da83d309b415982f3138a1a9c0aa8414838715a409281210a360ffc2954147920e003a069c94901a501960a380650c12012c327816b03861b5436c86db0ade254c0f086bd0c3e082459941e190ba14b412f849f0d2d070e02585590a5208da0dcc64f0db1060e21781e882d71bec02541478096217c37d835301f5051636d834900750196025864f028a019442e885f0c3e2c944a98b3280cb0514307806500961bec24c885d09010516025864f0df61b5436c86db0ade051428584370d7905165dc803a81f70d5436a803a81db15a436c40af869615bc36f408980ee003a043c63b0cf6284441f404b901e021c02586e71019012e043804b173d01d626d88068097202403280870c1601d405780870c161834025806500ea0224076889f0d7a1c2c07d40ed81da02be21380af126503b6076870f0d7a20345a8814481db087c0768b510386051631b87c681db16ac3468a9115f603b43aa8637131a23a40be81450d920e0426a803b0d3a1f6c5878956828b1f641dd848d09621fb2076c68d15f62a442b5408980ea012c043860b0c1a0224076842712f103b603280ed030608b444f8a91028e203431b81451522145c1ff89f50f3200ec5878658828f227c2b540ed8e16149c26f86bd16a21ce2044c0870c1601940c180750096022438786bd101a25e431b8427045a2d4407681458a6e2132076c51707fe013c55f408980ca060c293855509be2bec28b80ed070a168203ac04b010e18342948075011203ee0a3880c811314a43698383100e1fac4a687d880eb2174043860b0c1a1794257808904ba01d4205880d0c6e016442688e902fa18dc07d816903920b0c20287d881f7263422d85ab07da1704316839b079e03d60a287788113012c043860b0d0e1b4c4068075081623a40be80890a6e13543ec4089810e1b4c305806503062174306879101120b2a03ac08700ea159c2858bce80eb021c30580750802130a03ac0870c162034294852d01f5012e40481e1139a0784043860d0c16012c03a80f509c6051e31b880700b2200c3ec85410d5a2a1207ac14703c2021c306860b009601d400d806512f203d44ff840c828f0784043860d0c16012c03a82c9003614b442e825d11d205ac0be80f50942072423481630c4103ee4c6816b077e281c25040af891e2f3a03ac2c9003614a4385814b09ca102415a85570ab626945cb803a8097021c02589b10c160fb430681af0bca148c5d280870bca18340d7860b07da012c4d88523123a06bc2f283ed099e202a025c087015e078402580750c16183400d8a9112f203d42138b511012051c51c81b9062203dc07880fb12c20e2445f812709c615ea0dcc20f041a07220a3c63700360b1c0b588f509c61f5c3ef87c50fb6150459c40af810e182c27281e1009601d4306801b0bca01942938b51101218dc0f58311028e03ec05780a9058e018447a87d703721f120f5c6370b56083410788e9131a05f41df81c909920b1c47a87d70fb61f1411483cb064221d44cf41e1810e20320e1c7f50a4e2d443a1404b80ea021c025870f0d7906e6190899e809701d4043860b0c1a070c0dc804a82d717942d58637075a222a025c1e1028e00a4272801b0bca019435e868d13fa2bec0b5804b05420b1c0f587f1091a1f820f5c5ab0c6e172c47a83bf0fae) (ReplayFast.packedGroup 6 0x18020d3c8ed101105d60a38065002202bc01d8b9107ae1232057c14700ca004401d80af024a04843438896815f051c0328011007627dc54b8671015e2df44c5889703462cb45bf40af828e2a5c36e86ff015e05d422580b10d0a0dec40586b104f20c543b6417580ca00444fb8147152e19c436e803b07ca229c08f8a48817b258c0f3830915ae214c0d58a03001d02be0328147017a00ea03cc165034d004605781bd0021012e40387eb145a1ea2008c803106a02bc0a381b900ca05d41088837035a0f34319804b12fe201c01d88090fd60d644ef899504a205f42e583bf07c60a7c14b806100f20a8427487a9002210421f1c6dd0d6a2b7a1e6c14700ca0f8a108cb83172105d605782110cbe051c0dc81ad00ca20dc32f86330fb21f2401d8809132a172c1e681750fd60d2c20042118422051c0698065035a0d6c203c6d907af1ad459243bd8b021a0a1aac66506a906b60d680ae86ab10b44b181e70c4106b60328147035a199443d8a63007506b60a3806506aa1b8c01d842d0b4505860e981610359087639687290e320f5c035864a817b0874067800d089502be0328147017a1bfc057880d0dba0d2c43c803a815f19dc2a98065077a051c05e86ff0cee02bc41b803b08aa2e9431386dd062625fc3e883e90fc609cc37f86d90c66149c152898487d31bfc30640bd939a02f40a38065045b08b440643e397061b8a05ec80b100627341de814709de201c40489b10fd620343e482a904d60f8c3ec86b1062a23143b782ab05e6101c0fe8429031a093405e876287c72a5c43c887a87af14d4389806b0979059e1398166877b051c4508b9e81e71b64079800f032e178c23582f58d6a144a079c0f3077a0f8a15ac5f30d7507a62f985f91001002e00582b480cb051c0328b9f0cce07a2032c8a100c90ad61eb8b4083d32c3c37140658cba01940f44211828e1b8a0f4c6fb137a07a20bac52702e907a632e86fb0dbd070e17a871682cf1ac44d741478ade15b401d8167028e1bfc24c414782ce12840b38569038620d4403880d101220dc29b82130ad2200c0a387d90fd607a415982f304da24e413e89c5147a05b450641e9900614dc52684b90c721a7435081e90b9d070e0b381470fb208441df81c284231fac3338b03012205f43e48861055223120e1c1670cce176c29b8569106a200c25f806102ce12dc0a3869b0fb21fac2b4856d0f92218415488c502fa2c0c0c183e90c0e0b2a0b3c1c302ce08445cf41c3959a059e2b481c3100502f63a686a5094e059c0ec80bc83871ae415a8b9f0cee201c40589b10fd61f64358826d0d4e09b415982f304fa24e43c2862b0882070c3b1870e856b0ad45cf470f82720862370c5e90bf21ffa35ccb9f0d720ad416542e385c61f6235cc6050d711b562d682aa8bc3181c2f042eb85d62032369c0f907251a1e343851a86ab0d5437146bb8bf61f022edc5db0c3d0d5e1ab8b868d0f11ac1d4844a80d30b2403444418b5a1a1c155443b888210ec2c3460195be145c1f5811f112d08460328210871b197456442118cba1c0c30041b784ba0e340db82108d7319ac56843e387c600ea34ac25f0d29051633481448d370d5c148468d954e0a7a343c16d02cd19ce2b688da8cb3198c568421d819e0d5410e445186a62d5210ec03504390ef622883bc8c6b08140f9462588e211d42ec421d843a0bba2edc231046a176a311c1e305d90f8e1f1884681e700e401b80f30a25186e2ef88590bb11866237846b0bb118361a086dc8c03096c34940f784b60d0c07b40c3818620220acc15905d908be34d8691045e09922d0c4c3098a2ba42d045fd851a275c5c645b794de1faa225c51b0896145a2d0c7990a3505ee107817a8b2b1ae45a8842715a903de1ca838f01ee053a2b9c5ef14f1087610e81f28ad70c7412183748a57121c12386828a4f0f2c3ce452386aa1b72285c50b0b191456098858c8a171b3c1b5868289b724c438b44d585fe29f2008c1390021133e13583211669051e0a380d114d1051e33381ed028e10bc31244c98cce294a25bc50b0f4e2172250cb0f155512661a48b0686330c6413c448f8dee285222cc35708b10b0630082c0886f04a421b448d8cbe2ab446e86d90ae6116a241c6d90ac61b6c094845b961e00ea1dcc3e507710e9e19e83a688b319ac5bd4437806a2e2a169c70d05a506262db8188882b14bc3bf440d8d5622aa205c5f5090510262b48b3c880f0acc53b41478cce051a1c4c5650711101628a8ade87ff069451343a585a20e921d5c70907550e062ac8a5c84ab0e0412a411780722cba085c1170215074e16481d2831318ec0c485cc85af18ec53f85cc846f18e441f420b8646192436741c3894e24e4179826d0dee0acc17c8b4302da059c3a087630c6a016a0c2c9b10d4d05ae3bb880282cf129c4a3414582ce1b8a07dc00b0109031e20387d88187202c320880e8097012c06186e501f606e40a280c70c1505160dc838104aa034c20086670cca061207dc16b0c1a030c37289b1009605140e1816b0bca08dc188820b05ae03ec3de42d78fbe1bdc3eb40fb85ae1ac407d87c886231b8443c8185152d05ae061804b02d6182410a831087031bd437b882484ab09543f7431190ae20320b5c16b0c15078636c84050db905ae02580c30dca051411b816b03c2208437b87f0846f))))) (q (q (q (ReplayFast.packedGroup 6 0x1234327885f161e04a41ad45018c921402295c3251395142e31f850186461b2a260c139119d07de29b84c103ed11360088bc081570b1c27180aa84cf1bf41338b0d082e1b720c8c75903210c9e29a8174839f09cc38c894313060c9c0e74127824e2d921c8c6f90a550cb6378850a85431aa428041538b56054a10ac6ad0659035637882a0818b135c10a400f818a003a040c081001d017602e800e81a30344007403d807a003a004c00901a90d663828b0d08990bde49584c2847b07b411e4267961a0d6417b41838cb2060a102c795032a003a0c1c03b0cc2246a085c4df1221013e19d8a610eb60c1c1d3838f0722099c10288e5032a013c00781f3021626640c140ad80fa02b208dc1370b1903e61cb838f023603e2057c6dd11b602bc0d545538abe1b62274c5711641065e0cb888e89a3166c18644bf8a62227a12dc25b13010a7604e829c818f031c40744bd8f0a1f0a25bc037006a19d2246ca47091a08245c144a184da1ed2028c051001d12365558417152d04a636d81290db111ce13687e688e31f743f186b3103903de01a80f688df0824226446b883a1b6a186c533061a235a226c91f07121132234c14b08c713942d441d783ae1762226c5630075112e5858b0d136e00ea220c12902b9107e3778986882f158c20b441d88ea057220bc5650075105623885d0882316ac2d88190859700dc165440f90b6187a204c661083d101e094803a86c70d345394249849217dc0d8412185da0b9c0908362880b07bc17644018b6a27aa1fdc3e503c3130c2ae84c703c2130a1f4c6250c350f8e29e880687af0cfc173425f867e00ea0e5c4cb098a0f7c27640cb825226ca05fc60504c6072a014c64d0c0a00a4349825904be1a4430f861d088e118c016803b082e17645178b3116a2023c20a402987821f54302864d0e121fdc30f861d15a6105c2ec861902fa065c1d4800f007600a40158a2f01961adc13582a905d20c4c14540298c0a193430f861d082e17640cb8ad30c3200ec014817d07821f5438487f7055200b459489c10fcd00a61d4800f0052009c05f8b31145e14bc2ca886c87ab126c34843cd8c9a18141ea43c1833a181420b43a58e16227c1c8438587ba23ba1c0c7051595099e102826686f715e425989d686ab271c35e411d82da0004559827b01ce26b2055c01b13da01f44af811d01550d2e36482270d990c4616488b6860313442c442f78076158c58442f58faa2b043e542cb80720d8a0a9c1530b990a8629e8972840709fc13d80e704060c02143c01307e5095e357888c845f1abc353422d8946152406f84b9073e107210ac6f311f1084638586bc841f098c38688c8840f12cc36841f7957a1b220f2c4df118d078626081270c35075e59d85de83a723cc46c807b1231074629e86ab0d91073e0eb82d883870bdc0e141bd901e00444f88802837328ac1d2844c836f126c11741ad83322bca0cdc7e5131a1f820bcc8f5089a1b2a0bac62d10cd051e1e083c5108104961cd83ce815b27b414d82990ac2157446940a7824e057202fc01b0592051c1318b9503a600ec09f8175004e081c10781b7072e02b409280a700be24d40bc85d707f61a520bcc40f0d1623ba0bac01b04c60b245ca81d3032e05e20b0c2c9003605840e8415d8aee00442bd41478336095c0e8414593a60674444410588d211d42d34103898a01ec01d40ed8642266a069c5ad1079027e08281030519004606981bd013e00442ac80ed0dba00ec0a2801081a7027c0a380d3002215640ae8215148e00ea0aec14701a619cc01d41478022156436e81458a522c92076c0110ab20e0411d86dc81a700442ac809f015e034c32e838081a700442ac8214815f19ac36c409f8dfa0042042c1d905b1004600886e5010a02bc188809e815f02142b6856f050e027e00888070de62032042c01100ef201c37b87ea80cb262c5bc4011815e00440a3887900ca01dc332842d116a213c546835501a6102428e885d14320efc1ed83e703ee0ed441b8807045a1fac17587f90596163c1fa840b035e28da03bc0af0022051c43c8077010a25fc04f838503c227dc18982f508d6225c03e804b0fb1027e0a38085015e0d4454386dd08de0bd2042c077015e00440a38879006e0194042838503c22bd44fb408580ee02bc01b8011028e021404f83db112e2d043cc886b0a361ad423780ec813f13b42d04085815e004404284e303c902160a380af002221e43b680850626027c44b8061133d027e0a3847308d60bd436c4085815e00440a3887900ee20dc30583e9136201944fb863308e62ed42e68897098621fc0be809f0142073c4f987be80ef02bc008881f07ce19a444b82950022051c05783e7112e19cc37f803700ca051403b80850d6a21aa079c5b70f9101de1f384c3112e19a443c803700ee138c079815c817b01d43d440af828e0044032803b015e02f40d6840502ea049444b83eb04a20efc1ac834b037220dc150863304210a860a380650076101c0d6c01113ee18cc0a380af02ea06e4032803b106e06b40418897034f0efc0d341ad815e051c008840100ca02f401d81ad114e01ec3ec8861009506b60ba80af028e06e441b801113ee18cc2008065017a00ec1df81ad0422094603d8a5a842308444768bcb0f59084647687e0835b05d40578011028e1b74032803b0d6a) (ReplayFast.packedGroup 6 0xf96217880483af109c402400d801a0f940eb421d8d460872116c6ab0459051e377814680ff1bdc03f443d8de219620e7c6b1039d0f5e355868685ab1aa416a4177889a05da1bbc6ab06ed0e6e1a3843c81fb03f443740ed8dd603b2055c0ab106903d61cd80f4806b0f5c01a44718d5611c2097c6f1025d1406375850089a31bbc285448d8de214521a1c59909a10c36385830c80bf181c02f41ab86862c5a091c1ab024511be381846e83df137c593400f83de003a232c6fb091900a61ad80288413082449543eb8a262012163c51b1009066615987ea81130264300819901110a6e2658465124a0faa044c07d058e0a6a028c08900a111b614b82c3009907360e682c9003d093656d824c815702f405583b486b71bec1ad864f10ee16dc236435b8b021c040d5835a843b16bc2d8821c875b151c3394117882e0eb202ec1170c3d014602e80508db31a7c154828a8d17294c01d45098d56142207cc0f90d79192637186ba83d70d1c34586dd03d60a5c11c892a83d71b640f5892a802300444024617826e1922282c6170a3e1412032c45900c9076e3b081da8de722e440146c580d628ca26cc73714d50aee26c82ba86ef129434342a3848e0a8c1bb856b05fa1caa2bfc5090afe141a360c2b314a9196634f82ff14ea09f436289dc8a4b03642c4872901d20bfc13e448b82e2256c1ffc27b01cf039c0ba43a58b0e046c37941b7941a09c41d241a38bd216ac1598b4315b605cc13886c70b82250c1cd88ec80e7122c2c3811b0a49015617f888700aa01ca051c07d13da132c1f28b7713ca0a7c0d180a30cb21b041ff4043808606da000c8c104e6011c000897a8de71114394443b87b600ea1d9c43b07651b96138871889cf098c30284e68dc72b3449540dd9572037236fc99d133d1aee37f8acd11b60332204c19d081215b4570460d8626097c1a0c9090811048e38483070682048c54b45d7860e1bfc1a0860d02471b6c20e812310c5092e0ff824a871b088c19a400b80160222084c70302120e3449541098e062b3c08444a792ca2a1c0f6892a88431bec45841478c6e1a7c351826f04e2142c0a385ca874b129c35342898e1a0a24108433d93ae1da40318842822f003c30e40c18e1a1aea007c1ed03ce030401d8421022e003a0a4c70b113e0e941c781490bad097e19e825e86931c141a446bb85a61af235cc60101311ade38f87890a49196e54b8879170910de1a8865b083a029c09184368d6b20b4008881a867300cc19c469b8b5a2572235c5ab12b908962d588eb044a197221ec46b123d10de21b8ae3053d06360c6831d0515027e18f809f06e107f626f83df0c06253c1fd8081098d01fe154826b04fa07f44cf807f0e5a00fc21e43018a720c02120c24104211a5613880ba8d270c843e441b7807e0a32015c02b036d19ae30f8b190d2d13a64df84e91369116622c892a80cb019434986e280cb19a4335806500751a4e5c2829587ce0a54265468b8dba2c6c235468788e20d2c41f468587661702244ca5f091200943c142318c3e01e611880788577004c15d4675877e23b20c8c71d032119ce20089848ce30bc40b6827a800f1a8c13782710b82001c3ba466794be05d2332c63d107d0cfe19f890a86630cc4525446d8db611b430e465d9306224c0c74211913e084232cc29300a102a604480a88c97243c48c8b150075192609882468c4b00e4161856d0f1d188602480708c3718a4101461993c20a6a30bc5090a0a25b4290872c884b109430e460b8b5620222fbca0b102907ee34b836104c9060e303818282131c0c27485f6808f09cc27e85790656275c19b811108be25ec0198049008e1d8435389d105be07ec30b40dd85b20b7c06e81088c0315742b0803a89cb052c27245f78ed600ea209c3df09be104a1f4c60707be138c1f445b78db21b6c587892a8b43168401d41219752200a060c1ef03ce1b040608425005900d601a80370b6e04822fac53706262e422cac49509ce167a1c5c6cd0d9e1a7c1c541ab8e0216544df865b0355179e13182c914b1003e007802c8ba30a5c2e8829e870f1c341c345df8d521b322eec08316c9049e1f285e30986049c26345db96ca178a2cec1430b3a242c5d945d784ba00b21a4c6db0db20d2420b45818e020e2448584990b0117461638aa68b9f2abc01d45cd88fe14ec2c343d185f6077207ac0f507a116ee03e829f034a00ec27085a0857704e415d80968b6f2dd417342d588e214d419982d48b6b181c47145a38d5618f416a447b8a76147c23d8586815f1bf405741ab882e06aa11bc63b046d114611d8bbe86a71b6c36c8353082d02be0578451082d06ae0d586dc825f0c9409745a18ac22682112c5cf044a172a2cdc5e70985165638089bf0b03105c36c424d849a0dd22bdc605033a17721c2c657070915de03088868ae31a4c1c3867484eb09d42dd449f858e15c21f4c4c7098601ec1f4444f889e127a2b8c07d115d13962728ac48adf1544573456d86860d1401d456987ce130a26dc5870b1210fc4a040878c7219ec26d80868acb23dc3238a70815b13840564563854a09ac088454d8c8e2252238c54d064a1b32188c14b0e1a0c42056c2c501590e06382838108e111b623684408a2b151428a43918bea0e4431f83268ab3052c162839488e3105c46d838900751136226847086b7)) (q (ReplayFast.packedGroup 6 0x43413c412d8c7a15d431681c313ce04b4044c7b701121ea21f0c6330c6e20243e481c10d5618fc31e83e10d9a14d429b80a30f520afc316859102590c6631b88090c66200c45c81c10c3a04f4482819d0bc5070659482650a2a144c34540e38c6e20243fc863d055210a425780e30fb21ab4139866f02220efc2ba800109ba102c18c40e38c6e2024257863f0c7a18cc59483e1130614d4449847d0d5609ac0e084ab0c5a25ec096867d02ea038c1ba41c185161a9c0e08411035e184223ec50b04c910a61548637101218cc40188b908021f64356827313ae0dec29586a700d628cc2ba44019652099428a85130b9d0996217826503ae0f945a8802d04560324202421b843610a21f0c0ff08e2142c21782750a2e0b7c0eb80c90d1d0c660e1812c856f28cc35342758a1609920e7c80b101a2a94401409f862a02d2042c31505e609d404f807f095612a423d8085039d09be13786e4816f1acc05b831882af0c5c39f40b585e609b435984010d4e24e413e827905b212ac27f80b509ee055c45d871b0e8e0ada1e8c26d12da21443ae83d10e5907fe26b81ff0c76121c31683e108a10eb63f2881710561f4c25d86b307590e8e28f83a2826b121c09c856b08fa04d213ac2f3013e01fc13a85b908f609f4537803f039d11464a0858f0b1a14842284135826a1634228c717056504d6290813484ef17cc2e0827714610ece2f9862f04d606343538401078a147c29084f509ee1cb4282877302da0ecc2e043c58b12161c2e6848512810e1e1e28387026223ea043c53502ea18b40438a75026e0bfc53d89ce831317cc13584010d4e12ac0c484508b230bfc0ba4301826e1484180406f8e462a6c1df806100de15ec14c808b059d06de46581b68007000c1cf80de88671aac1a586c90a8e18ac219451982da25b2287c58901b21ada26dc1d70aba1462219c6430e52148426d440f8f7212844ae4365889a15243f688150fb62874179831b055613fc1b242cb8abe103a0f1c6b30fb100d60168b5103c600d4173850b059610cc1f5447d88fa14ec2c645078c561ca2099c83306361f92096c36f06e204b409944bb928a1f92234cac10d9214f4408403583c6188c01a800888571a7c3528506838b242c30e861f08560712228c8431139113e29c853d1031103e2cd84c487c316ac31c8894870f044c25d41338266091a159c53f107d01fe1598a7500fd0df62e882e8844f1b3432182270ade0cd21b2ca4105b61f6a16fc42d07d507660ec82de86230f9430e425d8c0a098c1888b23070e2464228856114d905860a5825d02c20c421b0c70906fa0d741b286bd089e0d82034c13f00d10546207815085631c2c12e84bf08d2125c44f415183ce054412f850f05610c161838305155e198412f83e0820713840814305955e241c30e842d07ca075c12f803b060a1cd22bac63f0cc90a9615287c88ae7198438845678ace18722b4c61d1652159e0eb802c82071804081455d819e242c02e405f80be1c522adc3070a19092e243824b0ae51436385842f0d79101e2ae856880f71324495406980f6138c0344285885a144c1f5425d8e1627bc12e82848473075c1f541618e1a227c18384bf09360d741b084070511038657e832f0a9e038202fc5e70c12098c11c81610cae017a231c70b0a6616a214ec0c90a310a5e12f82e884cb10bc1f54259979a1432115c0d10a2d083624e86970d220834304826481371c1c24e83610456232434b8239013508ae383849d06c20964115809b893a1c1c14f8297059e026c231411f823e0a7a134c03b12320242052c5a50b3e09a4052829c807300e424a86570d2e1a44106860504c9155e35c88268aab0264413454786960b52286cab1007510e638686bd0a66164c2c882d304c211d42b68392886f033c28a851687c3151c01d43a987521d12078c50b07d6145c07885eb119a132c1d48ae907ce10ca0e6ca210a2d02fe13181cd017d0c0e21a83e1087109462948302801727b4262825100150f860ea8b5105cd0e9e37d865b086e2a621a6c33b05ce2d3c1d3838f055a18d2181c51b0059077e09788c1107d058e38483070a5e298417485290a36058c067850d005a077c1818261007603441c7839307c2053c04d84ca800b20fc39e86a90b5a220449f8005073e16cc2e985ed0cb90a46051807d0522120a0d2cad3069a069416782968a8f033c174452f8e1224a2277c4ed0985120e50284270075110e04181ca87eb256410c4295970a19a422c829487e3197c37e8482851f018403d828f16be24321e7c67d0ccd0c9e24384d70dea031408d8131064d0f1631d86390dea14d4317867b074906261e787790efa250c0c4872084131bec104865a83ff121c26b86f50bfe1a0c12181ff078a13bc29f89830e4e0fc430b8139088627ea1f8c58f15de148412341ff890e1bd4341824303fe17fc26b83f507e2110c51b80c50b1e14fc29d85210e5513be243858d13d2185a21fc43f0d050876350821c828f17bc0a3411d84de047202ec90700b9048e0848122801313bc004443189de10c2296c4ef0ae9146628c88048a2f145c40240d181a22012294c52f1009143e28788048a1b143440240c981922012067c0cf1009108e21188048a3714b440245158ab62012289c5571009142e2aa8804885f14a4402442d885a2012213c5671009) (q (ReplayFast.packedGroup 6 0x224383842f011a142c28b8099110a169424d80a501e21af2052c42f0e0e1202046c7eb011a00d4375842f02ee14dc22685170fb202c418d82788137030c3e3408d885e022401a80290e0e056c35e8b51013602343f987f10fda1fa432085e90ead023624d86eb011900ae307802a813710bc38386bd16a2126c0ad818f0a26026c01d408d901620240618329135605f429b851705c2029201ac089006a00a201cc419085500d63f580350dd61f6417982f90f8e1edc3198aa2806b00d4168857d10161fac375819900720c4c1928323011a07f43fc85f90c560b5405987b709a62a74314872905fe09ec4ac86a504de03a44c1854b054102ce302819d1542192a046c3230dd61aac40184a30a9226ac315862905421854321817501be02cc28440398dd61aac2e186770afa00e425781fd0ff217e423886cb1182177c3198645130614dc551877b01321edc2698a9d07a6209c14387a880731bac37940358e0e10bc0ad891915461af41848b51007205ec24d802b033e09a40fd85d507f20de421184528053203c3f58089024a00a40688035054a184c33b814d037226e43e486eb0d5602340bc88c108e214042fe828b1306062c2e485c70b8a25b40fa414d8f92034435582a5064202a637587070d9618cc5948533015100a60448029006902363758471066e2d3201ac80f011a00d43f586eb03722eda046c03503720494044880f011a1f2433b87eb05521bac2e1844d02f20d7c4608471029a1a8c19b85ad16990536226880b0fb2191413989830d4e25b427f81d8811b1c1c217850b04ea145c1aa83a9011a130a01ac80f006a0f643f587c906422eda068c707085e142c13a8517108a2ba44b7808d899613843cc40358112049401a83d90afa1f243f583210d5619dc36588c10d9a11c4319853711b21aac15284af10161fe407986450bf216b413586df00c2260c35383bf098a1d244b68049099a01c4559808d07e500d60448707085e142c0ad85170772032406880350936167c2d284e1029904962248125101e02244dc81b90d121b3429b86f30e0e10bc35e81cd0fb104964078089024a06dc35581a0836f1c1c21784db0901068604481250e0e06840db831317a6071c29986bd16a2136c3e4832104d611ac3f641b7824a1b3436585370c662ca437982648343022409280298c9a187c0ea8197037206843fb8029097a1f9a0d0c6890fd626e40cdc8a30fb1065e3268707155e2ca429986bd16a2126c1ea86050cd5064e2d6826b045d063e2cf85a5122a145a0adc42f086d0496224880f0fd6068409281b906be14dc1b2842f0fb2145c0588278824b1fac3498089054a1fac0d086cb0c661bcc383842f01531af41788b5106de126c5b0401b803602a2044c19901121faa071c2d102a61aac2d186cb150a044c1c640898112203a048c0910326198c3004089824a02245cf80e3101a056c34484df031e107c5428537032626440cd4193812217740f2418f8c660244521415b8d1214441af81790a6e29445214125901e2e7c071815301120514288880d031e064c14186ab09a2168c23884af07da290c4c1877b1126182c40488e7131a0554092896902b5064e3558a430325063e5cf80e302a61aac0448511031e02443198af104b102461ef8091037d063e0448b9f01c6065c1ef851102a61aac0c7863303271a4c365418f8462178a0a2c4df0bca20dc1ef81e081c7038c40741338c0e0512071c18f0a221f1c3f58a43031e200c28880e3173e18cc3448089026615d40cc87d9120a064c2da87c8832709cc1bd894b0d8a1a9a099c0e30b861a2430987e50266086c5a6418f83261faa0adc15b031d064e0c9880d173e02241f685110afa19e440181990c5e2b0455b81470c1620242e583290452149c26781b70d3e055419182430d0610fc24441558a6a122c32e859102a906de54284d1096206da0c9c80d173e022428886330c6e18f431f8803101206640a386ab0a92128c4658471120200cc3e48759032616d40e0c7b709a609220dfc60114a1065e1ef84df14a2065c30385610c020fec26385e11786020411a8a6b05dd05d63548729095a15242a34153885e09d423e850b0a2e0b7c1f2830903ce033c01d80d105ce08ec2014147885e051a044c089101d051e0e1840081131fac044831b101a2e7c28881750fb206fc1908323064a0c4c3e48199028e096430f81c103da155a0a3c62f0ff207a4404860b0a9a054c0a3862d107e14d424587170cba0bfc0aa42598cc6198412c803b0b760b3c041885483831f240e3862f095e11f435585a30d921cbc29a85370e9602643d480550ea505d62888b9f101a0224192831b064206fc319863d064614d4397874b095e1f643e4861f03da180404c88270f5201540ba41bf86420c6c1898121038206fa0e1c6630cc20a640e141bf8ff2200c3e383c7158206fc40482bf0cc6198414cc5150075070609083130c6618dc0dfc8030fb21f2440481c10e462a6c1df8061037e0a62044c511173e022418c87c70d961b3c3558537085e09d428b82df03ae003c0678b5108b60b9a18cc7f910060f1c3e386cf1582202429b82bf885e070c59482648387198c330812d8076033c28b4089901a2e7c2888088821b04f41f540e38aa225cc3ec408981c61f2418c83e10fb2043409682bd057e0222086c9730d5a) (ReplayFast.packedGroup 6 0x2f441a807d076a0fb405587eb00ea2d2423888070a7a10340e8834b06261edc404864713060a7c393817d002e06ca001c80f000a00a42338035000200cc0cc88070fd61aac29e86c906961034309867708e203540018457117616241eb8797026e0da43a787330b56011435282dc808b140c34a86a6800714f435585210a3e000c35284f709ea1b042828717023a13041eb40038a3e148406a87d908e21aac29e86c90696103414180451012182c25283770d4e1ccc38b827105020bf4001824502dd011618986130cee170c1e08aaf0f2e1edc269845508ba233c2fd803b10060dac04188d5036100ce00080290096203a000c7eb101e00d400280010066012418d87d8806700d40028001009200a423388070fb2014440486ad0c261b342a185450a0200cc3b0804480a30f0402640498aba012428d84da80930d8c5a882e905da0d3c0f3803b005a10b4294829c8057023428b85290059000600280350cee00a42338049076a20d44078a130fd600043e4880f064200a401a80050332157402483b5106a284c40780bd0cee119c40387c9101209ac0c6828d10d22d0c01586cf0c660c4448380510ad1012640780350cee00a4233805500021fac34980290092201c34f869d000a00d42ae805508ce066433b87c9101203cc4348adb031a29d4015850f07161b3c0988139097218cc323897b0622241c01e402b8a6e150c2a0854500561cbc21a848f0e962d4403882c7080a0f9401e404980aa00a42338199100e04bc3e488090c160c84481850115b62be41358a6f14ea1a9c36581df00921c5c247897a80ab00d4002864d0c3e075402a87eb0f920c8413587d90d5a066a02ac005006a193430e81d70622157455789070ad22d4417488c30a5208aa015c5430a8a0152000c8070fd61f24404832105521f643e386ad0af21dbc4258215065e117c0008535005501be17685290a36259a025c8070fd6244c3e4402b82721d8c1264005901e1fac0158005101600a423384710d560d2c36486430e5e1d2c5eb85ad12021b341898633006a201c40487c900de012c03981390f5228a43fc89e9086501ce06c843280df1f2435588351006128c541806e805700a4002802b08ce094a015c7eb00560014014846710161aa448087c900e6202c35480350052119c4b986cd0fb20c4c04d80a280e7200c014883508ce1aa448087c9006a19dc4b986c9069614ac46f87d90c860ccc39783130f021e1c3a58073033202ca039c5f90bf601cc3db8435033a2d441be40b386661d8c32186330f92170c33b862b074a02cc51f83bf0af6134c0bf8ba100460fbc07a40b3827222ec28780eb01d20fd204dc291034a120a002c02907c60012025c0bd14520ed2002c7eb009600ac2a285430052119c40588090186026c19482d101da266c191862b0066076c0024055806625043b3824c80971fac059802b0a8a150c2a0853700960152051c0a3039606940418919007623641f384ee80ab00a4233880b0d5216b436587c706260c8c190872f0a6a1f243a580a30f5202f418180550a0d012e059802b0a8a150c2a08537006a00a436186c70c66119c40585ad0c8a1cbc3a580f102021f641db849f0095040607880a30f52072c46c8aa300c21fe415d87b681e303cc3e4806104d6072c353808b0c41036e4eb800100c2022c0e540b3805602662a08802811b146c11c40358fd600d441b8029101e119c40380b3101a06644048099011a18b43178329131a1f240be83bf01b61b2410586cf0d3e0c4c1928155053e11fc03e80bd0659036e29b85430a8a132c432806100fa1ea409c8887048e1cac19183748167203c5218035806a1faa054cb290ace14a418580c90a2e05642414035901a00ac5cf8029101e119c33c80350f8e02343e4809903a22abc2b984830076028c2214099906a200c2a08ab7150a1b3c19683230c5a11fc0cc883f0c5e10f438b408d86420aa459c86ed0a8a18b453a82a3048e0ef201ac80d005600a44078467006a02343e4863f0c7a18cc04c83b50ff20bac246862f0c5a19f41c889410236163c36380eb06e502665c08a350f6e05f415e81c0811b00a4233880f005600d431f863d0c660c84154808d076a0bac2468535079d02361ef8a35126e02260be81c0806b18fc31e883510061504317862d0cf625042c6402b900e00a64078089006a00ac014404584da0bcc0fc89388007260c41f86eb0d56232c2f486c103460894001826e8057184c3f586eb0332023430580450fd6066401584cd0e0e06dc0f886ab01520c4c0e385330d7a2d44185849b138616a42cf81410c02242c1068120805706643f586eb0c260234305802b008b1a243ec831b04da0bcc49c897307762b6c13c82d904fa05b402284ff01b60402015c1990fd61bac04688090bd2182c309870705a206dc0f886ab08e2129428080a90a6a20fc4c183130ec61cf40e385330d7a0bc45a8802b0d4e146413d402b893610d43f5867704e209bc11688030c0221142d287f9005604ac54e81af04020862046c7eb032e0f041714035901e1fac04680350dd6026a046c7eb01661bac014808d0d5600d44d8880b1012030c2f489ab0a6e02643d4862b0b662edc28083bf06260b541fe84cb06061ca44138576816700d404686eb1016030c4018549135502960908809100617c43fc408d8052)))) (q (q (ReplayFast.packedGroup 6 0x1c8c319863f066a0efc49b80408033024c37385a30d560cc4355826b0ac61a9c41f8a330032200a011c2a50afa051c4dc86890fb21f2400dc6e70a9e0444195857909fa275c110857500d612cc15b4017901a00043858b670eda0a943738015089a26e400b87d906f617da00ac9290001002e28a808d0421000e407800b101a005400187d90f921b9c19586f2803301ac54d40158dce0a940a387d90f9215e433785370219002e5b4880d0dce073c152880d0dce000c470876d0a6e1f641f5813d0cdd000e000870b1251000602480010332000c00580bd106a1fac055820900fa134c3db880d127209243ec817d134d002e02481990016000c141800100221afc40387eb00ee182c40485e9002a1a7435281bd095612a43608209101a189c0ff880b0036006409b852114ea0bfc2c485cd05ae09ec27f8033067205b439d81dc8037004407f853f026202dc39b85250fb2129c33887128033000400887eb0d7e06f4104880d0c4e1a9436084a90d3a17a400c87d9127202d418b816d12da0f4423d898280330004104880d0c5a1c5c00c40158016182c0248003000200541ad820910160e9c15587d8802b002c40485e90c16012403b87eb100e066400182830002004435f880d002a04dc2908a7505fe16242e682d70a7e0ce43598992802b000402481990006002c40387eb00ee203400888090bd218bc0ff801510062e7c00d869f00aa18b438b801901fe1cdc5438907094e24ac1788b5113921094269808106ad00661a887eb0e4a08dc4ef817d15fe0a7c030807d0f520b3c09c8097035e006200dc80d002220242f4862f002a200c5cf860b119601cc353899304e2006c07f802f006214fc098873704ee0364253872905e21c4c1b8839d01bd006e465862d0e521c5c3a68713046e02ec4ef88ed07920e7c12385350afe088c1ba40158c5e20242f480110a722a545c98301070e01841e589df0c5a05f4396826f134e0152005c00100060054024800a802b1afc03281bc801706643f580010016203437d835b0caa2a6440586d50fb1002e4038011139a002c58183bf1726200c14a84591721002e0be819d0381000e02480010052000c3e4826b00ea0ed43f58835017a13341ad8255033200444038679101a18bc012860b1012063400584ab095200d401f8015004604dc08e896d1286260c019801a806b1a7427884f709ea111408e850480171fac1ad82550cf2066413584cd017a20d41da802510120634305880d0c5e201c03a801100aa1a9c01a803f002a008c06b813705fe047455d827d02d2134c02b800b0a76006e23f858a8017014c257883f1306250c3a4839913b62bdc0be841b0016285c00d403f802214fc098831f127a162c537867f00c2226c2e5401584d60634406862f100e18b44938717006608dc2c580150d0500d631784cd0022111427d84f909e616142c185210e2e00d407f831f127a045439b86d9047e01840be84c707b621ec11e803a806b0a8c11b8461077e132417b402587be0a3c263400386b606640088003106e095440387eb0f92182c404880d04d6012c0ff8035004a1a9c1d984a30a7614fc0c44035826e148426a402584d6063402580250b9a0f1429f8086804b012c135818d088a13cc0128031127a1a0422840258e2e249c11b86830b1a00561b5836d00fd000e0cc835b04aa004432f8003100e1fac3e48679101a005409b852114ea17d42c44015895212ac35286a1006a1734316804b0e52009438989e30f2604740b68067002900d602584a90d421a7427884f709ea1114282872d023a05b43b981350d09005630986310c3e17340ea8535030e057a001c19906b6095400888070fd61f2433c826b00061acc3ec8015100600d4189807b172100d632f88710682132401d401586b6203432f80110a722e4c1df8b030bb205f40e086d90c0e0c743fc83c3064d000e135835b101a170c00886a7119616bc00a80030fb10056008880706b6203413586c1006a200c32f8871007e0bac00a81370a42163a01fc183011228d200ac807101a09ac360803510060bac3fc862d04d61b04394872d026a28ec3938015007e2bdc483817d16e200f200ac26b12b622b400a85bd07ed00d629c806d06020e8c10e4029809206640008011005226c402888350fd61f244038809173e00d404f87d8805301443e48049106a02f41da80010fd600a43ec8035173d0146028804903320004008880b100e1fac3e480770d5e09ac04287d9006a2e72028c00100221afc0de880b03261f22025c17305fa25c2024c0010092099c2328b9e8093000437e80110d7e012403884cd009601440f182cb037a01ce30589930fb101c6024800103321bf400886bf00960d6c41b80511372078c03888bd0aa6136431981a7019501c60de83ad0d4e16c42d785ab0fe21f3c3f086f500070bcc18a8003138101563058ac30fb1014637e84c906a6105c29187368097012400086fd0096157c45e8553062618cc40485e90cea1b7c3e4404b8092000400886bf037a202c3e488090d5e09ac446404980020fc405789b90d7e01240de8b8f173d012600083f1015e01162268016806b1bec27440338a760aca014c2a9129601844794017935e202a002c08f02b9000e1398157054e0b6c05c8190800300cc0008035000a00a42338003076a20d44078a130d56) (q (ReplayFast.packedGroup 6 0xb448589810c3a126c24a843115d2084407d8597098d00b600082a500621c2401b81430ac2005414489b90fb212fc353839309520c4c3fc87c910121ea4462854d0679009602080030c0a00041318709004a0fa41ef8a0f113e00b448c86990bc2124c01d402d924608cc0e540258082000c30280010c92098c01682a5100e203c02c87c90dd200943ec40418006010400082630c0a083c01682a500321924384880f00b2202c3d480c70ff21f2413586890fb216b42fc862b12761da44eb8b0100c205f405f81690b8205fc36880170a6e2d742cb84c480830974000403f8002050c2178288805b0b0c24f801f125d006600087090799000e5cf803f00320004001802d12fe1bfc1a386db08ea18cc1ac844b014e0ad458e8808807f0004001802d007e06b408b403f80021bfc16181ea805b203400c8003005a2734000834907121cda016c003173e000437f80110d7e00b40de85d7006726e402a402d9616126449580cc8033000c5cf80010d762b3437f865f02521b5a001c80f00062032006c00106762982001c9cd00320034001837f000200cc016803f009900d603e803500d2295c21d403f807e06bc1b386ad15fa153c19789830ef614d43b185f3148620243058a85131a092c1d083ba807f0b140458367093e04cc35688030ff2150406280e501c100b6001837f001a0064019802d0fb100d6271883a805b0a0c000836705a20cec3ad8a89005a298441a86ab131e14f429681ed001e18cc31f863d0c6e1b3419a80ff020e043c01d80c50b1a2a543fd847910260f7423b40338006201a016c00106761d6c0e38a6103da003c016401980322732014c00105860c1c19d875b13ea29843128383032a07ca00cc00306fe00340008019100e241419d875b038e298401481ed001e00b4521898e805b033c064803b005a187423a808c805300cc3558028806700a429e80010eb62a14319805c803300cc3448019004f0ae43d4401980060dfc0068001100e00cc00c87d90f52202449d802680332ad4344840901320062013c5f30c5e16ac44c8565149d0036006880c804b15e42a28026801b1f24001837f004a2414001837f004a0a944dc8807001a06bc3448afd0662044441f89830e9e224c01a87d8804b20344e682a50f92000c1bf8033008200040238029007e1a74012403f95fa00fa023c6ab0b4600fe01f87b680830b4400083670f9a1eec13581710c5a080a01fc33104d6158c0b8895b0a6a039c55d400580020c1c00240358d5a280458089d704e60cac06e4005806a19b401f8483011e10740028568807f0b7c096402b898613145748799058d009e35684af0af213f4195853701b500160008307004e032414e802b085a001201ac0010a52146c01681e702a100a618280008047201c02c800d818e1032001c80f0046000c0008029001a0104056880d104e1b9c0f78015120900a601180010e1600a4020803502960b1425a807d0042042c2b685590ea22e2201ac003101a1b9c41384cd004600a402080350d560a0c0008367008e03bc01f87710b461b241688113066a07bc10985a0808f000c40686e7104e13340118029008200d435580010e160f7c01f804f098e0a4c0fb88488083000c000870b043e203416286e7009e2412014c003001b1334006803d0aaa00f400082c30e1600a42cf853102922b742b6403d800206ac300402980020b0c24884970ada0522011c029106e008a014c003099a00a45cf803d080e005401fc80d0dce241201ec00100061334090821f101a052c37389050002005433084911652118a014c003099a0a94014800d080e00c440686e7002a26e406388a90f910056000870b04be0052014c80d00661b9c014403580021c2c21782750a1625bc2cf8447075100ce02c8000801b000409082b1043d000e4078001173e000c0068033050600c41b3880d1012290c373889906520c4c0be80e3125a2412019c0330047008c00040318d56054c3444023901a182c3e4880914861b9c43f8a01004500360018b9f0002003420480910c2202440008409015a0a0c1b3880d0f521edc26987f90dce0b04482817d114a038a00ac1c70a660052006c80d00620a9437385a30d561f24198826b0ac6260c29a800d12da05b41ff8ab2801b20340188001054a1b9c2d186ab0f92158c198883f04d612bc46586a7146600d43ec830700b2183400682e7140601e426f8127007900d64eb8063008d00363e48001060e01643068a030c22003401e4033828a07a2018c001085e09d40eb8210805f156c00040299016031c53340038006203a00dc0170b81000e5cf80030036000438580290fb2203437380310002024c217800b005e01040d5803a8063182c1dd402f885e0a12014c001060e0cec3ad804f14c2280c16282c303da06a4346401b80022034152857d00521a7435287c90126006c2ad87d880530004012c60b0f92202452183bb15d6008e3ec80590f6d000e001880e803325dc57040038032000c0008093101a1b9c2d188030d560a0c1b385490ade22e41a58313066a2b840204019885e000c000880d0dce2e7c0a3800b120a06745b78ae10356176c2b6841505bd000e4078003085e1f2400c880c8007000c407400b8016000200bc5bf1449000e00b880d00061b9c000836700461aac2d1809300321f2c17a856f1172) (ReplayFast.packedGroup 6 0x418382d106ce05c431486bd0406147401c8006801f0b44002896b001b17ec31585ad00020d9c0b885c10ff20b0449083b1075e085c127820304de1d92004c003000a003c0088009100e008c00083070aba01bc29740098032003c0088009054a00140008367001a1f543e181bd106209ac0b881670c3500360028009001e004440382a500020d9c374804d001a202a00cc003001e00440028019100e006c011c7d9009a1ba4407401b800202a419f801a8033003c008880f000a00240078011100e000c00087090dd201343ec83070032006c12f842707ce0e1426184cb09da0274050839704c20944297401b82c6000200cc00517a1003e001800900020064049800f02460d6c4dc8044801f203c00788068033000c00f880f100e000c00f800f8002002400286ab0dd214f4026840d0d920c4c31980190c3a187c3ec800f1165006640582a5000a00041b3800d8f9209ac269861a801300040018709004a008c00d830706761d6c0068a89003227d409d839304c207cc1568b73001203f429740138e62004c3b381b48037000c01282090035009600080030e12008c012830706761d6c0068047058a2a9c4fa829f02760e4c0b2826103e500960128023106a00040018709050600142268027068e2a041cd88b1012618cc07f89b1169220243538a41094209c429389df11220602013c029089a009c40c883108e61a6a014c44d10462044511869a804f113441a800500020d9c374844f009a1f8c3ed84a3044e11a2012c0230006001400880190fb21134026826d100e1ba441881bd135d008e0008003000a0d6c00d830706761d6c0068a03001e1874554890b13b2047a00dc80f000a008c3ef801b0099008e00286e91761006e374880680330004384830706761d6c02380c9019e0b140a7852f0726098412840058006006c00080050032008c01288190f96048c2c0838104d611340de8184804b008c00180010032001401384a3004a00ac0918381089a26e40c24025800216044074023800600640028465006e00a400d88190946000c016882d1062009423982568033006c4018003000a0064013802309460004384801b0062048c4dc844d030a1aec21084e7088100c600c8003000a009c011802b89461f540c98830804f0014008880e80330014000800304c6006c16180271032001400d80030002098c1618027005a006401189b10006009422684a308e61a9a013c0010e12196c1a380950735008e1ad880e8033000c0168025000a006c00886b50fce16ac0de8019055620c200cc0010586098c384802712160d1458d838f011a227a002c00100b2008c00180190d7e00c4152801b000a1f2c3ed816b13ad0016015854909460014226800300020064107801b0d7e008c01882e513721a9c2d6879f0fa100ae002844d00061afc01180190062000410782630e12006c21782a513721f64275802b0c0a2b4c2ca803b0a2a00fa018c161000100ae35f89b10d4e1f244eb832b0186081a00cc0010036008c02c802a800b000c00c8809004600040018019003600140058031002b005429784950ca20b4a018c0930065002e000842f0a1a0eac005830f1216159a002c0010046006c002809300b21aac4dc88f0800b006c011800500571f6440188070f92150437485788047000c016801b0002008c10780a5005300043848263058600c4107801b085e06ac01d84950a2606ea011c003005200b435f802b0186008a016cb6b000100ae0008b6b1011008e2e1801b00020b0c35f802b1006170c37089b1106a008c3d7402b800206ac13187090c1215c2014c00300020b0c1318709004e242c1a281190729009e01b800104c61c2434b871512ea1872012c00105860c1c19d8916804717a42a086e90c3201844be401b8006007c407800100061c240118029004e006c012801f17461b844038059101620243ec86e913be2a7c0be831308da031a014c03500bd009e001801f101e000c012801b0046009c00082c9003e098c38486ab100e0164374853d131e1b343198313018e08141c78425113d009e01480010592007c1318709000a009c241808d113e0abc1cb891704a204fc1b081c5121601f414d89808047006c0128003003e008c014800104c618243848a0f113e1c542b886bd096e08ec36940298002098c3048709141e227c38a8ac71216248c11989248047000c00f880f003613b40128003003e0004011802b0052201c02c880b1012031c3748a9e8053000438482c3005203dc24184c509862ba41f582c70a5217aa015c02300360094001801f100e030c4c74023803613b401280030046009c24184c5098600ac0418ae911f9009e00086530f5625d412d40238006000400d801f04c61c243558023058603e444f88070dd214f44c786cd0c660c4c21282048037000c00d800102960b24270830d0481006e001801f0036203a00fc1090001006e020803d00020b0c0128003041e00b437089b1003e098c38480591016202401387d904da16cc3cd83bf02fa130c0e4834302d2006a023c001060e0d32020c0250006000401680d10d560a9435f80591016031c3e488090f521f644dc85b90516234419e402d80060004107802504c6160401b80d1005a203a01bc00104c61c2416181ab0062242c01d8495130100c60a18345072900b600086e10c16))) (q (ReplayFast.packedGroup 4 0x36000853304c212fc385859d072600341a2859712160302009c00100221f6413681710e162892008c01500010036000870b0872169c24a856c800f00143db8007001a003e002896a801b002401787d9000205c44d482f10a19001e003800d04d60024000880f003e048c1c081bd00a900360048001101e11bc3e44007800a1edc00786ab00020024385800702960034183813b0022024c069880a802300040a5870b09c2040c24a810501810036007880b050626e40048001000e052c15280050fb22bb440481710d5626bc04984e103a609fc4eb802115c9001e14182a50d5619dc004880b002209ac3d4800d07da0004183870b135e001c04980b103de0a5a008c2831372001400e86ab0cee00242d687a915da25740068809100612743018412801f1aac00480050002003c0a580110f7e1ecc2d682c5061a139401084b50a5e103a008c0090002003c3858011060e1f24162834c8023202c007800512d600242d685fb0002052c38581710b821f243ec82c504da0c3400b400f800a1edc40587a90012003c002896b0cee00341f685fb0c5616b40b885c10fb218a4136893b0b722754396400d800a25ac2fd862b0b5a00041b38171001a17043fc893b0762004a007c80b0f521f24002896b0cee003c1f680010eb602c438580078bf6) (q (ReplayFast.packedGroup 1 0x443ec800b0b021c2c0028171002612fc29982610b3a0e5c1c98313161e00343e4835d059a040c045809304da26a413f82fb0086016c3a08a3b0775) (ReplayFast.packedGroup 0 0x180050f6e003c00080070012160440780010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173217 : (runProg 6 (evenMask 217) (s2173217,get4 s2173217 0) p2173217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h54 h58 h59 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u26 := (R (R (R Z4052 u42 42) u90 90) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u60 := (R (R (R Z4120 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2173217 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4109,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1074 6),Z1835,(R u60 Z2667 60)⟩,⟨Z516,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2022,(R u54 Z2875 54)⟩,⟨(R u7 Z688 7),(R Z1505 u62 62),(R Z2297 u173 173),Z3298⟩,⟨Z902,Z1623,Z2444,Z3689⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4141,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),Z1881,(R (R Z2750 u118 118) u125 125)⟩,⟨Z563,Z1375,(R Z2061 u72 72),(R u57 Z2926 57)⟩,⟨(R u71 Z726 71),Z1541,Z2333,Z3328⟩,⟨Z937,(R u1 Z1655 1),Z2483,Z4017⟩⟩,⟨⟨(R u1 Z373 1),Z1168,(R u6 Z1923 6),Z2817⟩,⟨Z609,(R u60 Z1395 60),Z2214,Z3220⟩,⟨Z772,Z1564,Z2388,Z3412⟩,⟨Z987,Z1749,(R (R (R u50 Z2565 50) u58 58) u178 178),Z4044⟩⟩,⟨⟨Z474,Z1204,(R Z1979 u167 167),Z2844⟩,⟨(R u6 Z644 6),Z1457,Z2256,(R Z3262 u123 123)⟩,⟨(R u65 Z821 65),Z1584,Z2415,Z3524⟩,⟨Z1034,Z1783,(R Z2645 u123 123),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4117 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1842,Z2692⟩,⟨(R Z526 u67 67),Z1339,(R Z2033 u8 8),Z2892⟩,⟨(R u7 Z697 7),(R u126 Z1516 126),(R Z2302 u173 173),(R u126 Z3305 126)⟩,⟨Z911,Z1629,(R Z2458 u176 176),Z3746⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4153,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),Z1889,(R u54 (R u50 Z2759 50) 54)⟩,⟨Z575,(R u60 Z1382 60),(R u57 Z2081 57),(R u57 Z3116 57)⟩,⟨(R u71 Z732 71),Z1546,(R u126 Z2358 126),Z3372⟩,⟨(R Z947 u67 67),(R u65 Z1679 65),Z2487,(R (R Z4021 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z383 1),Z1181,(R u70 Z1938 70),Z2824⟩,⟨Z616,Z1418,(R Z2221 u123 123),(R (R Z3232 u59 59) u191 191)⟩,⟨Z781,Z1569,Z2394,Z3425⟩,⟨Z998,Z1758,Z2613,(R (R Z4066 u42 42) u106 106)⟩⟩,⟨⟨Z484,(R Z1213 u72 72),(R u71 Z1994 71),Z2849⟩,⟨(R u6 Z651 6),(R (R Z1477 u89 89) u125 125),(R (R Z2272 u106 106) u124 124),(R u60 Z3270 60)⟩,⟨Z845,Z1590,Z2420,Z3602⟩,⟨Z1041,(R Z1794 u67 67),(R u60 (R u50 Z2649 50) 60),Z4090⟩⟩⟩,⟨⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R Z1105 u118 118),Z1849,(R (R Z2699 u114 114) u124 124)⟩,⟨Z538,Z1354,Z2042,(R Z2906 u118 118)⟩,⟨(R u7 Z704 7),(R Z1528 u90 90),Z2317,Z3317⟩,⟨(R Z921 u3 3),Z1636,Z2463,Z3811⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4161,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1148 71),(R Z1900 u69 69),(R (R u54 Z2777 54) u62 62)⟩,⟨Z580,(R u26 Z1387 26),Z2181,(R u57 Z3123 57)⟩,⟨Z749,Z1552,(R u126 Z2369 126),Z3378⟩,⟨(R Z973 u148 148),(R u50 Z1705 50),(R u57 (R u50 Z2497 50) 57),Z4028⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1190,(R u70 Z1949 70),Z2835⟩,⟨Z625,Z1428,(R u60 Z2229 60),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z789 u72 72),Z1573,Z2401,Z3446⟩,⟨Z1002,(R Z1769 u3 3),(R (R Z2619 u59 59) u179 179),Z4072⟩⟩,⟨⟨(R Z496 u3 3),(R u57 (R u26 Z1226 26) 57),(R u71 Z2002 71),Z2855⟩,⟨(R u70 Z667 70),Z1481,Z2277,Z3274⟩,⟨(R u50 (R u26 Z860 26) 50),(R Z1610 u160 160),Z2425,Z3633⟩,⟨(R Z1051 u69 69),(R Z1820 u164 164),(R u60 Z2655 60),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4131,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),Z1869,(R Z2726 u181 181)⟩,⟨(R Z553 u140 140),(R (R Z1371 u89 89) u123 123),Z2049,Z2910⟩,⟨(R u71 Z717 71),Z1537,(R (R Z2327 u105 105) u125 125),Z3321⟩,⟨Z929,Z1640,Z2473,Z3825⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1155 71),(R u54 (R u6 Z1915 6) 54),Z2812⟩,⟨Z599,(R u60 (R u26 Z1391 26) 60),(R (R Z2191 u59 59) u171 171),(R u126 Z3200 126)⟩,⟨Z758,Z1560,Z2383,Z3385⟩,⟨Z981,(R (R (R Z1743 u66 66) u106 106) u114 114),(R u57 Z2505 57),Z4038⟩⟩,⟨⟨(R u26 Z433 26),Z1196,(R u7 Z1968 7),Z2839⟩,⟨(R u6 Z635 6),(R Z1450 u157 157),Z2241,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z804 1),Z1579,Z2411,Z3505⟩,⟨Z1022,Z1775,(R (R Z2641 u113 113) u123 123),(R (R Z4079 u42 42) u106 106)⟩⟩,⟨⟨Z506,(R u26 Z1286 26),Z2011,(R u54 Z2860 54)⟩,⟨(R u70 Z674 70),(R u26 Z1486 26),Z2284,Z3284⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1614,Z2431,Z3644⟩,⟨(R u6 Z1063 6),Z1828,(R u60 (R u50 Z2661 50) 60),(R (R Z4102 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4113 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u54 (R u6 Z1077 6) 54),Z1837,Z2679⟩,⟨Z519,Z1322,Z2023,(R Z2884 u184 184)⟩,⟨(R u7 Z691 7),Z1509,(R Z2299 u173 173),Z3299⟩,⟨Z905,Z1625,Z2446,Z3696⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4142,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1127 7),Z1883,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨Z569,(R u26 Z1376 26),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨(R u71 Z727 71),Z1543,(R Z2353 u62 62),Z3351⟩,⟨Z939,(R u1 Z1656 1),Z2484,Z4018⟩⟩,⟨⟨(R u1 Z376 1),Z1172,(R u54 (R u6 Z1924 6) 54),Z2820⟩,⟨Z610,Z1406,(R (R Z2217 u105 105) u123 123),Z3225⟩,⟨Z775,Z1565,Z2390,Z3413⟩,⟨Z990,Z1751,Z2594,Z4047⟩⟩,⟨⟨Z477,Z1207,(R u71 Z1988 71),Z2845⟩,⟨(R u6 Z647 6),Z1462,Z2258,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z824 65),Z1585,Z2416,Z3545⟩,⟨Z1035,Z1784,(R (R Z2646 u113 113) u123 123),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4118 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),Z1845,(R (R Z2694 u114 114) u124 124)⟩,⟨Z527,(R (R Z1344 u59 59) u155 155),(R Z2034 u8 8),Z2893⟩,⟨(R u7 Z700 7),(R u126 Z1517 126),Z2304,(R u126 Z3306 126)⟩,⟨Z913,Z1633,(R Z2459 u176 176),Z3749⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4154,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),Z1890,(R u54 (R u50 Z2760 50) 54)⟩,⟨Z577,(R u60 Z1384 60),(R u57 Z2083 57),(R u57 Z3117 57)⟩,⟨Z739,Z1547,Z2359,Z3373⟩,⟨(R Z949 u67 67),(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2490 50) 57),Z4022⟩⟩,⟨⟨(R u65 Z396 65),(R Z1184 u8 8),(R u70 Z1940 70),Z2829⟩,⟨Z618,(R (R Z1424 u90 90) u124 124),(R (R Z2222 u105 105) u123 123),(R (R Z3233 u59 59) u191 191)⟩,⟨Z784,Z1570,Z2396,Z3427⟩,⟨Z999,Z1760,(R (R Z2615 u59 59) u179 179),Z4067⟩⟩,⟨⟨Z490,(R u57 (R u26 Z1220 26) 57),(R u71 Z1997 71),Z2850⟩,⟨(R u6 Z653 6),(R Z1478 u125 125),(R (R Z2273 u106 106) u124 124),(R u60 Z3271 60)⟩,⟨(R u26 Z847 26),Z1595,Z2421,Z3610⟩,⟨Z1043,(R Z1795 u67 67),(R u50 Z2650 50),(R (R Z4091 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4126,Z161,Z161⟩,Z1110,Z1850,Z2700⟩,⟨(R Z550 u140 140),Z1356,Z2043,(R Z2907 u118 118)⟩,⟨(R u7 Z706 7),Z1534,(R (R Z2323 u105 105) u125 125),Z3318⟩,⟨(R Z924 u3 3),Z1637,Z2465,Z3817⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4164,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1150 71),(R Z1901 u69 69),Z2806⟩,⟨Z587,(R u60 (R u26 Z1388 26) 60),Z2183,(R u57 Z3124 57)⟩,⟨Z751,Z1553,(R u126 Z2371 126),Z3380⟩,⟨(R Z975 u148 148),(R (R Z1715 u2 2) u42 42),(R u57 Z2499 57),Z4033⟩⟩,⟨⟨Z421,Z1191,(R Z1952 u118 118),Z2836⟩,⟨(R Z627 u69 69),Z1430,(R u60 Z2231 60),Z3245⟩,⟨(R Z790 u72 72),Z1575,Z2404,Z3469⟩,⟨Z1003,(R Z1772 u3 3),(R (R Z2620 u59 59) u179 179),Z4073⟩⟩,⟨⟨(R Z500 u3 3),(R u57 Z1229 57),(R u71 Z2003 71),Z2857⟩,⟨(R u70 Z668 70),(R u26 Z1482 26),Z2279,(R u60 Z3281 60)⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1611 u160 160),Z2427,Z3635⟩,⟨(R Z1053 u69 69),(R Z1823 u164 164),(R u60 (R u50 Z2658 50) 60),Z4097⟩⟩⟩,⟨⟨⟨⟨Z187,Z4134,Z187,Z187⟩,(R u7 Z1120 7),(R Z1874 u5 5),Z2742⟩,⟨Z559,(R (R Z1372 u89 89) u123 123),Z2051,(R Z2911 u118 118)⟩,⟨(R u71 Z720 71),Z1538,(R (R Z2328 u105 105) u125 125),Z3323⟩,⟨Z931,(R u1 Z1644 1),Z2474,Z3854⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1156 71),(R u6 Z1918 6),Z2813⟩,⟨(R Z601 u5 5),Z1392,(R (R Z2193 u59 59) u171 171),(R u126 (R u122 Z3203 122) 126)⟩,⟨(R Z760 u8 8),Z1561,Z2384,Z3386⟩,⟨Z982,(R (R (R Z1744 u66 66) u106 106) u114 114),(R u57 Z2506 57),Z4040⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1198,(R u7 Z1976 7),Z2840⟩,⟨(R u6 Z638 6),(R Z1451 u157 157),(R u60 Z2242 60),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z806 1),Z1581,Z2412,Z3519⟩,⟨(R Z1025 u5 5),Z1777,(R (R Z2642 u113 113) u123 123),Z4080⟩⟩,⟨⟨Z507,(R (R (R u26 Z1291 26) u58 58) u154 154),Z2013,(R u54 Z2862 54)⟩,⟨(R u70 Z676 70),(R u26 Z1487 26),Z2286,(R u126 Z3292 126)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1615,Z2433,Z3645⟩,⟨(R u6 Z1065 6),Z1830,(R u60 (R u50 Z2662 50) 60),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4114 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1086 70),Z1839,Z2680⟩,⟨(R Z521 u67 67),Z1333,Z2025,Z2890⟩,⟨(R u7 Z694 7),Z1510,(R Z2300 u173 173),Z3300⟩,⟨Z907,Z1626,Z2448,Z3703⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4143,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1129 7),Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨Z572,(R u60 (R u26 Z1379 26) 60),(R u57 Z2078 57),(R u57 Z2928 57)⟩,⟨(R u71 Z729 71),Z1544,(R (R Z2354 u42 42) u62 62),Z3352⟩,⟨Z942,(R u65 Z1670 65),Z2485,Z4019⟩⟩,⟨⟨(R u1 Z377 1),Z1174,(R u54 (R u6 Z1925 6) 54),Z2821⟩,⟨Z612,Z1407,(R (R Z2219 u105 105) u123 123),Z3227⟩,⟨Z777,Z1566,Z2392,Z3415⟩,⟨Z992,Z1752,Z2601,Z4063⟩⟩,⟨⟨Z478,(R Z1210 u72 72),(R u71 Z1991 71),Z2846⟩,⟨(R u6 Z648 6),Z1468,Z2267,Z3264⟩,⟨(R u65 Z830 65),Z1586,Z2418,Z3547⟩,⟨Z1037,Z1786,Z2647,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4119 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),Z1847,(R (R Z2695 u114 114) u124 124)⟩,⟨Z529,(R (R Z1345 u59 59) u155 155),(R Z2035 u8 8),Z2902⟩,⟨(R u7 Z701 7),(R u126 Z1522 126),Z2306,Z3310⟩,⟨Z916,Z1634,(R Z2460 u176 176),Z3756⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4157,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1144 71),Z1892,(R u54 (R u50 Z2765 50) 54)⟩,⟨Z578,(R u60 Z1385 60),(R Z2086 u42 42),(R u57 Z3118 57)⟩,⟨Z745,Z1549,(R u126 Z2363 126),Z3375⟩,⟨(R Z950 u67 67),Z1693,(R u57 (R u50 Z2493 50) 57),Z4026⟩⟩,⟨⟨(R u65 Z399 65),(R Z1186 u8 8),(R u70 Z1944 70),Z2833⟩,⟨Z619,(R (R Z1425 u90 90) u124 124),Z2223,(R (R Z3234 u59 59) u191 191)⟩,⟨(R Z786 u72 72),Z1571,Z2398,Z3441⟩,⟨Z1000,Z1763,(R (R Z2616 u59 59) u179 179),Z4069⟩⟩,⟨⟨Z493,(R u57 (R u26 Z1223 26) 57),(R u71 Z1999 71),Z2853⟩,⟨(R u70 Z661 70),(R (R Z1479 u89 89) u125 125),(R (R Z2275 u106 106) u124 124),Z3272⟩,⟨(R u50 (R u26 Z854 26) 50),Z1601,Z2422,Z3611⟩,⟨Z1045,Z1799,(R u50 Z2651 50),Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4127,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1113 7),Z1852,(R u54 Z2703 54)⟩,⟨(R Z551 u140 140),Z1365,Z2045,(R Z2908 u118 118)⟩,⟨(R Z709 u143 143),Z1535,(R Z2324 u105 105),Z3319⟩,⟨Z926,Z1638,Z2469,Z3823⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1152 71),Z1905,Z2808⟩,⟨Z590,(R u26 Z1389 26),Z2185,(R u126 (R u122 Z3196 122) 126)⟩,⟨Z752,Z1555,(R Z2377 u106 106),Z3382⟩,⟨(R Z977 u148 148),Z1720,(R u57 Z2502 57),Z4034⟩⟩,⟨⟨(R u26 Z424 26),Z1193,Z1958,Z2837⟩,⟨(R Z628 u69 69),Z1431,(R u60 Z2233 60),Z3247⟩,⟨(R u1 Z795 1),Z1576,Z2409,Z3472⟩,⟨Z1004,Z1773,Z2630,Z4076⟩⟩,⟨⟨Z503,(R u57 Z1231 57),(R u71 Z2004 71),Z2858⟩,⟨(R u70 Z670 70),Z1483,Z2281,(R u60 Z3282 60)⟩,⟨Z872,(R Z1612 u160 160),Z2429,Z3641⟩,⟨(R Z1056 u69 69),(R Z1824 u164 164),(R u50 Z2659 50),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4135,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨Z560,(R Z1373 u123 123),Z2054,(R u57 Z2924 57)⟩,⟨(R u71 Z721 71),Z1539,Z2329,Z3325⟩,⟨Z933,(R u1 Z1647 1),Z2476,Z3866⟩⟩,⟨⟨Z368,Z1158,(R u6 Z1920 6),Z2814⟩,⟨(R Z602 u5 5),(R u60 Z1393 60),(R (R Z2194 u59 59) u171 171),(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩,⟨(R Z763 u8 8),Z1562,Z2385,Z3388⟩,⟨Z984,(R (R (R Z1745 u66 66) u106 106) u114 114),(R u50 Z2551 50),Z4042⟩⟩,⟨⟨Z448,Z1200,(R u7 Z1977 7),Z2841⟩,⟨(R u6 Z641 6),(R Z1453 u157 157),(R u60 Z2243 60),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u1 Z808 1),Z1582,Z2413,Z3521⟩,⟨(R Z1027 u5 5),Z1778,(R Z2643 u113 113),Z4081⟩⟩,⟨⟨Z510,(R (R (R u26 Z1292 26) u58 58) u154 154),Z2016,(R u54 Z2863 54)⟩,⟨(R u70 Z679 70),(R u26 Z1492 26),Z2287,(R u126 Z3293 126)⟩,⟨Z898,Z1616,Z2435,Z3651⟩,⟨(R u6 Z1069 6),Z1831,(R u60 Z2664 60),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4115 u42 42) u106 106),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1089 70),Z1841,Z2683⟩,⟨(R Z522 u67 67),Z1336,Z2028,Z2891⟩,⟨(R u7 Z695 7),(R u126 Z1511 126),(R Z2301 u173 173),(R u126 Z3304 126)⟩,⟨Z909,Z1628,(R Z2456 u176 176),Z3742⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4146,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),Z1886,(R u54 (R u50 Z2754 50) 54)⟩,⟨Z574,Z1380,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z730 71),Z1545,Z2357,Z3353⟩,⟨(R Z945 u67 67),(R u65 Z1673 65),Z2486,Z4020⟩⟩,⟨⟨(R u1 Z379 1),Z1178,(R u70 Z1935 70),Z2823⟩,⟨Z613,Z1409,(R (R Z2220 u105 105) u123 123),Z3231⟩,⟨Z778,Z1567,Z2393,Z3417⟩,⟨Z995,Z1754,Z2607,Z4064⟩⟩,⟨⟨Z480,(R Z1212 u72 72),(R u71 Z1993 71),Z2847⟩,⟨(R u6 Z650 6),(R (R Z1476 u89 89) u125 125),(R (R Z2270 u106 106) u124 124),(R u60 Z3269 60)⟩,⟨(R (R Z840 u89 89) u113 113),Z1587,Z2419,Z3550⟩,⟨Z1039,Z1789,(R u50 Z2648 50),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4122 u42 42) u106 106),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1100 70),Z1848,(R (R Z2697 u114 114) u124 124)⟩,⟨Z532,(R (R Z1346 u59 59) u155 155),Z2038,Z2903⟩,⟨(R u7 Z703 7),(R u126 Z1523 126),Z2311,(R Z3315 u124 124)⟩,⟨(R Z919 u3 3),Z1635,(R Z2461 u176 176),Z3757⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4158,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1146 71),Z1895,(R u54 (R u50 Z2766 50) 54)⟩,⟨Z579,(R u26 Z1386 26),Z2170,(R u57 Z3122 57)⟩,⟨Z746,Z1550,(R u126 Z2365 126),Z3376⟩,⟨Z951,(R u50 Z1696 50),(R u57 (R u50 Z2496 50) 57),Z4027⟩⟩,⟨⟨(R u65 Z405 65),(R Z1187 u8 8),(R u70 Z1946 70),Z2834⟩,⟨Z622,(R (R Z1427 u90 90) u124 124),Z2228,(R (R Z3236 u59 59) u191 191)⟩,⟨(R Z787 u72 72),Z1572,Z2399,Z3443⟩,⟨Z1001,(R Z1768 u3 3),(R (R Z2618 u59 59) u179 179),Z4071⟩⟩,⟨⟨(R Z495 u3 3),(R u57 (R u26 Z1225 26) 57),(R u71 Z2000 71),Z2854⟩,⟨(R u70 Z664 70),(R (R Z1480 u89 89) u125 125),Z2276,Z3273⟩,⟨(R u26 Z856 26),(R Z1609 u160 160),Z2424,Z3613⟩,⟨Z1048,Z1800,Z2653,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4128,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),Z1860,Z2713⟩,⟨(R Z552 u140 140),(R (R Z1370 u89 89) u123 123),Z2048,(R Z2909 u118 118)⟩,⟨(R u71 Z714 71),Z1536,(R (R Z2325 u105 105) u125 125),Z3320⟩,⟨Z928,Z1639,Z2472,Z3824⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1153 71),(R u6 Z1914 6),Z2811⟩,⟨Z596,(R u60 (R u26 Z1390 26) 60),Z2188,(R u126 (R u122 Z3197 122) 126)⟩,⟨Z755,Z1558,Z2382,Z3384⟩,⟨Z979,(R (R Z1742 u66 66) u114 114),(R u57 Z2503 57),(R (R Z4037 u42 42) u106 106)⟩⟩,⟨⟨(R u26 Z427 26),Z1194,(R u7 Z1967 7),Z2838⟩,⟨Z633,(R Z1449 u157 157),(R u60 Z2240 60),Z3257⟩,⟨(R u1 Z798 1),Z1578,Z2410,Z3501⟩,⟨Z1019,Z1774,Z2639,Z4077⟩⟩,⟨⟨Z504,(R u26 Z1274 26),Z2005,Z2859⟩,⟨(R u70 Z673 70),Z1484,Z2283,(R u60 Z3283 60)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R Z1613 u160 160),Z2430,Z3642⟩,⟨Z1057,(R Z1825 u164 164),(R u50 Z2660 50),Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4139,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),Z1880,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨Z562,(R (R Z1374 u89 89) u123 123),(R Z2059 u72 72),(R u57 Z2925 57)⟩,⟨(R u71 Z723 71),Z1540,Z2331,Z3327⟩,⟨Z935,(R u1 Z1653 1),Z2482,Z3868⟩⟩,⟨⟨(R u1 Z370 1),Z1163,(R u54 (R u6 Z1921 6) 54),Z2815⟩,⟨Z607,(R u60 Z1394 60),(R (R Z2195 u59 59) u171 171),Z3211⟩,⟨Z771,Z1563,Z2386,Z3390⟩,⟨Z986,Z1746,(R u54 (R u50 Z2560 50) 54),Z4043⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1202,(R u7 Z1978 7),Z2843⟩,⟨(R u6 Z642 6),(R Z1454 u157 157),Z2254,(R Z3261 u125 125)⟩,⟨(R Z814 u145 145),Z1583,Z2414,Z3522⟩,⟨Z1032,Z1780,(R (R Z2644 u113 113) u123 123),Z4082⟩⟩,⟨⟨Z512,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2019,Z2869⟩,⟨Z686,(R u26 Z1493 26),Z2289,(R u126 Z3294 126)⟩,⟨Z900,Z1620,Z2439,Z3663⟩,⟨(R u54 (R u6 Z1073 6) 54),Z1833,(R u60 Z2665 60),Z4107⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173217 ok2173217)
