import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17181909176) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 3359103) (lf 100617059360931) (lf 100617059360931)) (lf 35738356228145) (lf 123709890978005)) (node (node (lf 1302673) (lf 9482770506747171700928) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 14630838362) (lf 4228259887) (lf 4228259887)) (lf 56630151028807) (lf 123710025113761)) (node (node (lf 10805764245) (lf 3309867) (lf 10805764245) (lf 10805764245)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (lf 15906513101) (lf 66528037642313)) (node (node (lf 12819095707) (lf 3424599) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311925) (lf 15705227350) (lf 68723839311925) (lf 68723839311925)) (lf 121510330671253) (lf 69826572574767))) (node (node (node (lf 1597587) (lf 68726792364093) (lf 1597587) (lf 1597587)) (node (lf 15637717129) (lf 12214902838) (lf 15637717129) (lf 15637717129)) (lf 141300197744801) (lf 9298154428528259072156)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 17046757502) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3473719) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552431766) (lf 116560715481146) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966989007) (lf 16712016101)) (node (node (lf 123708011454623) (lf 3375457) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472861) (lf 131956428636256) (lf 139101174472861) (lf 139101174472861)) (lf 14899929286) (lf 131407411994831))) (node (node (node (lf 581639) (lf 210015244632126) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 15301910628) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 123710025195735)) (node (node (lf 29139004465171) (lf 3178773) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 14630920282) (lf 132504104607917) (lf 132504104607917)) (lf 128106595131529) (lf 127558718357668)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (lf 114912858317001) (lf 68727060930605)) (node (node (lf 11208532131) (lf 3342701) (lf 11208532131) (lf 11208532131)) (node (lf 69823350956087) (lf 16644915320) (lf 69823350956087) (lf 69823350956087)) (lf 1549304248956272724) (lf 62129722695729))) (node (node (node (lf 1286277) (lf 141304358969569) (lf 1286277) (lf 1286277)) (node (lf 7315234853) (lf 1187975) (lf 7315234853) (lf 7315234853)) (lf 117111478853827) (lf 9371954918371161194654)) (node (node (lf 1237015) (lf 3244321) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 17046839422) (lf 29140480991253) (lf 29140480991253)) (lf 1053955576194228418) (lf 130857454854342)) (node (node (lf 2214846491) (lf 3457353) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455804051498) (lf 138551887888456) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107619411) (lf 132507057823917)) (node (node (lf 15369347237) (lf 3375481) (lf 15369347237) (lf 15369347237)) (lf 140200686117047) (lf 999920078253801626) (lf 9445818464107210014928)))) (node (node (node (node (lf 548871) (lf 2089213) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 3473791) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208975238779502624) (lf 121510733455565)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 15301927012) (lf 7449468971) (lf 7449468971)) (lf 98530627489893313900199942) (lf 141302345474209)) (node (node (lf 10805747849) (lf 3260721) (lf 10805747849) (lf 10805747849)) (node (lf 34638307581975) (lf 117659958689846) (lf 34638307581975) (lf 34638307581975)) (lf 1695823) (lf 128108608659657)) (node (node (lf 14966841503) (lf 3227993) (lf 14966841503) (lf 14966841503)) (node (lf 68723570810909) (lf 139652339056726) (lf 68723570810909) (lf 68723570810909)) (lf 120960574849172) (lf 13503584177088541343790))) (node (node (node (lf 73733) (lf 1711436585126035516) (lf 73733) (lf 73733)) (node (lf 1044931881714614408) (lf 12885991488) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 141300197728417) (lf 69825498701915)) (node (node (lf 3422724115) (lf 3195149) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446959) (lf 12215001142) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 59930162520101)) (node (node (lf 10404224882845128286226) (lf 3211577) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (lf 14966972615) (lf 16175145161)) (node (node (lf 15101075617) (lf 3375461) (lf 15101075617) (lf 15101075617)) (node (lf 9298023808194401697964) (lf 126459138850916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122060220711062) (lf 140203773452463))) (node (node (node (lf 1630343) (lf 17249067231) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 1917061) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 123710025162959)) (node (node (lf 10182981046450943836164) (lf 3293461) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 15302008932) (lf 3959857203) (lf 3959857203)) (lf 1044945627757707400) (lf 61029942616163)) (node (node (lf 6241624093) (lf 3522881) (lf 6241624093) (lf 6241624093)) (node (lf 12953526453) (lf 136352327729216) (lf 12953526453) (lf 12953526453)) (lf 123709085556937) (lf 13429788193594314162220)) (node (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 138554572243056) (lf 69823216705583) (lf 69823216705583)) (lf 52233044189267) (lf 13577312605488242360368))) (node (node (node (lf 1679533) (lf 141304358772929) (lf 1679533) (lf 1679533)) (node (lf 12684992683) (lf 12214919222) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 1843297)) (node (node (lf 10256777044238822162438) (lf 3195173) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33538661720085) (lf 109963242962996) (lf 33538661720085) (lf 33538661720085)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3359055) (lf 2080595991) (lf 2080595991)) (node (lf 11584834533905444192282) (lf 123159530176596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107586579) (lf 139104127590573)) (node (node (lf 1368103) (lf 3473785) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 68725987057755) (lf 9445818464106941382832)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089195) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15637733541) (lf 1089543) (lf 15637733541) (lf 15637733541)) (lf 106115691421873) (lf 139103322218709)) (node (node (lf 1695919) (lf 3260675) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1917063) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 1153045214564941984)) (node (node (lf 101165808402580) (lf 3391797) (lf 101165808402580) (lf 101165808402580)) (node (lf 11437260579666835849238) (lf 126456051843126) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989323) (lf 16175145191)) (node (node (lf 53330676293661) (lf 3391835) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187741) (lf 15705260122) (lf 106115557187741) (lf 106115557187741)) (lf 5839151175) (lf 132507192090831))) (node (node (node (lf 1122437) (lf 17249050845) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 14228168788) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 69825498701855)) (node (node (lf 3422773267) (lf 3326221) (lf 3422773267) (lf 3422773267)) (node (lf 11216124835161333661712) (lf 12886089792) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 5436416069) (lf 13134550210374361710628)) (node (node (lf 837756402579759250) (lf 3440955) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1405189058262908980) (lf 136351925076026) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 1712209) (lf 15906726059)) (node (node (lf 2885984291) (lf 3359079) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808193998979228) (lf 138553766936676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6510272585) (lf 9372026984762365821102))) (node (node (node (lf 630801) (lf 17114587327) (lf 630801) (lf 630801)) (node (lf 3288703019) (lf 16644087928) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 140202833862815)) (node (node (lf 99516339626131) (lf 3277079) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 1917073) (lf 3691405347) (lf 3691405347)) (lf 1486230763086635074) (lf 56631493189671)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (node (lf 16711622837) (lf 117661166649416) (lf 16711622837) (lf 16711622837)) (lf 8265082710607389065360) (lf 132507057873069)) (node (node (lf 10773348923200854310916) (lf 3457393) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 96111964126363120197550110) (lf 139654889193596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 52232909905947) (lf 132507192107185))) (node (node (node (lf 647185) (lf 141304224686305) (lf 647185) (lf 647185)) (node (lf 15906250925) (lf 12886007872) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 6510338129)) (node (node (lf 14429642899) (lf 3211559) (lf 14429642899) (lf 14429642899)) (node (lf 11363464594523139899412) (lf 123157382692916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 66527500755045)) (node (node (lf 6375596055) (lf 3227987) (lf 6375596055) (lf 6375596055)) (node (lf 35738222026805) (lf 131955623329876) (lf 35738222026805) (lf 35738222026805)) (lf 5704933445) (lf 9298240007368015970476)) (node (node (lf 10846928735012479320070) (lf 3219847) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7084410014100092207262) (lf 68725718605901) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 1925307) (lf 1204359) (lf 1204359)) (node (lf 15637733513) (lf 1187973) (lf 15637733513) (lf 15637733513)) (lf 106115691389089) (lf 139103053717709)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 16644104312) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 1269787) (lf 3522869) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 138550679928886) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 136905372803301)) (node (node (lf 106113677910173) (lf 3277149) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 139652607492186) (lf 106115557138605) (lf 106115557138605)) (lf 52232641470535) (lf 132507192058031))) (node (node (node (lf 1105927) (lf 1153060608667254972) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 14630821978) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 69825364451359)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 14228267092) (lf 16174686383) (lf 16174686383)) (lf 128107132035271) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3309885) (lf 1946378261) (lf 1946378261)) (node (lf 12416639157) (lf 116561118134336) (lf 12416639157) (lf 12416639157)) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 3422871587) (lf 3506535) (lf 3422871587) (lf 3422871587)) (node (lf 35738356244511) (lf 136354877866086) (lf 35738356244511) (lf 35738356244511)) (lf 8120967253) (lf 62129856946281))) (node (node (node (lf 9887797121271134814212) (lf 141304359002353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703013) (lf 17046741118) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 14295474325) (lf 3277083) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 16644186232) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 13208364209916567142438)) (node (node (lf 12684861589) (lf 3211591) (lf 12684861589) (lf 12684861589)) (node (lf 16711688377) (lf 126457259802696) (lf 16711688377) (lf 16711688377)) (lf 5839167571) (lf 139104127639757)) (node (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 12765561280206010400794) (lf 141303419347153))) (node (node (node (lf 385055) (lf 141303956250817) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 14228185172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 123710025212113)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (node (lf 101167217803412) (lf 131953475846196) (lf 101167217803412) (lf 101167217803412)) (lf 14832738507) (lf 66527500755017)) (node (node (lf 10805829783) (lf 3424597) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860077) (lf 119861129461846) (lf 68723570860077) (lf 68723570860077)) (lf 46734814781461) (lf 69826572574823)) (node (node (lf 15503515811) (lf 3441021) (lf 15503515811) (lf 15503515811)) (lf 9371810785588483047582) (lf 68725987057693) (lf 206716307046456))))) (node (node (node (node (node (lf 286725) (lf 16712007864) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 3383707) (lf 127005338427555) (lf 127005338427555)) (lf 35738221944865) (lf 123709890977997)) (node (node (lf 1433745) (lf 9482770506747171569856) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 15033171975) (lf 7449485359) (lf 7449485359)) (lf 56630687899719) (lf 141302345490593)) (node (node (lf 10134659209) (lf 3178801) (lf 10134659209) (lf 10134659209)) (node (lf 34638441930775) (lf 105565330604086) (lf 34638441930775) (lf 34638441930775)) (lf 14832738501) (lf 13282160193960349040712)) (node (node (lf 14966579355) (lf 3473751) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311917) (lf 131955757547606) (lf 68723839311917) (lf 68723839311917)) (lf 14765695172) (lf 69826438291535))) (node (node (node (lf 1597603) (lf 208915598770268) (lf 1597603) (lf 1597603)) (node (lf 15637815433) (lf 12482723845) (lf 15637815433) (lf 15637815433)) (lf 106115557171377) (lf 9298167940976408625308)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 12080021521) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 50029859659795) (lf 3506487) (lf 50029859659795) (lf 50029859659795)) (node (lf 104465886920854) (lf 117660227125306) (lf 104465886920854) (lf 104465886920854)) (lf 16040730831) (lf 15638241481)) (node (node (lf 12953329821) (lf 3408225) (lf 12953329821) (lf 12953329821)) (node (lf 139100905971885) (lf 136354475212896) (lf 139100905971885) (lf 139100905971885)) (lf 14899929238) (lf 131407411994799))) (node (node (node (lf 1122439) (lf 210015244501054) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 15435874309) (lf 129204361715875) (lf 129204361715875)) (lf 97322144410151951708749891) (lf 123710025195727)) (node (node (lf 46732801122323) (lf 3195157) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817457) (lf 15033171985) (lf 16174817457) (lf 16174817457)) (lf 1044949476249747652) (lf 129757741613220)) (node (node (lf 6241394717) (lf 3375425) (lf 6241394717) (lf 6241394717)) (node (lf 1515703) (lf 126456722931776) (lf 1515703) (lf 1515703)) (lf 123709085573321) (lf 68726792429645)) (node (node (lf 11476967587) (lf 3211631) (lf 11476967587) (lf 11476967587)) (node (lf 69823350956079) (lf 16913350780) (lf 69823350956079) (lf 69823350956079)) (lf 1549304248285167688) (lf 13577312605488510992464))) (node (node (node (lf 1417349) (lf 141304358969537) (lf 1417349) (lf 1417349)) (node (lf 7315365933) (lf 12080021511) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 9371954918371161129118)) (node (node (lf 47832446984211) (lf 3277089) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538930286629) (lf 100067638165556) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173398221003) (lf 130857454854310)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051482) (lf 139651399532616) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839151171) (lf 139104396091597)) (node (node (lf 15369412773) (lf 3408249) (lf 15369412773) (lf 15369412773)) (lf 140200686117039) (lf 1810525) (lf 9445818464107210014896)))) (node (node (node (node (lf 286739) (lf 2072811) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 3539327) (lf 11879637157) (lf 11879637157)) (lf 11806208975238511067168) (lf 139103053766869)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 15435874311) (lf 4228243495) (lf 4228243495)) (lf 98531217785703672605851654) (lf 141302345375905)) (node (node (lf 12416458901) (lf 3309873) (lf 12416458901) (lf 12416458901)) (node (lf 11437260579666835947558) (lf 119858981978166) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465223) (lf 15638257893)) (node (node (lf 8191210140627843104918) (lf 3277145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95507501207548606221221916) (lf 123159932829786) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 120960574849172) (lf 13503584176538181550126))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 1044936279761125512) (lf 13422362629) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 141300197630113) (lf 53332690034719)) (node (node (lf 5570207763) (lf 3244301) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 12482723857) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 59930430971941)) (node (node (lf 10404368998033204142098) (lf 3277113) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524816023607) (lf 126456320278586) (lf 66524816023607) (lf 66524816023607)) (lf 16040714439) (lf 16712016073)) (node (node (lf 8265006124671624773776) (lf 3391845) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9298023808194401697948) (lf 15705342052) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6510272597) (lf 9372026984762366017742))) (node (node (node (lf 1646729) (lf 141304358887647) (lf 1646729) (lf 1646729)) (node (lf 1053937981860438178) (lf 16107044869) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 140202833862871)) (node (node (lf 10537312403) (lf 3162391) (lf 10537312403) (lf 10537312403)) (node (lf 3557187619) (lf 15435874321) (lf 3557187619) (lf 3557187619)) (lf 1044949476249747592) (lf 57731273482279)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (node (lf 12953526453) (lf 138551351017536) (lf 12953526453) (lf 12953526453)) (lf 132505178579145) (lf 132507057873125)) (node (node (lf 55528894275619) (lf 3375473) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216705567) (lf 139654083887216) (lf 69823216705567) (lf 69823216705567)) (lf 52233044189211) (lf 13577312604388730732592))) (node (node (node (lf 918828892453732484) (lf 141304224751857) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218155) (lf 12482723847) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 6510338141)) (node (node (lf 10256777044239291965446) (lf 3227941) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11363464596172608782372) (lf 116560312827956) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 4228112411) (lf 3178833) (lf 4228112411) (lf 4228112411)) (node (lf 12819325099) (lf 125358553464916) (lf 12819325099) (lf 12819325099)) (lf 102157552558725185994768402) (lf 9298240007368016167116)) (node (node (lf 56628003266595) (lf 3506553) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866551) (lf 53332555816989) (lf 9445818463007429755056)))) (node (node (node (node (lf 1204357) (lf 2089179) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 139269) (lf 12416589991) (lf 12416589991)) (lf 106115691421857) (lf 123709890928797)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 16107044871) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 9445746397716005126304)) (node (node (lf 101165137297544) (lf 3424565) (lf 101165137297544) (lf 101165137297544)) (node (lf 11437260579116744491030) (lf 15704965174) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731147) (lf 136904835915977)) (node (node (lf 10625612834976808796176) (lf 3440987) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139101174472891) (lf 131956025983066) (lf 139101174472891) (lf 139101174472891)) (lf 6376054855) (lf 132507192090799))) (node (node (node (lf 1220741) (lf 16980484317) (lf 1220741) (lf 1220741)) (node (lf 1342097980676988962) (lf 14362001413) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933595480224) (lf 69825364451415)) (node (node (lf 5570256915) (lf 3162383) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 13422362641) (lf 11879702701) (lf 11879702701)) (lf 99135754491495030974873608) (lf 13134568224772871192612)) (node (node (lf 981871590655615122) (lf 3506491) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1405189058732695606) (lf 138550948364346) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 62127843434569) (lf 16040943819)) (node (node (lf 3422855203) (lf 3408231) (lf 3422855203) (lf 3422855203)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (lf 8120967255) (lf 9372026984762097385646))) (node (node (node (lf 368669) (lf 140203773386943) (lf 368669) (lf 368669)) (node (lf 3020251173) (lf 16912449541) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 16107044881) (lf 3691405331) (lf 3691405331)) (lf 113813212455107) (lf 13208364209916567371846)) (node (node (lf 10805813397) (lf 3227973) (lf 10805813397) (lf 10805813397)) (node (lf 16711622837) (lf 119860189937736) (lf 16711622837) (lf 16711622837)) (lf 8855378520966094717072) (lf 139104127639781)) (node (node (lf 11611185315) (lf 3482023) (lf 11611185315) (lf 11611185315)) (lf 96114251527134608856825886) (lf 12765570287955625001034) (lf 132507192074449))) (node (node (node (lf 253959) (lf 141304224686273) (lf 253959) (lf 253959)) (node (lf 12684992677) (lf 13422362631) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 6510338081)) (node (node (lf 12282224791) (lf 3227943) (lf 12282224791) (lf 12282224791)) (node (lf 11363464596172608667668) (lf 125356405981236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 6375858207) (lf 3277139) (lf 6375858207) (lf 6375858207)) (node (lf 68723839311931) (lf 136353669906516) (lf 68723839311931) (lf 68723839311931)) (lf 5704933397) (lf 9298226494919463764140)) (node (node (lf 10847144907794593103878) (lf 3375485) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9371810785588751548590) (lf 68725718605853) (lf 203416228479026)))) (node (node (node (node (lf 1335431) (lf 1794235) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 12080021509) (lf 11879620745) (lf 11879620745)) (lf 141300197744825) (lf 139103053717661)) (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 16912449543) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 6778806339)) (node (node (lf 32437673631771) (lf 3359031) (lf 32437673631771) (lf 32437673631771)) (node (lf 104465954168998) (lf 139650191573046) (lf 104465954168998) (lf 104465954168998)) (lf 100949364644900102929465414) (lf 132506789388489)) (node (node (lf 123705863954589) (lf 3211615) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 125359358771296) (lf 106115557138589) (lf 106115557138589)) (lf 47834326425623) (lf 140203907735759))) (node (node (node (lf 73735) (lf 2089087) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 15033171973) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 69825364418639)) (node (node (lf 10403111059) (lf 3293455) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 14362001425) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614601) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3162431) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297269) (lf 117660629778496) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 6644097059) (lf 3539303) (lf 6644097059) (lf 6644097059)) (node (lf 69823350956091) (lf 138553901154406) (lf 69823350956091) (lf 69823350956091)) (lf 8120868937) (lf 62129856946257))) (node (node (node (lf 1286289) (lf 141304359002337) (lf 1286289) (lf 1286289)) (node (lf 4094042157) (lf 139271) (lf 4094042157) (lf 4094042157)) (lf 97926090784102505085681668) (lf 140202699579551)) (node (node (lf 14295670933) (lf 3408159) (lf 14295670933) (lf 14295670933)) (node (lf 33538930286643) (lf 16912449553) (lf 33538930286643) (lf 33538930286643)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 14832345237) (lf 3227975) (lf 14832345237) (lf 14832345237)) (node (lf 2039993) (lf 15705112648) (lf 2039993) (lf 2039993)) (lf 6107603027) (lf 139104127639725)) (node (node (lf 125905692565667) (lf 3473779) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 12765570287405265141786) (lf 141303419347121))) (node (node (node (lf 647199) (lf 141303956119745) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 14362001415) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 141302345490653)) (node (node (lf 118209782145171) (lf 3195179) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241058964) (lf 136351522422836) (lf 103366241058964) (lf 103366241058964)) (lf 15906480331) (lf 66528037642341)) (node (node (lf 12819112095) (lf 3490133) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860061) (lf 123159664394326) (lf 68723570860061) (lf 68723570860061)) (lf 6241820741) (lf 62129856897103)) (node (node (lf 12282355879) (lf 3473789) (lf 12282355879) (lf 12282355879)) (lf 9371806279240076607646) (lf 68725718556749) (lf 141303956185273))))) (node (node (node (node (node (lf 155655) (lf 140754200363192) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 3408255) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238779568176) (lf 139103322218715)) (node (node (lf 1695889) (lf 9482770506746634698944) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 15033491552) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 141302345474257)) (node (node (lf 12416376981) (lf 3211569) (lf 12416376981) (lf 12416376981)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (lf 15906480325) (lf 132506789404901)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311901) (lf 136353804124246) (lf 68723839311901) (lf 68723839311901)) (lf 14765695124) (lf 69826438291503))) (node (node (node (lf 873787397950718084) (lf 208915598770236) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099600830600) (lf 12483338298) (lf 828759099600830600) (lf 828759099600830600)) (lf 141300197728441) (lf 1826911)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 12080783412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466154191170060422) (lf 59930430972003)) (node (node (lf 50031738740763) (lf 3522871) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 136905372803273)) (node (node (lf 15100813469) (lf 3490145) (lf 15100813469) (lf 15100813469)) (node (lf 139100905971869) (lf 138553498501216) (lf 139100905971869) (lf 139100905971869)) (lf 14430027926) (lf 140203773485231))) (node (node (node (lf 1237127) (lf 1720444884026638398) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 15436128358) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 46732801187861) (lf 3227925) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 15033573472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 936859236700815496) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3408193) (lf 4093878293) (lf 4093878293)) (node (lf 16711622839) (lf 15705047104) (lf 16711622839) (lf 16711622839)) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 11476983971) (lf 3285391) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956063) (lf 17047568510) (lf 69823350956063) (lf 69823350956063)) (lf 1549304248956272712) (lf 13577312605488510992432))) (node (node (node (lf 1417373) (lf 141304358904033) (lf 1417373) (lf 1417373)) (node (lf 11879686315) (lf 12080701492) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 9371954918370892693662)) (node (node (lf 47832447049751) (lf 3391779) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286613) (lf 102266661453876) (lf 33538930286613) (lf 33538930286613)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455803985946) (lf 117661971955796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5839151123) (lf 139104396091565)) (node (node (lf 125906229502117) (lf 3424633) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 53332555817045) (lf 8892402629997261095088)))) (node (node (node (node (lf 548883) (lf 2072795) (lf 548883) (lf 548883)) (node (lf 12416508069) (lf 57349) (lf 12416508069) (lf 12416508069)) (lf 11806208974138999439392) (lf 121510733455517)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 15436144742) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 1153045214564942032)) (node (node (lf 828750302433935496) (lf 3326257) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579666835947542) (lf 123157516910646) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6376005711) (lf 136905372803303)) (node (node (lf 1318945) (lf 3342681) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 125358956118106) (lf 106115557187765) (lf 106115557187765)) (lf 1761367) (lf 132507192090855))) (node (node (node (lf 303109) (lf 1711436585126035516) (lf 303109) (lf 303109)) (node (lf 1044936280432230536) (lf 13422862408) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 1812127763) (lf 3260685) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 12483436602) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 4899528773) (lf 13134568226422340206660)) (node (node (lf 87421711769747) (lf 3359035) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023605) (lf 15704997946) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 9150666052579048063176)) (node (node (lf 1335331) (lf 3424613) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 131956697071716) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 5839167561) (lf 9372026984762366017710))) (node (node (node (lf 237585) (lf 141304358756543) (lf 237585) (lf 237585)) (node (lf 1053944579064430763) (lf 16107217008) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 123710025162911)) (node (node (lf 12147925139) (lf 3211543) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 15436226662) (lf 3557187603) (lf 3557187603)) (lf 1044949476249731208) (lf 61029942616103)) (node (node (lf 10537361557) (lf 3490115) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184565) (lf 139650862661696) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353741) (lf 139104396091627)) (node (node (lf 55528894341157) (lf 3408241) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672815) (lf 138555109113976) (lf 69823216672815) (lf 69823216672815)) (lf 51133398278219) (lf 141303419363565))) (node (node (node (lf 253969) (lf 141304224751841) (lf 253969) (lf 253969)) (node (lf 11879686309) (lf 12483354682) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 53332690051153)) (node (node (lf 10671546515) (lf 3309861) (lf 10671546515) (lf 10671546515)) (node (lf 11363464596172608782356) (lf 117659824472116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 1908841)) (node (node (lf 6375596059) (lf 3211601) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844155546) (lf 126458065109076) (lf 855787295844155546) (lf 855787295844155546)) (lf 1744981) (lf 9298240007368016167084)) (node (node (lf 56628540137507) (lf 3539321) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 68725718605909) (lf 811091)))) (node (node (node (node (lf 1335429) (lf 2089147) (lf 1335429) (lf 1335429)) (node (lf 15637815463) (lf 1187845) (lf 15637815463) (lf 15637815463)) (lf 141300197744829) (lf 139103322218701)) (node (node (lf 1187857) (lf 3293443) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 16107233392) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 1153045214564843680)) (node (node (lf 101165808402568) (lf 3473717) (lf 101165808402568) (lf 101165808402568)) (node (lf 105015777091735) (lf 131953610063926) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 16712016103)) (node (node (lf 10625756950164884652048) (lf 3490139) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 103916399665325) (lf 136354072559706) (lf 103916399665325) (lf 103916399665325)) (lf 6376054807) (lf 140203907735783))) (node (node (node (lf 1351813) (lf 16980353213) (lf 1351813) (lf 1351813)) (node (lf 1342104577880981547) (lf 14362386518) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9445602264933327044768) (lf 52232909938719)) (node (node (lf 82814444134824463330082835) (lf 3211535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783085) (lf 13422960712) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614661) (lf 13134568226422339960868)) (node (node (lf 1286173) (lf 3522875) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 139650460008506) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 6644080675) (lf 3424615) (lf 6644080675) (lf 6644080675)) (node (lf 35738356244535) (lf 15705358438) (lf 35738356244535) (lf 35738356244535)) (lf 8120885321) (lf 9372022478413690945710))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 4094009387) (lf 16912523388) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 140202699612375)) (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 16107315312) (lf 3959840803) (lf 3959840803)) (lf 120410416455883) (lf 13208364209916567371814)) (node (node (lf 12684894365) (lf 3342661) (lf 12684894365) (lf 12684894365)) (node (lf 1581241) (lf 123158724870216) (lf 1581241) (lf 1581241)) (lf 8855446076609906966672) (lf 130307900350669)) (node (node (lf 12148056227) (lf 3359091) (lf 12148056227) (lf 12148056227)) (lf 106115691405495) (lf 12765570287955625000986) (lf 132507191877809))) (node (node (node (lf 385031) (lf 141304224555201) (lf 385031) (lf 385031)) (node (lf 15906218149) (lf 13422878792) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 6510321697)) (node (node (lf 14429708439) (lf 3309863) (lf 14429708439) (lf 14429708439)) (node (lf 103366442524836) (lf 126455917625396) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 66528037642343)) (node (node (lf 86441664369572614550798358) (lf 3375445) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (lf 51132995625029) (lf 9298240007367613317292)) (node (node (lf 11745419427) (lf 3391869) (lf 11745419427) (lf 11745419427)) (lf 9371810785588751548574) (lf 68725987057749) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 1144052859522465978) (lf 1597575) (lf 1597575)) (node (lf 15637815461) (lf 12080685108) (lf 15637815461) (lf 15637815461)) (lf 106115691323553) (lf 8265136760400524181660)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 16912539772) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 6778806307)) (node (node (lf 50029859676187) (lf 3408183) (lf 50029859676187) (lf 50029859676187)) (node (lf 104465954168982) (lf 105565599039546) (lf 104465954168982) (lf 104465954168982)) (lf 14027448523) (lf 16175145189)) (node (node (lf 12953329823) (lf 3318163) (lf 12953329823) (lf 12953329823)) (node (lf 139101174472885) (lf 126458870415456) (lf 139101174472885) (lf 139101174472885)) (lf 12617996332616565440534) (lf 140203907735727))) (node (node (node (lf 188423) (lf 69826438225983) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 15033475168) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 69825364418591)) (node (node (lf 84672462880915) (lf 3326223) (lf 84672462880915) (lf 84672462880915)) (node (lf 12953460909) (lf 14362484822) (lf 12953460909) (lf 12953460909)) (lf 128106595147913) (lf 129757943210180)) (node (node (lf 6241361947) (lf 3211583) (lf 6241361947) (lf 6241361947)) (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (lf 101553310987325458780586000) (lf 62129722662957)) (node (node (lf 6644129827) (lf 3211625) (lf 6644129827) (lf 6644129827)) (node (lf 35738356211759) (lf 139653412798566) (lf 35738356211759) (lf 35738356211759)) (lf 8120967241) (lf 62129856946225))) (node (node (node (lf 1417361) (lf 141304359002305) (lf 1417361) (lf 1417361)) (node (lf 7315267629) (lf 1187847) (lf 7315267629) (lf 7315267629)) (lf 97926681079912863791333380) (lf 9371954918371161194702)) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 16912621692) (lf 31339638579237) (lf 31339638579237)) (lf 129207314768067) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3342663) (lf 14832607389) (lf 14832607389)) (node (lf 1531963) (lf 131954818023496) (lf 1531963) (lf 1531963)) (lf 5704933443) (lf 139104396091621)) (node (node (lf 125906229436579) (lf 3539315) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372719) (lf 14967087323) (lf 141303419314385))) (node (node (node (lf 647215) (lf 141303419248833) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 14362402902) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 123710025212065)) (node (node (lf 118209782210711) (lf 3244331) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163456660) (lf 138550545711156) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 62129454227529)) (node (node (lf 14966595743) (lf 3359063) (lf 14966595743) (lf 14966595743)) (node (lf 35738221977645) (lf 125358687682646) (lf 35738221977645) (lf 35738221977645)) (lf 6241820693) (lf 62129856897071)) (node (node (lf 15503581351) (lf 3506557) (lf 15503581351) (lf 15503581351)) (lf 1581121) (lf 68725718556701) (lf 17181909224))))) (node (node (node (node (node (lf 286727) (lf 140754200363192) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 3441023) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238779568160) (lf 123709890977949)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 15301640199) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 123709890896033)) (node (node (lf 10805764233) (lf 3244337) (lf 10805764233) (lf 10805764233)) (node (lf 34638307680295) (lf 116560447045686) (lf 34638307680295) (lf 34638307680295)) (lf 15906611405) (lf 136904835916005)) (node (node (lf 14966579351) (lf 3178841) (lf 14966579351) (lf 14966579351)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (lf 14295793812) (lf 13503521126143398363182))) (node (node (node (lf 1089541) (lf 208915598639164) (lf 1089541) (lf 1089541)) (node (lf 1044936280432230564) (lf 12885426181) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 141300197728433) (lf 53332690034775)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 12214255633) (lf 1450033) (lf 1450033)) (lf 8486466157489704943750) (lf 57731139264549)) (node (node (lf 50031738707987) (lf 3178809) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558581) (lf 123157785346106) (lf 35737953558581) (lf 35737953558581)) (lf 14966972619) (lf 16712081641)) (node (node (lf 123708011454621) (lf 3514795) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 139653010145376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122060220711062) (lf 140203773452495))) (node (node (node (lf 1368199) (lf 1720444884026638398) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 1916933) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 10182836931262867980292) (lf 3277077) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 15301640209) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 6241361941) (lf 3440961) (lf 6241361941) (lf 6241361941)) (node (lf 16711622839) (lf 131954281152576) (lf 16711622839) (lf 16711622839)) (lf 132506252353743) (lf 13429734148748914294828)) (node (node (lf 93469629776035) (lf 3309935) (lf 93469629776035) (lf 93469629776035)) (node (lf 69823216705591) (lf 136355548954736) (lf 69823216705591) (lf 69823216705591)) (lf 1794139) (lf 13577312605488510795824))) (node (node (node (lf 1679517) (lf 141304358904001) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 12214255623) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 9371950412022486253726)) (node (node (lf 10256777031044682629126) (lf 3178789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (lf 7315497035) (lf 127558852591782)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (node (lf 11584825526706189451290) (lf 119860995244116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107586627) (lf 139104127590605)) (node (node (lf 8412526040113556504708) (lf 3449251) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 53332555817037) (lf 9445818464107209818288)))) (node (node (node (node (lf 548899) (lf 2072763) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 1105925) (lf 11208532105) (lf 11208532105)) (lf 106115691421881) (lf 123709890928845)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1916935) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 1013431976714698912)) (node (node (lf 87970997764232) (lf 3375413) (lf 87970997764232) (lf 87970997764232)) (node (lf 11437233557518980268054) (lf 125356540198966) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449747535) (lf 132506789404873)) (node (node (lf 53330676293663) (lf 3359067) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187757) (lf 126458467762266) (lf 106115557187757) (lf 106115557187757)) (lf 6376054867) (lf 140203907735787))) (node (node (node (lf 565253) (lf 17249050861) (lf 565253) (lf 565253)) (node (lf 1044936280432214152) (lf 14227767301) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 9445602264933595545776) (lf 69825498701903)) (node (node (lf 5570224147) (lf 3293453) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 12885426193) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436416071) (lf 13134568226422340206628)) (node (node (lf 102814874558611) (lf 3391803) (lf 102814874558611) (lf 102814874558611)) (node (lf 11511308769138242404404) (lf 131953878499386) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 8781650092566125297862) (lf 16040960235)) (node (node (lf 2617548835) (lf 3457381) (lf 2617548835) (lf 2617548835)) (node (lf 9298010295745849426076) (lf 136354743648356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120885333) (lf 8855513644349823500462))) (node (node (node (lf 368657) (lf 17114718431) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 16643981317) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 140202833862863)) (node (node (lf 14295408787) (lf 3227927) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 1916945) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 61029808365607)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (node (lf 1515701) (lf 116561655005256) (lf 1515701) (lf 1515701)) (lf 132506252353737) (lf 132507057873101)) (node (node (lf 10773132750418740527108) (lf 3441009) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 69823216672799) (lf 139654620758136) (lf 69823216672799) (lf 69823216672799)) (lf 51133398278171) (lf 132507192107217))) (node (node (node (lf 385041) (lf 141304224751809) (lf 385041) (lf 385041)) (node (lf 12685025453) (lf 12885426183) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 53332690051105)) (node (node (lf 12282159251) (lf 3162407) (lf 12282159251) (lf 12282159251)) (node (lf 11363446580124630417428) (lf 119858847760436) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 62129454243941)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (node (lf 1548349) (lf 15705210964) (lf 1548349) (lf 1548349)) (lf 6241820755) (lf 8855504637150434525356)) (node (node (lf 56628540203047) (lf 3187075) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 51133398294557) (lf 811059)))) (node (node (node (node (lf 1597573) (lf 1925339) (lf 1597573) (lf 1597573)) (node (lf 15637880999) (lf 1089553) (lf 15637880999) (lf 15637880999)) (lf 106115691389105) (lf 139103322218653)) (node (node (lf 270353) (lf 3326211) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 16643981319) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 1153045214430625952)) (node (node (lf 101165808386184) (lf 3506485) (lf 101165808386184) (lf 101165808386184)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (lf 7449731143) (lf 15638257865)) (node (node (lf 87046201075363972919820304) (lf 3178845) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103916399665309) (lf 138553095848026) (lf 103916399665309) (lf 103916399665309)) (lf 5839052823) (lf 132507192058063))) (node (node (node (lf 1613957) (lf 141304224522429) (lf 1613957) (lf 1613957)) (node (lf 96218878664867) (lf 14630469637) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 69825364451407)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 14227767313) (lf 12953460911) (lf 12953460911)) (lf 128106595147973) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3277117) (lf 2214830107) (lf 2214830107)) (node (lf 12416639157) (lf 109964048269376) (lf 12416639157) (lf 12416639157)) (lf 62127843418185) (lf 1941613)) (node (node (lf 2886000675) (lf 3457383) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244527) (lf 131956831289446) (lf 35738356244527) (lf 35738356244527)) (lf 6510256201) (lf 1974385))) (node (node (node (lf 630829) (lf 141304359002361) (lf 630829) (lf 630829)) (node (lf 7315234859) (lf 17046683653) (lf 7315234859) (lf 7315234859)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 12147990677) (lf 3244315) (lf 12147990677) (lf 12147990677)) (node (lf 3959840787) (lf 16643981329) (lf 3959840787) (lf 3959840787)) (lf 129206509478091) (lf 13208337187768711561254)) (node (node (lf 14832378013) (lf 3162439) (lf 14832378013) (lf 14832378013)) (node (lf 16711688377) (lf 125357748158536) (lf 16711688377) (lf 16711688377)) (lf 8855446076609772716176) (lf 130307900350637)) (node (node (lf 15369281699) (lf 3391859) (lf 15369281699) (lf 15369281699)) (lf 106115691405487) (lf 12765570287955624935450) (lf 132507057856721))) (node (node (node (lf 647175) (lf 141303956250849) (lf 647175) (lf 647175)) (node (lf 15906349229) (lf 14227767303) (lf 15906349229) (lf 15906349229)) (lf 8412670170696942895236) (lf 12986944728738600452128)) (node (node (lf 14429905047) (lf 3326247) (lf 14429905047) (lf 14429905047)) (node (lf 103366442524820) (lf 15704948788) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 62129454243913)) (node (node (lf 10805829787) (lf 3391829) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860085) (lf 139652204838996) (lf 68723570860085) (lf 68723570860085)) (lf 51132995624981) (lf 1957999)) (node (node (lf 12282290339) (lf 3416479) (lf 12282290339) (lf 12282290339)) (lf 9371810785588751483038) (lf 68725987057741) (lf 8121032761)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 15637880997) (lf 12214255621) (lf 15637880997) (lf 15637880997)) (lf 141300197744817) (lf 9298167940976811278492)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 17046683655) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 50029725442067) (lf 3424567) (lf 50029725442067) (lf 50029725442067)) (node (lf 101167352037526) (lf 109963645616186) (lf 101167352037526) (lf 101167352037526)) (lf 14027448519) (lf 136904835899593)) (node (node (lf 15100813471) (lf 3342687) (lf 15100813471) (lf 15100813471)) (node (lf 139101174472877) (lf 15705309280) (lf 139101174472877) (lf 139101174472877)) (lf 122609976533143) (lf 140203773485287))) (node (node (node (lf 319495) (lf 210015244632158) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 15301640197) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 105784551419033653416149022)) (node (node (lf 1220629) (lf 3490067) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 14630469649) (lf 16174686381) (lf 16174686381)) (lf 128107132035269) (lf 129757943210148)) (node (node (lf 2214830101) (lf 3277119) (lf 2214830101) (lf 2214830101)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 87650737709102135901454371) (lf 3309933) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356211743) (lf 16108044400) (lf 35738356211743) (lf 35738356211743)) (lf 1549291054145634376) (lf 62129856913457))) (node (node (node (lf 1679505) (lf 141304358969585) (lf 1679505) (lf 1679505)) (node (lf 4094009381) (lf 1105937) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 8265145767599913156766)) (node (node (lf 7822230220957683957892) (lf 3211553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661834789) (lf 17046683665) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 1302559) (lf 3408201) (lf 1302559) (lf 1302559)) (node (lf 34638576115739) (lf 136352864600136) (lf 34638576115739) (lf 34638576115739)) (lf 5704933395) (lf 132507057823949)) (node (node (lf 12148121765) (lf 3252619) (lf 12148121765) (lf 12148121765)) (lf 106115691372703) (lf 14967070875) (lf 141303419314353))) (node (node (node (lf 9961593105864873607174) (lf 9482770506747171700960) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 14630469639) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 141302345490641)) (node (node (lf 7896026205551422750854) (lf 3260715) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (lf 14832771277) (lf 66527500738633)) (node (node (lf 10671579287) (lf 3408215) (lf 10671579287) (lf 10671579287)) (node (lf 35738221977629) (lf 126458199326806) (lf 35738221977629) (lf 35738221977629)) (lf 12544200348022960848916) (lf 69826572574799)) (node (node (lf 15503646887) (lf 3539325) (lf 15503646887) (lf 15503646887)) (lf 35738356260913) (lf 105180088500219139439820828) (lf 140754200363192))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x283450f80e9119622244c385c318c2244448a889b113e257c4d784b31a9233a2630cc5f1446318418e4d4d805a00ac16382ef121e244c452889d140227e46a64d13805a00ac6894d4d8c4a351c52b88570caa294c51b838118d5351e1e088429a4f279c4c04c999932352a4beca0312f9326664c8d27144e21ec6a34d2799320d4c6a58d2714ae30fc6a3ca3b0b62351a6a5c3531001349e64c835301c2352c50f8d27100628ec39585b11455352e64c85950782210c50088a5135231fc6a48ca18612292a64cc353100620040708ca1144e326450f8cb9189a108410c811499330d4c40088791496218c52b880306131bb439087151a8228fc52183090d321de464c8c669a87311c4d44ca194660d4c401880101c228541fe8d43143e32e41d9872b145635346508d4594ae30fc6a28d4a9a9b0d4c400886d1882352e51d85b7145d3526376870d0e3234fe69f8a429a870ff41a988031002038450a8d4314ae30fc51d8d45145e16dc6a3ccd1145535161a98c3f01b6168c08885850cb6055c0d54c4186a6200406d8c410b09350e1e08d1710d6292c6a0c6ed0e421c5451f8a4318ce1de44d78841113e282268bc3c119430ff441d86ed0e421c543938a3f148622146338d17194134fe6338a3e927f01fc1e888b9138a24fa69ec1e90db134ee0f1871d0d7d34e624186d29a6f153c62a4d3583c61c74699c74b0d7d33c62868cf09a630d246464d2f914627b262ccc59148534b615b842c933f0e3417a48bd933e226603f8899117934ae1bb83629a530bcc1c0837114a6203c5114d279972313419d8803076607a46614d2599ce28da691c4450945348616382ee9a3f0cec4014d1d8ebe01aa675c5a519d6125c3bc8a429a371fe44f088a5140221043bc8a4b0a9e1fe44f089e313ca229444d889d140226ac4a3884118ce102c3bb8a3f054e291c38d874b0fc934663c1883e9a2f31d44d44d158702344e1798d119a16209a633c02f005a319a687c46f0d7934363af87ea99c71d8c6714d0b980a244a684c7791a0f1a643694d058d321b5a681c6990ef21bbc36a4d0187aa0c7267fc1ff0dc533f6316884299f7125c3704cf9907e31d44d04cf7853e024a67ac33b100133ce676894499e3143c41f4cef869a2002676c9f7122133ae2d285a3092e18945218cd799ae20fa674c53b1495339e32085a299cb27dc4d54ce38eca01aa63ccbfb0ef231e2670c7250ff9337e521862519bb125c2d34cdb88d6160a48dc91b1406250a66cc89d13c9335e63b8bfa99ab240c469c9ef11a5334e4f289e7128d331e3128cc699a31cac63f4ccf9086146442048d593e22352666c7390dde310a269c4d30895332e63b884299931dfc41f4cc7914a28044214cc5858610d2660c02d00560e04179890f122233044894cc38dda218452b81ff0e421cac5218a3f145632842418699141226dc36b4cc1914a226c44e8a01128a27e442084050f7a209265fc1e3197b1c8c35f4cbb88e201aa65cc33b063932de1b98826996b1e543f14cb388ca160a3b4c76900d532c638a8caf86ae1ffa656c1c3049532ae312883e9953209c653c9e3194b27dc4fa4ca390f61ff2650c87710821de45254c9f8c9a168a64ec6251085326e42f87fc993326ac36a889b1365325e3148842992b0cd418e4c938a9e1a52648c64b0b45323e32b85a8991b0b0c21b4c8b8eee1b8a644c37106c1321e4518918990b0e7c0354c83866e0c7a640c86f100125de4fb897698ff0d444014c7d8c22160a63dc34903c6089a63cc84118ef278463aca03140131ce39c8a3e98e3311c4f04c6f8f9231b64f289e7139d224e449812a98d717a44134c6989021b4a633c6990d61319644488f9046523ce4ef88f298c70d043ff492d914a24b2630ca15141e0fa41f3809298bf0b2462ec02d00560bba62dc341100131665158c57892e169262ac46f0999314e38387fc98a3193434a4c4f892e1b9a4adc9df12b530c6434864b0d2923fe61889109127236444988ff0465313619d831e989721dc3fe4c4985920ddc1754c47940626c2622c4570d61310e34c86ae9883036c1a9883705ed30fe4308800987b0e640354c3b8d821afc282876100d530e636086bf0a0a11ca61ac52b186930de3d4852b012530d61518092986726ac618c9f713c526de4e989b6985f16b45aa4c2d913e26ba615c46b17a530a639587fc984f1bb43fe4c1f8022073460f4c25889a161a45ac8b511530164446c88d1151308e44380109843004460fc059110e27bc4534c1d9406246a60dc96313de25aa3acc75b0eb201aa60cc3c71081305e39c8c1587022092609c4970b41304622b8b54981f19645e94c0d83da07bc605c01100fe222c4f888b4981322d403f4c079046301644e89f8980707ec0498c01813a027c5ffc34302292ff607b85a497f71bd43fc4bf9892e2fde0ff86e697eb1bec3fc4bf381aa161a5f8c1d505f12fbe06d858697db2bd437a8af897bf2f7c5ee4beb865a2c0a5f4cb6d0dea2dc25efc1e317bd2f9e5e9858308de2f965f28b7b0b7a2d425f2c5b317c716d45aa4be1960a16d45844bdf864a0bd45eecbdb16060cb45714bdb86520cac5734bd997b22ebc5dc86ef178d2f665ec8ba90dea2eb25ecc6f10df62eda5ebcb7d0b662e6a5e9cbd317aa2d942d98b6897ab16e42d78b7a97a72dcc5c285ab1745) (ReplayFast.packedGroup 6 0x5f40498497148606340008a1b00520ff419681ab0d02192c52b897b1a92346a4bdc6ed0dea292c15c87e9054208b2198c0e10096245c08981151356286c0008a15141e009c62b85a5019e290c23e8493091e168c012817d012607d44bd8a27056e08b425c831f143e0ca4198497b81c204542d1817d0002315c52185a508fa044c0a98a1507fa0cb40d586810661245e00089ab143600b4015832506aa0d0c5138a1f058e0bbc4878911122e229444d88a11402278c4bd8d13145e16e451d87f901c234942d386250c96351c52b4d258dda00a400080e1092e124c52186f10dea28fc5258a15141e00bc0158ce70a9e28dc2ad857f0bc617b434b868d14a605f43ae80930fd60a5c3f04d13864a00b44d58a1b000200ac1a18a1f058e0bbc488889b13c6038462b85a51486123c3fc804b0002285450780270dda1bc437a889d147e292c25a8587019e036401281d7187526ae00089ab14660d3c02580e10226036c630c5af145d26ae1a7804b0002038408980db145e26ac601c5b9147526ae00080e100960d3c08980cd022a067c0d48a271a261bb43918717147e290c63389ab1136278c6018c610ff1300e0708a0f1906300c24985a49a27344c26586810b4d344e50a8a0f004e124c2478093004a0754675c1f50455337e0fb831e998707fc18f4ca194961bec51f496193a62582630c32b143d316650a8a0f004e1bb437f87010df228fc5258a43187612740eb8024913f1924344c4930b4d00a60008689145e16ec51585af146616e451d8029064a03846504689805200043448a330b6616d451d8a2b0096216e192800101c2045408981a901b6289c1968a1a8d1303842d285a30a5200a41928001142a283c34486830c9a044404980db14360cb41948a27143e1a2e1ee8c0306411a2607085a50b4614a40148325000228545078027147616f4515848f00960454089815302fa036c06781ab0126286c012842103ea0ca41908a1e8b2f1e5c37042b381c23182014c689143600040708a15141e009c0148a330b5e16cc2da85970b2a28bc51d8a2b0096216c08a811302a6067c34580cf0662290c38b84cd099611142358495004a01ac04981f9056608b2198c00101c200b4015889d0ff227844f188a5113626c448882ef0fde0b1c198489d8dda1bc4266846f147d216e000802d00560d541a18a27143e0b1c177890f1222244c452889b113a28044f189f91a8e1fe452b86ed10ca216c5258a530df60e0451f882508de1cdc35e4029800203840148a2f0b7216ec51d8a2b194203846738a370ab600043448a1b005e00b401583550686289c50f82c705de243c4888917114a226c4508a0113c625ec2bf85ed14a6216c4388a571496351c5fd8cde805300040708a15141e00bc01680290b4a168c23e86250a5231646618c910d0619ec3268a57022a024c0258a2b19d6290c0fe8d130dc61bb4388870b0ff2292c51f89e113c627a4452889b113e28044d58961107e1ad43dd84b29a271ddc3cc883f1496280438088a513c21fe2675ca0f0d8e128c2228582998703842d285a30a5231640008a15141e009c51d85bd1456123c02581150226054c0be80cf0356024c0128421085607d411682250e52070c52582a519d6212c52b4c5981c2168c31280010d12286c016802b06aa0d0c5138a1f058e0bbc48788a51402351c52b8c91147616f462c8625000200b401583550686289c50f82c705de243c48888a5113628044f18d4717f6295c525865510b228dc52983810bd2344a65cc46f0b1531361e38cfc8d130d3c00080e1189a28cc2d985af147628bc06d81110d121612626c34f000203846268a2f0b7216ec51d8a2b1943012c6a68114989b000407080db022616142d1804b0cf628ac4d7c5bd1475257e1e08840919707a437145c388de161a200c3530ffd000652785c300020c944004331943e1b5c184c1e9063d00062e18a4f00020c94070802f005a00ac01483050dda0cc4513887b10de218c43c8a3b14a6295c5258309143e340451182c906ee0bc448889151136227c4af89af1a8a28ac29d84b308fa165c2d28a3286631bb439087150e561c9c51f8a431456292c63389ab135a226c44e89cd13f2305c529885710da295c51d87790a761f242008d40865f03a44114305864a200a074cc7513e5000650d85c3149e0004192880301c203a450f8cb9189a0ecc0f48cd1198628ac2d88a3a81d31bb418287210e2a334451f8a4314561a642418c671a861b5a000ca4f0b860c944018001141a0cc45138ca101d20cbc46589ef124d0cc65198a4f0b860c9450d88030002283469280e91196222449383309a9b1a0c2d14d458dda1c7c3898d3e9a4b0ff419280e1142a33443938a2b14960c246a245c3949e170c64c4cc1858e288c6808a1e99330d6c40045c3949e326450d80e10b860d6c6928a3b10f621b443b8861144e294c5258a57198235261d983c1063a287a692c35b0b6228ac68bc72b100533a63168d468b87293c519835b1932286c07088030b861cac51585b7147621ec4368a2714a60e0468985ed1a49170e527835b1006000450685c31476170461f887b10da261c52b8a271112345c46580e88b8728cc0708a4f0b460d6c64c8a1b1006170c6a68a271943218c43c8ca114ad170e51980e1149e168c2d2852908fa1bb401780290002)) (q (ReplayFast.packedGroup 6 0x226e44d8da590222b4262ac0a3013a31526d1c5b3158922862da8ab49137226c4508085010219943008666913736e46eb889b10022b6244dcdb91b5e2aa46d18da515ba2b8445086250bc6372c44d4dd79b7236bc5548da31b4a2b7457088a10c4a178c1928dd711362b626e2c5bd1569226e44d8ad51bbe376456448a58ef220fa44dc0a30142371437687f913c2278c452889b140227d441f88230eee1cdc3f34dc5814602846e24ddf97ea1ce46a24dd99bb237764528a011bb7210c1e38db09bb3028c050809d13c227cc3fc88230dda1cdc3f58ad50e02315455a4dd795520d646a58ab1154a351c1c08dc6988f311c4f94db99b4602140408db89bab1f0c6e9ca011ba3280c4e54dcf959a365455a4dcd87660dbc2164dcb813e02741928329154a372606d81169b8f03a44134dc58fd61fa439b87771b87208c6dec0e9107d360e051809d0dda1bfc6c14db59a8a1fe26d7cda31b4a2b7457086250bc636bc33d8dbd1b6a0cf45584dc18ff2278c44d89f51b7f209c6d68377155936d66da89f31a4a0cdc5524dbd8142027c6de8a01114a27cc413836f086e2b44558881906e62ab26dec0a1013e210c6d683b3155a10d41dd8ab09b771c043fc4daf9b4602140408dae9b7319ec6d74db793e636d64528a01108636ce1dd8db19b5a2ab26d7c5dd0cc536b640c8ad09b5732944d14da9813e02746d3c0f7068e04526d2c8a1010a020430586110cc5368e325805b00be1954404861e9b430b1c1754d9f813e0274192832b1afe2aa26cec44d0989366e39b86ac9b33125c5664d978b722b626cac0a3013a125c38984ca9b270f046a38d918616281c6c7c9e7123d36365038d8b93ce26d26c4c80b15a12286568880b1141361e07b833f0229361604f809d064a35fe07b81149143228402f805b0c4619043104d7b813e0274192811491432ae455e8d7b013a228404f81151142027c04e805b143235fc33d8353021e037c01087fd15722af4051809d010a298402f8a191b0a11e42d68ab50e26129c2624d858e3e35f26bfcab912462af2450cabd15722284491c5ab1589228655c8abd1af62ae4312867b1afe2a9404f809d00b6286445080ef068e037c08b48a181c22ae455e85590146027c04e808114c2017c50c8aa901fe0b1c01080b7022e0c941ac8ab11b0a248c45089850b3a16b423e8ab509961c7c23c84c49b0b0c341e083b515c220545564d7f813e02746bf8d8515b20d4c08b4d858b5e2af26c1c4cd1569360604f809d0102298407f8339022d35fe55e808114c202dc07f8cf51af535f62d68ab49af716bc56c4d79814202741a28ca09aef0d1418f4c3398661aba6bac2050dd535ce10286e69ae3203c4068aad158235be1dd8c969adb028404e86ed045d252620388a3914625226b5c62d107d35a6167830c980b30144d64d678a761f0a6b2c53b0f95358e050809d068a08ba6b0c4550d59357e2b188889abb0ed41864d5b817e0be26a7c32506220c3c1e082c71a9d356600888f1111727c444548b5916a01fa6abc25f04b210326aac2c70619354e1a8822e9aa30dc42034d4f954a0d245584d4d865a0b241b882ea9a931c5c37048a7914e01626a2cc0713c9350622b86ac98470b34444c889184534be1d9836f086534a61f084349a4b0e044134d1b80fe1e1c45d899d138d258e4f789628757111c27b847887530eac03283a89a27209c4f988a514023062686c54d1a19330619e8ca183fe08b2642c3a11909316628084fd0d79300e3cc82030dc526be19e831a8b2f127c2cb49ab8a0e01ac30b87729233140c23949178a0611e2488c79b0a8a1fa242dc35503520452345c39d05ed19f624a86e08663192434642b383523232014c0db022100060148a2b00020acc2da8a32856700040708a15141e0cc433e8a1b13560acc1968329144e287c2d285a30a5219343458092856700040148a2b0b7628bc33e8a1b13560acc513885b1222226c4f180e1066206a40888001005228ac06c80cf0b4a31643fc42b39356000433e8a1b066200a451580e1122e287c2d285a3198614a452182b30df2246469787f8935719f450d8331064a0d541a18a27143e245e016802b058e0bbc48788a51402038464885a314ae22763128d468cfb00a451580010cfa16ec517467d869e0cc407080db0222161433e85a2866300a451589af000100a61988a33000200a4630485b81c200b40158c028053012c07080291356286c1988a33122e0454000802d00562274650885b0352289c3fc89e3113624446944ca180020cc46508a3298070bbc62f8cc0913b0cc45198d130dda038402580291356286c1988a33122e0454000819f113a290c6018a15141e125404981fd045a0a5c3714d13800232862d98a3a922f0004016802b064a0d0c50f82c705de244444d89e30b6628ec2d78a2f0ff21bb40258001122e300e26584c90a9e11bc65049178002012c44e8a430dda28545078495122e042c0cf80931806292c37d8a3f08de1334343858a9807153c4bdc79905721fa248bc0010096227452184910dda038450a8a0f004e043c06780d9004a245c25a854f0a92292c03586fb03a61b0451f49178d2e1604266489d8dea22742a78a4a8663012c00080e1122e04541988a2f12f6289c0d48c0292f7285450780e10096245c08a811302a626ac2d284930b46) (ReplayFast.packedGroup 6 0x3ade0e181e69d6b012c0864eb38a1e1f2a758c04b02293abe2f488229d5b206412549f593ee27d44124eab81c21692754c1ed0d421b52753c5490d1d3a9640a8b769d4720645b74ea183c6267a74fc6250b413a7624785a09d37012c42d4e998e4e1ffa74bc7210ffd3a561b788249d271ce44124dd18e723a224d8cdd11361201639588049d2319242d04e8f89321682746c56116cd3a2e43e854f0fd13a263e28e87904a3a1665289cc9a3b11b435e476d8ec234723b5c76b00d21db24abc9ef12ad3a0e35786b50d36116a740c1ff063539fe16783c706c539f660c88411cf70eec5814e79840a0c8a1fac1850312168a1f9c3f5011a0fca73bc3cf1ceb18f44214e739baa3062738c7ef1c422102737c3e9186939b647f82ea9cd7186c30c806a9cd3185430b806a9ccf109420a831a9ccb019c03483a69cc706241fb4e618de21fe463886d69cbf0f7c079831c9cbb204c72dc81b166939665cc8e57902a2c9272acb2d06e62d1261ccc391ca700dc3604e518a021542727c2cf1c9b0ed418549d793ae1fca725c1d70d7d33de0238cf69c930ae43ce87e89c8f00cc01b85869c8b09bc1d34e4385920b1c5804e418d322ed2459c9ef1165138622384e09a871b4c6a186ac9c7f00cc01b85889c7b0aac3e54e3b85920baa71cc7251b6d38de0f486d6980f178c65b49ad8d5a301c4d64e358dde1ab2719c74b15a138c62d58ab892f3279c4bc4e2f93ce26b2710ce21141138b643188009c570f047134e2990f233ba713c2c71a4a0c9c7114c478e72342462388229c4b206c5564e2393f2363c186492592962492710c9b70da5387e3788d4f1591387607b8aa89c370ecc2194e1783c608926a0c6990e72350270ac3171c1f205c5684dcf8b722ae218bc89b0146027c02d805f062e187431088310d2936de051809d14c2021426584cd08c2129a6d7cc77107d26d670688429303168455e43179b120c5a450cd8d107d0c5e18b8ac91582226c051809f00b6017c2f18add0c3e1a5445083251b062b5439c882313f2279c4da898115b221846d78db715c22af42d0880308fa342438a8acc9b8337245524981914226046dfcd851579260618b8ac900b6017c30f889b0146027c34a88a11b062b5456e85e315821ce441189f913ce2604192809d0ac216d455a8115022e03842c080db098a2a9423e832d0b3a2ac4319886915c1360e43e887715622b646c0c32d1b3e3602450c89b0146027c02d805f0c3e1a5418b8ac10bc622846db8d8315b136de56488771b5e2b5455e86fd0dde373a6c1c8a10dda226c051809f00b6017c30f869515822b7418b8ac9013a178c6c186ff1bbe1bc42c08ab515aa2b34265886508fa125c5708abd0c661584500882313f2279c4c0859d01c2043a500c0a301421cdc6f887e49143226c051809f00b6017c30f869515822b7418b8ac90bc6280455e8daf11422b626d7cadd159221dc430887b15aa2b8455887390c6636dc4114a019136028c04f805b00be187c34a8add062e2b2450c8a610bc636bc56c887710c221ec2d18ad515c22ac42d0873908fa208c4fc89f313ce280c4da8a011a122b346ca849d1b5a11d45568587077602dc42080250eee1c546dcc1f90dc536be44d805b00be187c18b8ac915ba178c051809f0d2a22863fc8ddf13c62b544fb887d13ea385455843179136028c04f805b00be178c6c48add0c3e188434a88a1062e2b84430886510d2205456c8ad515622ab47078d9f13cb32dc48fcca70ff10c5e6c4805b00be187c3108add1142226c2f1831715b2247c5668d4f13ca2a946c28dc093cb178c44d89e49a9f1bb437c8dae93cb247c2d089e5088a2fba4f2ca61010a128c2378bee923f2b6441d80a3013e1a5456e85a3123e2a946a787051c2d247e2d180e10146027c34a8dbf13f2279c48f89e51b0a36e456a887d156203dc55483c11aa936166e58d851551353e0708add014202740f186bf045e08a439b833703d2208c55489f91b1e353a70bcdd911010c5e051809f0d2a21dc43d85a3062e2ac26d8c77710810c5e56a8db101c20eec65b89f913e6279c501891f140221043bb8779159a1c1c371880303d20c9418b83111551228644d80a3013e016c02f8d890c3e1a543108add0bc62284570886110ca21a440a8ad915aa2ac45568e0f196e27e44f389e50ff20cb46c048a195822af444d80a3013e016c02f8d890c3e1a5431988a115b221ec5588db71c2d386640c8aac9c2f226c051809f00b6017c6c4861f0d2a228456c887b15622b742f18e15996e36c2450cd8900be016c3108abd11421c8c62a4e138e3e3152708c77915a9383e37687011b5d383663b87f89b33028c04e86ed0dea36642654e0b8b7a2b62704c5bd1589274e50487c913a3274c4e84e078e12343a6c0cd811549381638d8d0e9c0721c434a4e018eba028c050886b1bff1c643f54dfd869e2a926fdc1e31bf31c2c3604df7877621026fac71b0fd522de45b807e9be71c1435e4df18f1a2b426f7c7770fcd37b63cf8ad0934b269c4d24db98ff22fec6dc8701159a2af46098ab49bd7278c5fd4de988d21af436e844a9bcf18046f2c5af1571378e39c86ac9b93027c04e83531b91378639b86be9bb3027c04e80db0696045a6ebc377104d36e65fa87f90b6a2b243768daf98aa2ad26c0c32b1af62aa407780db1b01))) (q (q (ReplayFast.packedGroup 6 0x2e242d58b76985f3c146178b689e0b16ac7824f6d9146282a7b5c71f0ff93da61e3830c9ecf0c9c1764f6592d23d8e502883e9ec314ac2504f5f90162d6a7aec80b177d3d6e4058bb49eb31c1c3704f57979e2e9c2d98b889eab03642c54f5388d2112a7a8c5b31e513d3e28f85509e9b2ec47a5c80b17553d262d98b869e8f0f2c1e488b49e8b202c5e04f43970e3d064058b809e7f2e5c79ec80b17213cee0648891118d3ce61a388009e6f202c57b4f35824e3082799c8c511553cc64058bc49e5f202c5894f2d815a176a795c7130ff93ca64058b9e95832b0400e801900362622793c2c912d13c964048f2390222f0a790c8cf116d3c7e53c8f1d92d2281278dc193112e238a78cc69912d13c5678a8f17171618cc5bd4f178c5218b45bc4f15974e2e243138b989e270b3c1854f118b0e11142d24f0b974617a45ca4f098cb2196c00e4eb78a4214a42654e7b876a0dcc20245358a7214d445a4e5381ba0e6c17b4d09974e17a45cc4aa1810a0204331429d853a0a840e34a9d84061baa54cc70f0dc12a5602480450b492a165428b2c952314a42534a89973e17a45c84a8195122a02546c3bb078e2c0a544c84314f239ea542ca7916252a0658e8d47160129a65348bbe94fb00d47294a79878e210a330cb2b16220b3c1e383608cbb1984047865c94eb11ac2624a7188c21312536c18701fd29a639c8baa94cb2e6c2f48b8c94c3161c0ad858294bf03ec18e4a5593b216cc4f74a4d9bae208c39c8af294732bc457685b315f528b603381309433012402386ea8b37166c1874a0f8e26200a501c2c71e1527de3778d08804b293401249ef946a27ba4f3ca3113cd277e51489de93bb28844ee49db94aa276a4ecca3d13b1275e52889d693ab29644ea49c5949227124d3ca2d134d267650e899c932b29144ca4991948226424c7ca25131d262651c8988930b28644c24973942e25ca021c031008500e650880389283009c4a049f1806a3ada049c2911e11007600e80928037006c04940198032024a012ca95004927be53e802493cf29e401249df94e200924eeca690049276e54e802493b32a1401249d7953200924eacaa1004927165488024934f29d4012499d94ca00924caca8d004926465448024931f29b40124989950200924c2ca61004925ce52f8024811302240124087810e0092024c0490049011e02380248087010c0124039807200924a0ca0f0049022e0458024808b0114012405992820162008c941002124364a0890c91ef250447b407f933a01fa44ac99d112923264ce88c8915b27144564897938a225a448c9c5112124264e289089163277c458488f93be223a4b8c9df131123ae4ef88ea919f277c46748c593be23124b2c9f112c923ee4f888fa91d327c447448c393e2230a49dc9ef127523e64f788f891df27bc47748bf93ce22fa4b4c9f713ad06fe4fb81be929b27dc4c8492f93ee24ba45dca031175146e501851a9297280c4c74935929624d2221c9a7088502d64d380b491cb269c4ca48db934e26123f9c9dd0fe522fe4ec87f2917727543f948b993b61fca2b5c9730ad522c64b8856a8a3725a428d4443929a110a0dfc8e5037d05d646d8174816b22fc05a407f917601fa456c8b900fd01664588058915722ac02c4897915a0162008c8970021225644a801091232244008488f911e0042623c6ef188d350e34c8d42981b00fc6064d418dee35025f3c7f517cd221e01688869cc31a647304e6f809239ba657c721195d397e19f8e5e986f012461b40e7807a039a157c099055d0ac604c82b08327025c0c94197812e065a0cac0970329032601580c8855b026415641cf805a073a0e8c02d03a103ae01e80ea83e700fc0f941f1807e07c2244c0410911122e020848a88bb00bc22e445b805e116a29ec09b0a7914fe04d853e818f00ac0634f0f8e3e200a75bc2671d6d3c260508f089d430d247504e5181463942691c0491a45246601b89189af31c546bc4917806e245a253c049094d128602484a0894b012425244a38092128a23bc03708ed155e05185568aa3028c2a84555814615522a9c0a30aa5037e01980de986b012461a40ff808a03fa239c03708e50b1605082c48357027c0d54209808e082223cc03708f111d601b847488f700dc23d41e7806a079a75cc0331d71138627b84e09e1b397472c43ab806e0eaa443c6990d3e1a8400881d1110e27bc4734f0b8fde0b440e786ae9e1309941624f078a82131274cc8791d313c162d88b4e9e07127c3754f0183521a5a77fc1a3086d3bf629685210fd13bee3f185230fd512ae25587c29db73b6c5a74ef98e2a200a77bc04b09953bd602581169de70bac489c9e712253bc60f086be900b0d5c4024eef88da1b124fac9f513c53bb62b08b649dd715343494ee98e9e1d4403548b3916601fa773c5f91dcb0e244134ee3851e0a341854ee1879e3b7e31888429dbb051c17648af80b226744574edb8b6a2d9276cccd90ff13b5e0ad868e9dab2d3c2de8b689da717a45b34ed18fc614043f44ecf8a7637546b54ecd86ae2002743ce870f853b2e39088029d93069c2194ec78d322daa6a4c4971a91222e44580109d8b0ab4446c059111a2412761c05908b622ac4a9c9df12a53b06140827f06153afe05f82ec92a327c44a84ebd83522f4a75dc72b17a53ae605c814d01bd) (ReplayFast.packedGroup 6 0x18b429e51478ef21bbc34c8739140e28145048e2f1b1632944e88c430d5a319c6818823104a43843e2825f035e13bc13f8149115222bc48288ed055a30540e744ab8ef21bbc34c8739228e20fc5038a091c5e274425586aca28f1de48a387790dde1ce48a484af0f85452602087790dde1a6439c89cf139a272c7178ca518ea310c3568c6710462094420825f08aa05244d8913f915244fa8a3c6ef0d321ce487089cf139a38bc65286ad1a82208c2268ab7228b178c2c149b18ef21bbc39c828b0502340c4d887c4a2870d2c4cf514190c63b3289fc515227b05cc604513b861a0a2c1874c6390f2318a65dc5850b0e057465d4c3d9ca630f289cc723226f012c26451358c221a32899c6250d1944c600d801d008944be0d48116a25b18dc68c512b8f1a1b8a7dac2c906ee3ed2894c91f1bad0cc62a38330a24f205c27085e0a24b1694891c5291a4544862958d22a23f11342c14df388e237ca88ec63316f9446e2a68696a233156c2ea511793c61fe288ac2c10fcd444e06c8584a22306a4218510fa00a0d8247fc8ff05d9443687882f0a21719047c55109836a07426f0c1c91bc1441e5a28817167941ce8398b78a20b1ce43e551038d3e22fa880c87b18b543fe8018b94a1fb1ce43e150fb8afa0bb2835c8af20d53e6e0d48f9aa1f317c42f98f46a1ef27cc4a585d2a1eb16bc53b50f3926a27fa80acca5202943c6093812101913e6e19f8f9aa1df06a434850ed896e111423a50eb8c02161245ec8bd0c7d43a634886970a42154a873c87b1d99439641f87791769438e32686491f8522e661688b8a1c3026c04c87c8a1bf2d6c2dd8b6ea1bb0f243b4c78110811d9e3b38768a1b7054c34b50d98b762d5a865c5b51ebd226e44d90caa1af00cc01b8a310c22162a44dc09f0146226c34b50d58b6a2d6a869c5bb16e143460d48d86a19f2d742da8bc6a19b156c16480c3024e02d2865c09f01461a52864c6110b09431e2d78b70a18b3d745e450c38b762ce2860cf6d108542fe2da8b60a17b16bc59c50bb9686304c59d50b98c223fe285bc80d1e7942d6153842ca16718047fc50b19efa2d2a857c675080d409e8138aeea15b429485488a7215717dc39f8822a15317e4853c37b104d42961bc90a38e822092850c2611049427e1bc8824a13b27243c3509b8b622bb269ec47d1a7942662c19097888e13dc23a50958b7a2ba2849c4211ee936ae6d58676a123205c5e2508f8c16160a846c5b716c5422e2dc8b76a11302fc2c4508788de42162de8b62a107029407350818d322ef20dec1bd046541fe1a08802a0fb244c176507b8d7e1b0c38f84729a17342c6eb50799a160bb2710c7830902388468c5077902e2d1283ac817162541ce40b8b80a0e3349c2ce506f8bd2375a836c817159d14d604d8534a0d726fc3a350698b622aca833c5b116ad41962d88b5ca0c702fc80950618e0e200a82fc347100541761ac8a0e8917256424444418882122a82dc5b1167541661dd8842a0af147c2aa5055970e16c45b0505386de0bb2828c74b0d79413e46280c8a09b11f45fe50498bd64122825c8c91215412609085d4a08f122c2ce504589a2176a0c9c193115a238a821c2070dd541067c58b108403080418d503f96a6304c5c75039859240e281ec70919f540ee7c58b0ca0730dd476e503789e622a281ac9e9136e1b62819c379104a095c1b05031a02e39fa817c3cb079230227b4c2cf1ed10d961b0836505ae04aa816c3c71fc140ae3128f8aa0532a9400c801d00362672813c81715ed40966528dd69da717d4769502382ae045a810c5e90c52375c80fc0e9108540765b6877916e1406e268896700b2296c0085019868e3c3a80bc169015a04aa80acdd72027178c2c25011850e08ca807c8d5025540364898930933317fc44b8998a017006c4eb4ff39fe62c5a804cca51fc1401e79980c8a00b06c41298232980b30144124c638e32318a801c81717813fce312862d1fe5400623786c49fff03dc0894ffd8b0a2dca7fdc5b3152d3fe623785829fef11a42c1456b8016003c2b54ff5902e2e7a7f9cf8b17093fc657c877915e93fbe2dc8af09fdb1c3c67d4feb8d3a1a6c4454fe9826e3f9e45988dd03293f962ae855f11153f8e0e282489fc32474502830d1f32210a7efc55917113f765a683b516353f6e45d89a90d5d3f66102849f1f853c861868ee31e42039a7ebcaa91fab36a455e4fd38ce6101a7e8c4570d693f3e3bc8b4299e733cc1764fcd86e2063c2034fcb8ab222fa7e4c2c906ea3f1e06282ec9f8b05f42194fc3803a00640234fc1814e04aa7dfc7570d853ef638286be9f77205c5e14fb98e7614e43e14fb792263ed617680bf0b093ece30585849f63125c3878faf8f1a1b827d6c93514153eae5ce877917413ea62dc8b669f4f16e47ce457985de1fb42bc86b09f3b3e745ba4fa58ef230627d1c5b716a53e862ae855f11113e7e4058a8e9f3b202c5b74f9b81ee04427ccc6251f2f03842d14f959e6e2bf27c9c569111d3e4628988b49f1f03dc62b4f8d95962a2c45a4f8b81ee168a7c4c56712d13e1e7988bd09f0b07246a64f839e522e927c0cdaf0ff13dfe2de8b609efb202c5a24f7b83921afa7bccc1318ae33ec29681870cc53dde19f8f7581ee0c727b9c5690ace04946054f71966e0d045824f6f977e14ec5ad4f05974e)) (q (ReplayFast.packedGroup 6 0x44f613382489cdb0af41124e179012203c1fd4a4586520b1c73687f894830d2470b4a3d8a1a44f2416c1b703e515ee1c0882c80671164229857a804f0cf41ea8e80802f072c16582ee802b0cf41904013802e0054009803313ae45cc01385af13de0d0c8b14033a2e629040198a3c9483009c00b8015002616ac4f7834722b100ce8dc80331482005c00a8013100620044368a4513b546e61a3802698971c9c6254d0b9a1631228dbc7cf0d2546d63888cfea36721b43fe437d86fa073417951b1870a46be2f98826a35b18e442151ab81fa0c8a8d4c43b00491f7e218842d0fbe21fa8d3c2a70fc94696227869b0d610c260708308a32311f473051878a8e1f828bbc3c5116945c63198842a2b3458c013512f90c61ffa86bc3e11d0137e634f86a1111d29f60b281671085294614a82c493eb0cfc07b8d00806700cc528872114f9267665289448d8b27d43fc4035867e06a42164033802e00540098033006a277a031c5e3104500de0d0868e806b009c19e9163002e0054009912f14a900ce0138343006e00d4019871d0d8100ce00a8013002e00cc4ce83fd1bf22654196806313b60e04012915913ea2fea031c017002a004c36290d700c61c8c4d35169866e0be2362c75d0d8943ee47881f09c7f0a2c71f4e47837206bc1754e3f84fe10126fcc037006a37e252cc2d30abe25a2524c8f3120d28760528c20804f009c50e8033806600d451ac34f05f128a62f68826944b14ec3e4498986fa0bac018c2590809009e0098017002a45a40188a35004e16ac51e40618bea375a018ca25004e262407a8061006600c4510c10f22aa168a508c7110dc526260098015002e28444ed8a25145228845248a590782009c51e806103560b1c19380330062043c070830d1b1e281c4218629101a2622508ca25145228845248a590782009c1c09177104e389c4ff88a3142128c647581d0942f14543694a11944a28a4510832722e1009e0138a59232228841638a2514520c9c0098015002e461c4ed83811c8e27bc0138a59192203841868e27123a178c6768e3f21f628c2013ca251452004c00a8017230e276c1c08e4714420b1c1938a17142200cc01883c1004e0c34070810f031a101c4a38943122631d41768841199e46640528f20804f0e0450b8a11004e24746c78ca519da251c5038c151a4a0bac8d0840710862104667826109e6050c14181671169468e47981f2a32328945149191144146762f68633203e3492723ce470b1a0d6c8ce51a187021012723ce471462005c00a80130b5e275a8cfc2c7064e0efc072830c9f8f0dfc7e34d51864e0ed46a8519d806600c40098113022e05e407f519b9086333c45e51918026005c00a83b52321263e1b889db101e263a8c9d079104928968c98a24a3330f3c18681711085465e2778822a32b029c0945193802e005400988191389428e1c390a2a25f0d548975177a2ee28f2362c037006a1c743625173802a004c00b9168944b004c00a8017144a461c4ed515f90162712512ca2522be28845249173232628728bac5fb104545ce52c83c7059e285c508802706ee45cc8ba82ed121e244c63a8c1d125a27e44208a79199e0c3477183632066375c4128171116613cc09e88a6a2eb0ddc1e382cf142e28448ba8dd71a2627e44f98d8f18ea24b41868a79199e0d8c05281690b2a3c828bac017002a004c2f1857d22e944be0198031225d45ce0198031064a44ba8afca4914b2005c00a8013147a45cc52883571d9a21e44018ecb22be00928c9c033006a0d2c17c440f85f2103c17d5173802e00540099172a32320544c74937912e24dc1c54a49902229228c7c7f9231b22ec4f050d78b7616f486b8a3c9f9b0ee47e6518b87963b7a8b8d171080d462620581410809461e4058a48a30b1dfc317883ea3070aa477187c4a3030adc152517f83f60f74190517d835229528acc037006a45628bdc1cd06fa0baa8bcc3cd1dc621028bbc017002a004c2f185f522eb38fc4f351738b7245a28b8c18d01c200cc018810ea2df0f04185516d835210d28b5c54f099930ce61987f8a2d3391c4f351678d361a74444406380c600c401a822b045e0a4c1624a45802e0054009886110ee2964012843b0e2a29128b2c7791d11458e01980311ffd45860c6868e99df21ec677515f8e2a290421d8994a2bb045c08981790355415e26490570999456e22c84531841456639b87390d8629028abc8bb13e545560be81aaa2a71d5c3aa806aa2a30d4c8a7c0db05ed0e96242848718150e8e1d183a500d545363a587e0a297153c2655149888a129a8a3c561117d44fe0f186be9c470f041638e231829311e71789130d5e307e3f782ea93b3115c2ad88b991721ab24e7c1e30eae1d5417a82f902b201aa4accac5003600644ec49518d3a0b2c45f457b8396307a274c3870e8a2092255c69d059625a221dc7390d321bbc3bc9147107e10ec3698d43188e26cc6c5802f09de339465289cf1886209487087c30292097c02c8cf10cda25bc258853c88771de48a3883f0dde1a6439c84ab0a2a13a44e789cd1c5e32943568823087615ec4ac8593091115ee27789510af6116a4d8c041227d13a63bc9147107e14542558041108226c40b986ef0d321ce487087c3116622644b5895d09d21ab461689fb104613ac336853c89d3145421d84e90912) (ReplayFast.packedGroup 6 0x226c4308ae10776027c18b80a300b62ae434786251b122b744218a0712260214040858d0cce43ac05f837301062aa41678dc91ece40a26c0c05b1b022ae2660ccc11591376e04280830102016c55c8dc920520c5c7eb8585058e3afa6cec3811b330b1c1764a0191360c5c02d8ab90146027c04e8ab110d221ec43e8ae115b22b5438085b50d1e2af431290d11552372c3fc8ddd13c125d62f985f111510c5e02d8ab90c020c5a02dcddb00b62ac46c48add240a2b84051809f013a020c0408085113621ec43e8ad915aa280470a85bb157a1a3c70e8ab521a218945608d99155217b42ad8dfd1b3a25d44bc8c7513f220fc8fe87770ef22b2481e8acc9bfb297404a808301022854042832506961fe481489e313c20b1c652894d18ea30748cc88272146174c41f8fb307123e426cec0a3013e027408b8115017e167c6ce857e9bb7016c5588d8915ba481457080a3013e02742fd8dfd104627cc63a889b10f62b645008e15157a1a3c86886251bb62aa26fecd8915ba016c558873f15aa21f444d4d7d870a0ec62fe882680b748145708d7d15b2362456e83fd0ada028c04f809d0106020402e805b010a280455e8e151c3a1a3c56086250bda156c9078dfd1a8e210c55483b3077603dc19c8aad021e0ec475c80df06da007c7564dfd9b122b749028ae11afa2b6404f80a31c2a1a3c0408083010a387456085ed0ab6483c5028ca51a4a37f2907c62514022af4051809f013a045c08a80bf01ee167c55485bb1a8e2ad450384c512f23866226857e9afb481457080a3013e02040428e150d1e35f41e083bb15522ab46d4881b0ccd35f604f856d240a2b8470a80a30d1e18949068353113621dc56a8843140a386455e8d7d159a16b46608ab51e1e2b2270ccca51c322b42906c35b2417027c04e805b022e045405b80de9afb0d4c5078d7c9c33027c70a80a30d1e362456e8083010202143208ac10bda32dc70c520986560c4261ec2a91879481e3a082ab0f89481644d886115b216bc901c0a3013e2af470a864b0d1d38ce7198ac8a4031e041e68840a3ff0cf474051fd9b122b7470a809f0106020404291bf1c3a2b54560873923d947ee1b988248a1b143428c87c2a3f30eec66551f78e162fda70ec0a3013e1a3c3208a01157935ee1958d7b1c3a2af28fac5b9158947ce12e8404842f0c8c10b831c9483028404f809d01060c9408680ef1552082419583291562290455251f19c122b628f7c5b51579315662a8dce935b1ce44d651ed8bda208a8f5c99d080d3306436886115ba10ec5704cad8b6e2ae2536c5611e3a45c2500c58d0146027c0408085107632b456685af0b6616d455c8ac5156a226c8598ac91c2a330434786ed0df61fdc3338ad5237e21c45588add140247ac8f68a6d016e43aa8f6c0a1013a07fc1a1822ca3d7027c04e80830102021408a810f069e0d0c05f902915520b1c1c09192a1671c2462a4fb3879a1e044224de5822e045405b80fe995b20ec2c680a3013e020404285af0b6616d455c8ac5156a32b456490b30cce0c5c3474cad995a226a660c58d013e028c34786251982278463a89e3194a16bc2da8ab9156a37947d98aa523d3036c2c24fb3956220ec0428081013e028c347866713c633b467280a1013a0cb48f58add1f66160c05f80cf089a11844c28de703921c5c712c1f90451379e35887ef05dd3796050809f10ea21f456e8ad50e72210c41283b306de0d542164cc18b1a028404f809d0106020404287f9064a16bc2da8ab9156a045c08a80db019e40a407f832d15621c5c6604cad9bce32b46f24de79c4a379c18b4e2593c231d48f4883b15621634051809f0102021434786250cce210c1dd8e24a293132c8a484cca3d7278c6528ab11076028c04f8081010a34942f18ad10d1e205c33351e990ea21f48f3cadd08762b526c1c8f503e132b6378809f013a020c04080850ff20c942d98ac51136360c56a843b15ba21d408b8ab101b60cb4814429187aa0cd403291e7029a054c1b6842d10320a4465682f4a3cf0cd417b51e586e62c028f1c2c30fc5470638591c08b371fc42cd51dd85f20bd40ac91dca3c30bd41cac395072e01aa8efc2f905ea1afc36081590a0a477613b806aa3b722644e4476985021da28ecc71518fd475e41188270e7e0dec45347478d521d1a8eac2a307f6023c3d851d38f461e94588843b16354746283815d00d53e4e2b38f92a39f178440d8177029604c2374c6e905261f928e6c54f0d19472e38891c983fa1b8a6b0c7431ac12776554801b003200744ee51c790e6471616187ea9fa73f4c33588269fa727fc4518fd2a38721046678a7d05063022726cb4b1666393458c51c18e221dd28dfc54f10fa1a5a8dec02f005a1ad28ddc6a9183d46e61638327061530f615588b48027004c61e43a380260e8a871c01321c544c600991308ecf004c3b351538026454a4e7c013139d32ee0098cba9fb3004c7ec4fc380263f0a044c0130111021e0098086808b004c022408b8026022a023c013008d2a560098a948093004c0244a1980262862735c0131cd51db6009876c9cd3004c7344ee980263ba24d5c0131355338e0098ce2990b004c6424c3b802630ea035c01300d51d6600987589d8716c455e443d994a25a44118ee7087a17dc2fa8ec2a2e7141423a51638c6620fa8acc14f0261)))) (q (q (q (ReplayFast.packedGroup 6 0x389602e8ac91c3f078c6f6c0db146935e602e8d7915912a8602e8ac9154235e62348e150b052a865508e3100ba2b2438580851af212846f686e09af32a846bc898500ba2b243858e151c3e3ab456c4e1f9c6e21243fe4d7980ba2b2438580a1013a075c7124aa195c20174564870b014202745508aad1d5a2b646bc8aa91c3e29e45028ca51d7e2a946a9c1e31aa53afe1bb88249d5b38c47048ab49c73078c70ec34905e92a8602d8ac51c622ad47618e31156a0174564870b00b6385440d8aa11c12387456c4e0980b6382271bc585016e168a718c05d21662b2270fce1500b62b14312862d157a38762c28803020a168a709c3c1237138462f48aad1c1f206c5604c8b83d2322a6f8c0bf021d36266c48ab89bb3038c1874dcd93c6329460a4dcb889a42226dfc9f9104936de0fb831a9b67007c06f409f813e027408b4d69876a35a26d6c34f01b63bd26d4c05b23e10a06203840d05020aba6cac2c7061d017602e8da515c1361622b85f5135935c634e81af0d5d35b68ed878a9ab335640f84a5d87c226ba02fc78510820a2c491405d80ba278460e89e319da021404180811b2a40a46b88ad900be2ac402d8ac5013e02742dc85b315722af46c38d8515520b1c1aa80a1013e027408a811701c2376c6e6830c80bb35c456c805b158a01742dc87f90b6636fc55c405d9b2a017c55886a300ba1bb41aa8a5d1ad9365602f8ab11b2a376455c4d959b2a35c602f8ab11ae2367e1ac8ef89ae3017c5588acd1ae23b326bdcd8b1c6d35c602f8ab110de21e48f34d6390f23382660c05b0b6e2b12600cdc710812fe6393880295ab17d4411489b80b6020404285a1102e198a02fc05f11362b5402d8ac51faa16342d885ab156a2ae41a38a0f159a38e47084ad580be016c5628ad90b662af407b8c0092bf096c157489b80be226c376895f15b21bc437d8acd15aa37c467f495f80be35e402f805b158a226c4af8abd159a1bbc3798cc115a9257e37686a300ba257c5fc8ad9068a358c52eca5d03cd2fe637686f10dfe2b345fc8ab492bf1bb4050809d12be2b643788acd066e32824afc6ed1a3d248e34c86d4913736cc02d8ac512be226c56c8d71157a16c455a8abd12462ae43958db69ae3226c56c8da900bd257e02f8d7915b2226e02d8ac51082281c66c87f90b6635ea04ac73d114d017e55486a300b62b1405180a10106020402e808500be226c56a895f0eee025456c87270fd21f9443587370ee62b746b88817158135c62f4832f1bf92976050809d045e07041164a15845e08b40e081e6812b016c5628aa911362b544af87770656367c4f08c7513c633943fa83c107fa20ec52e8095142a36b456686990de21e0c3c28ad11b961ca455a8d7115ba35847708d4711663f4c1c18385114d35c602d8d71158937f63148d469bbb11242514dcb80b6028c05087e90fca1d344414dad87fa20ec02d80a301421c443f487e5105e220a6cfc05b158a1fe437886ff0b662b3455a8fed1579257e554805b158a028c04e8d9f15b20cac4af8a0719b21fe437686f10dfe16cc5668ab50996125c55e495f92be2aa26cfcaa90782210444d8ad50e4e2aa41e08a071b3e31fc5524da38e4e31fa491c05b1245367e6c780a1013a46e40f4835b0459330655a8e391c61226e554889b15b20cac5fa89e118ea0f04420805b158a367c55e8cc11b89367e02d8da29b2b2b646c4c05b23e933063bb87791a922b3244dc7b700b60ff441d86a311360d6c9058d4b1b122212538c7810f91226e02d8ac5111a2ad47618e1501420274041805d00be160c2c28475004611142d2810501b6200c0f3871504120892446c72b062f0d6c401405b80b62ae404f83170146223455a868f113629c456c8861010a02046c48add1c262b24570887715aa10ec5668d951c1e199a538c09f062e028c02d8ab90d1e0274040808519822b8470e866714e2367c6e58ab121a22aa2538c05b1572223455a8317013e028c3478cc1010a02045708e1d0cce3fe45648625113629c456a887d156236b423e859f092e2b3470f8e610ff207a44f08c751a8e210c55483b3064536b65388ad5111a2ad4051809d1b031ca42654a7180b62ae44468ab5062e027c051868f198202140408ae11c3a199c7fc8ac91b122b74312809d0106017402f87b708762fd43ba8acd13c2125c63a8a71107e137c56887770e6a1bac40c8fe29983226c04f831701462124347488d80b62ae46d68aad111a0b24552831723d128060a18406911b28046d68aad11360c5c051809f0d1e18944468a0720b22124570488d80b62ae44468aa91402330456c8d811b122b746d68aad06e6027c04e89131bb60d0c08b488d9402330456c8d811b122b746d68aad06e6016c55c809f013a0ed4167888d1cf6251c4898d8f061a03846ed810e911b330456c888d23dd376e05f82ed01b62a92446cdad155a0b3c50083b519822b646c08d8915ba0ff444d83170146027c04a808301022854042858d24061a3c57088810c4a190453c8fe10f6e2b045038ca5125e363c65b90331d8217c42f9888d055d33066c48add140236b4556837311360c5c02d8ab90146027c430868f15c2189466085851bba2aa453c8a071226376c55480830102021406d8327205137767ea8cc19bba226c43b8ad51af20d145668ecb198137766d68aad1402) (ReplayFast.packedGroup 6 0x477a1d1c05b0745438e02d90e2a263016c898476780b61d9a8a9c05b22a5273e02d89ce9977016c65d4fd980b63f6200dc05b0035006602d8018803b016c00e4f0980b63c22735c05b1cd51db602d876c9cdf016c7374e6980b639a2774c05b1dd126ae02d89aa99c7016c6714c8580b6321261bc05b186d30ee02d8c3a986b016c61a406b80b601aa3acc05b0eb148f61318936a47715742af8c0ca4731bc40e68c4304c60baa91bc70f0f2e48d624a86e4a4671a6437886ac9aff0d0c6bf523180b61834304806aa45f0be40ea8044a45b05548a7522b865a2fea914c05b069e36b406d8587034a0be42c2850303be01aa8c6c2c9065a46345fd401381b6004a913c809101a2e6208dc8ab023622da912c27303cd488e1a18f74a017016c00e900aa44314a42968d7493af016c4eb865b0cb200624ebc05b0cb6196400d8f0913ad487e02d81e323bd48762d78b88a4372f2c1e08b4698cb0cac63252198d221a5427f855298cb31943fc439580b60e52009c05b229e0be4009921784e605741d6521584ee09d417e5213933a47ea908c0d706960bda8dbc7cd236d2b4602d831f0dce2b44371520f9d0a1f0a906c05b0c1e184c035520b9b1a248a619c6fb1865481646188cca407016c2378ff90d7a1b04530850704ea01aa859c3571df22bd47168aff23fa2be44008ecb10de42ca8fec3571d311126292844909bd313e38b8c4ea3eb03ec19151f183ae0a726d2c17f1b4947be34887d90d1d479e38286e2a3b71bc457a51cb8c92465624985a0a2ff1ca4564513d95f62bb451c85b503522ba40258de4a1672bcc21d8afc9fc7314c08a4fd790fa478a7eac2a7231123be47788e69f872ba47dbc5b515d93e460f681ce9f1b0e0c15584049ecf06a434a4c6593da228c4f08c1d13c624bc6528373059e32dc8fd90a51e260d8c1b084f3027a229c71f81b718c93d662ec85d302da4652769c7290fd53b0e160843681f303e40434ead833e1a5271bc251055d38d616789691fc138ce5028c189c630f1c16783129c4b03b40434e2383421a4270ac82301d2351a708c43b15f1383e02d8681034e3ba43f3412983f626ba058c0b10251382e22b89ac9c1337dc07491fa9c0307e41154dff840e1b8a6f9c3c7108f25a450288469bbb14a40404dcfa3f6372607490588a2731d44a58843107e174c14785131a35350e24186f31a85371657282cf15c535761938d5c9b83455c4114da9965e1ce45944da5817604c26d0c05b003244c26cbc6991c6936167698b690bda2e2a67bc0f101be045a660c51d09ea1552656c0f50b4531560fd831a98a706ac0a9804b02252b8602d801b003a00644ed4add894e2b6626484cb09fa11e2568c18518692b36025822e9593012c1164ac58542017255ec0fd0b45017602d805c8f5b3b4c41147ab8f5602443d64ab98dfa3612019c02d00650e9602083a4956b0c9c7114193812e064a558ca431f192aa63af8df2954b1e648e54a3d813628f250cc33d22fd06f612b81bc932b0a647f149858a4a37720e1c1c32279226e264851f09991c7e02d801b003200744ca467d80b6006c00c801d13bd0c1633e80a180b6006400e801b1431027e0c38322810b07fc5dc408180b633da02ec01b1f85016e02d8ac500ba2b240408ab5013e1c7c56c80851b9d027e02d8ac5159a2b640408ab500ba3154564409d8ef6122a042ce1501022ad402e8ff91591020e1e38f1281030174564809d1c122b6438c89851552020468f8aa48103382456c809d00ba2b2438c83050142226c558809f15ba0e047048ad9013a330402e8ac90e321afc0e4805b158a020c0408085140e28144898ca51c76384469249859c122b6404e8cc100ba2b2438c86bf0392027c56e889b1562020c04080850142281c489898520522ab61c080a2930b016c5628cad1c12372456c40a3864e3682050ce0915b202746608dc510be2b8405080a300ba2b2438c87e50eee016c562889b1562020c04080851bee20fc55686291c1d26062f48cb6813f027402e8ac900b62b147008e0a813b027c254805b158a02040428da51c122b6404e8d23130a2b7440686630b6226024c2cda515c2382456c8ab900b62b1444d8ab1010602040428ad1102e20645608aad077640846e0409d80ba2b2404f8ab908d2369404e889b0952016c0418081010a385438386bf157a2214405880d0f62198c7ac86e30942070471b8984957b01746298ac891372b4404f8d97095202146d48d2300b62b142d8889b157936a66d4805d15921c1c6edc3591005371602e8ac9014602846ff4d97a28236a26c4c2cd019129c63b48a70813b2b4402e8ac90e6e1d4c04e4d7987d60c6a6a9c0f71905330602e8e329573330455c409f80b62b1470a85831959027656e809f1572016c5628d97013a354c56c809f2419354e04f8d889a9f0ddc8c9409f813e2b64566c05d15922a863908316813b01745648721014202746a94a418c5e346204fcd79154201745648acd03ae26140678a411c6201745648d79159a075c4c280cf013d2b360428083010238948148aa1159a016c562805d1592028404e8ead1a9e08bc3918dc49a9f0174564832506aa0d0c6a78ab115521fe41c082c713c633b46ed4ead813e0c94718c35506862ac45548085010602047129029058e0e0471889f91c2a3eda718c0630b09)) (q (ReplayFast.packedGroup 6 0x2eac984c6250d6226a463a884325cb4b945bb529783920ecc376862526224cb44d48c7510862f1232acb6b268e2df2322c01f0262178432286551d75495e011847708e61ae427b85278a4e48860c481810bc1149e00d80810536071a26dc3ef07da006a126c81b049a204c26d84c108d6205c047809107f6149c1fb4e99829a1612293c0910b0a07dc19e852703a6495a0a6c14d0261136e40d8813049a136c35c8817011e02441fd83f703ee3a6419e831f02061612782cbe516be2e142d88ba29d3307dc19e8527838e4a5c11244db811e206c048881307f60fdc011801f089a1bb423a806709ee13f409885e1102e203431286530c8614b491093092646105c74c44d5859234aa126c0231e0a1ae412684d50a4a136c293907ba0f64d229a5c5a117a6108634684210d1d4d262d09342a68f16bc5e0534586720bd29a1cb6f26832f0499fc5af17014cf6089811502a6037a999cb710ab22e0a126cf050e42206c782808f0122204c1fd93332602093299dd25926730cd417a424d849a023c011801f102e17843d5813100ce11cc25b84bf0a5d4cde25b85a0849b1ae40488023102e1c241028473038e01a4126533390363c14011871b08e6023c00f9332a66b1a3c5e94f05903602440478023003e0ecc22686ed08f20eac23b80670262204c1fd83f7266a1c943898813102e203462d85e1262221ec3128653178629a478252ff8d5a208c97f8b6aa66b206c04783ab003e008c23c933380ce04c498085e0a66338bc99644178836105c3f3532f8696453a996c6b117554b9e9738b76a6571a345e95329970e4c9e2d98ba4a64b1bb4991d3211785491e1a89246a6434c44534931f977e2f1498790e4a63b0d4417a531b97a22e1c3168ba4a6334c5c21d9303a6062df298bcb9d0c5a2dfa98acbcb170618b45d05313976e120c5ae53119c822eaa983c843140e38bc9834f059e0a210c987ca0725f338bc97c530d970a18b45d1530b97ae2eba984cbe517814c1e35a8baaa60b10ec5ce53038c5a2e6a980c6530c862f4a97fc5f517354bf61a782f4a5f716e45d052f98d5a2eaa97bc4fd08e54bd641187c325e713ac4cc52f1981a0c2a8d4d1a913214bbe0bf80bb01fd4bb65dd85ed171d4bae0338069075d4ba643e8f6698e31bc44918c710ff14b9e2dc8ba6a5cb16e42d78ba70c822e22971c1e306920bf24eac01b13a9446e43e911aa5c313f42818696a5bf0adc1ee8434a5bb0b0c388822ca5b713d4225526180d6496493052d983aa380296bc4fd0aa5247e196891f182d4b562819258a5a71c7490f52d185ae22ea967c1f9253d4b3638586e0a5971c2c0eb8c38a5932fbc06d85850a0639ac1d192c783be0bf2962c5a10b46127c961c0f51b414b065f78b06a57f1c2c3714f3582423cd2937c49724dd4a8e3849202909f196c32c8851109e028410383232546167c54e52bd86ee3afc95dd0f306c54ae607b8014a56f242c14052b583f60c8a784cf09256707ec19052ad86864ab2958c67b0b054abe15b8224a46b1e9c91a52ad87de4aae0798320a5531e5450852a7893a0122952c01d13894a8e8d5832323ea499c94e8044a3570fbc8d552a18702101a94fc70b0dcd4a4e24f83df07ba4a4a94ec49d0dd54a6e0ff833d0e222b448ff5299852a1f9a4eac019003a275294bc2bd04994a561ef8081066a0f746d0831ea527006c93f52918f461e846d0528f8f2e1e646d0528d90222d12945c8eb11554a2632d80fd0dbe16a2943c76d0fc94a164088b90a5071e544338854a5030cdc740527f893a127c00c8048a4fb081400d87a71e0527be00e8019003627ba93dc33719850b16116822b04da0b1293cc33718a949de03584710b0549d62a9868ea4e7329475752718dc6081c182526f8e2e1b92936d20d0b0949ae0ee82f8a4d30fb418d52678f4e1ea46d051dd83ca477436152658f2623be15c87e4850b06bc142825311dd498e1aa81a9022133e667c8676a4c3035c17b51438ff216bc2dc85bb16fa2e6c8a18b56a4bf354c07b8f751cbe497644f8080a2870c94025914316820cac5878d7f1aa603dc0cf81fb113e01728a1c04b10b606a407a8ef501ae450c15b82bd1b4201ac24986490a861314281868ea287012c42d80f103523bd406b925d21a22c3c070883b044a07a48a1842d071a38c4594525d83be075403589910a92123c22f84c4a287012c42d80f521a2020414f84930a860fec26582112285496e2f685d8a4b30e6c1cc806aa4af03640355255870238fc175898911df07cc47781d0943b0f04367869f143940de1c0894713f2281c8d08407182a349412e91c3028640da929c72b20bd494619b91dca49f07dc0234a1d87020c9c1638841140e281450589131b1e3294451830b061a349460a898905da391c0a384f3143949360ff8a5ca497075c36052498c263ba2923c1d505e93d863718f610dcd43e61b983bb196e47ec20384050be217cc8f988a9238525d64f189e1194a31d486e897521f21dfc31b883ea1f30f2c85290f91166475a4bac9e118ea43744f18ca5214a210c6678639116630244ba91d698cb0ed463252458486006a3eec68f0fba1a42921c391071e01aa920c7090609346e4208ccf1a3547ce13191f28063097c018523f8ff231dc6fb51d1819e161202dc05b23a1477602d91dca3c3016c8f051df80b6) (ReplayFast.packedGroup 6 0x1ae419c82f9063e040c1124c83a43a2dda322cc5f101a191262fc08f09c24882322c81307e6060409883b307ee024414f84e10bc2046432280bb063e1c8419286ed06722f145e087f913c633644978b4515ee2f9c5118a6b155640dc5994be785920dc41b1464587ee02442708089239e111423184670b421c841fb809117821c7444085530d262f9a293cc5f1445060640d8180882f11847824181901a060432281310766204c293841719060fec9b68d2b21ce1bb42268625178a47a492bcbc3108628146528a071c5e10649a9932305c62bda695c64519060fec04886651a5616149c083fb012219942c28625052a0a7c9a783b3089a1bb438a8d2306ae16944008103082a454411290b303922f144218a07140a38bc65286b516523afc5d84d2b8c4a1914641844d1a5547468e880889a572f0c43f83fb052a0a7c1d986ed178a210c5038a051c5e32949b591e926a64c8c0e4836f044a10dc0848584990719141ee8c8326be320c3228d2b0c4a0ecc22692570e2a4c9292bc6ed252e1c5c7824c8399061086322936909c214742104c8387ba19141d9844d0dda320c9889373178629a45e2930f24ad4a5e9888bc1178a495c5038e2f178629a43568bd6990719149b48717212d105e39386451026320c1fd82a326da105c14a86410a4e21f43f384bf0d021894376829507662f0420c8325086e4a5c5f0832922794d8658d832915fd320e20b85270c8a04c41ee935f0302149c20b887d0c8a473484b8c830bc1105e293881303021914098937507f60244151829526da4d8420b87e710f2189432283fb012219943888bc10b0a4dfc9c0c4b708c2169405b8088a6ff4c4414a829f01220ecc22686ed1a461694081822503922f144218a071c5e1ac45ab85bd17354df61948b12a6eb149c0c0864502620f749be93749a570f743298d2aa6fb4dec9bb8bc10e522f929bdc65326f3007400c8a94a6ef21e462d53758c8a16140a685e10e52425a9b9c5a30b4236849b7c0fb09320122293c8130302191409883b3089a1bb41fb83f301220a8c14f936d0c4a149c9b7864126e21bac98891e915394dc625b84a0a6df0244442866526de4dc479c872ca6e312dc23085a501f602229b7c7150dda1894375859f063e4dae19284188a4f1c9c0c0864510260fdc151829526da0ecc1f9809126de1904312829f0262149a641c14d21d5149e04886ed26d62f0420c83250b0a1134376831f016e022423081031906149a9b5c70f26d54dbe9b086650fce220c392870d1a462ff2322c08f0c894db60c08091011a13849b4d3690bc14dae37584a1888a12829b4c14d0b094d9e72a9322a6cb0d3c17b5361897e13f42a84181903606029afc6431a554d4600c8024a65716dc5bd4beb97d62c5c1938b4897d72f6c5f54a2d96720cac58345df8b5e16ec5a84419978a210c5038cd90ff22f020c0c80d08324d5472e83ab265606042ef9357145a14bc40987290e2e1eaa9a5cb210b722c9a516c01d003228b423c532b88320eac09885e126561cac20c8813075617840c48131265618941d9844d0dda11dc00e86430e4e1c5497f532b83124c04695c01d138b00644e24c83839208920a6c0b90299106e69589350fe5106620c841b19054bfe9888bc51086281c5028e2f194a2f0c53492fe99071cac641532394d22092641c6ed089a20344098e5d053e0a8c3759311011a0eac1d993570bc218949a8465590262f1220dc419053e0a8c4098295011a02449aa83ab0e4a1f9c9ab887910ee1fec2f083f3063e03dc33244199cba0a7c15186eb10260a549aa83b3089a1bb49af872d0982320c5e0865503920894192841b08321fe434b89e126c231d492b8e9f10854c2621d8bc68cab4c441d98bc1269619549848b6f0c824c1a641c29f05461bac3969311101a204c14a83b30dda0fcc64193230c4a2a72991c8810b424caa641c6ed066e320c11281c9264603dc32a53238b424c8a9b1cb750b722e929b0c81325cd4d7e5e0935d8e52437a9adcb7526b316bc5c3535788ee11ec0108a2ca6ab12fc27e847aa6632dac983c5b917354a5e14a82a324b2105427e87e6a2871ca423d5127a2862daa74cc06700d20eb272ec4b7088a11da098c81b02612a765e18a69178a210c5038a051c5e32943568825049b2d041c08af282630934322801b0536020409886b9038d19160c48181224d04c640b8645011a0a7c14d81c7003e09342708a9d0262204c2269296953b3a642f04527a6224cc410fcb630b6a2e22098c2a3026212dc54e4131849a138440982a3011a008c00f83b3089a1bb423a80670a4e04c40e485e1101a189454e84a10b3e087c3868bc5269e4c1a10fc80d03920a7c1d986ed0e22075410f831f1cba210c5038a051c5e32945e1935394d21ad44128b2906ee2bca72ec80d1cba2f3c58d8bd115fe0ddc522464590361912120c241038d4d465e28bab1086281c71786ad269f29a45e1534d88762efa991c72917a622043464645849a191435c8527102e138292bc84310824c543bc93168c8b093492b84b70046113423c83ab2442019c293801f0262178440b864526454cc64219331140d4c8e312801b054607241d986ed153a4c449918725177e2eac35889a9268f31d48728bc4a647006c54e93228cab4c445e093090ca94cb643e87e6a6474c440e486ed1782))) (q (q (ReplayFast.packedGroup 6 0x4f3658793cd15e54f8658a8af9279b0ca417653c983a6071a92bc10f02260d540d547df8e723afa322d3cd279102e63ef934f0262113437680b90bc6140c23a871718be2f0a05cd3e10ada204c9a7844d0dda171c05c866924ae1c5c98893e30c4a2f0c5e2936b107e281c5028a091c5e329432289d10d5a209451f8ac716522eb40a4837925e94fbe9df8840a6e319042d0525788ea13f4050c72d212e4d3c22686ed2772189432386430c822f0c050937103fa1bac3bb9131178a2f0441f8a07140a33646528b81277e2c4c41284210b6a0dbc92b932f166d4a5e2da8b62a2630d0c74040b9a7c2204c22680b9096e1c5c2358585252e16842d286570ca64f6405b913103ea036403581d3046e071a94bc6ed252e2f1459683c707764fbc9f88b1127824fce587843b16294fc610b89af016e493a9f7cb43276e2d2c9f6c43b168d02e69f0881308ea02e45e2872d1e0a189443f86ed0cae194c0508da527860c948f492eb27d60adc21753eb97d62bda6d2c0f7042d02e623a806710261cb484b93e10bc2369405c53e99d7e2bc205cc5e10b0a4da42d180b9011e02349b880870f6207e437553e1902611dc38b9311269e1134376930527c218943208b6f178a4dac41f8a071c5e2e0435685af175d4f869aa93e0a60b2dbc5e18bc5178216e45cd930517414f9e58385b916190416191810506354f960788044a7c712fc9f0d3bd0d1e06a444047df902e1f7a9efcb1d07822c029eec1a1237d4f6e1bb8366a7b3169405b8a94a7af03bc02253d59b1a37da9e9c3b5163137167218dc48fbf20343ef53d1878e2c1a3efc7290fbd4f3e0d491bea75f368418e4419a76210623efc813275e1f7c3208647274e189409886ed08ee4f3c89ecbc517b72f049e1832517c20ca48f4913d17b54f3e3218647042e36849e6c1fb06860c6a9e4c0192262017419147df90264ebc09887290fbd449e5408e99140e0bd47178d8f03921ac489353c7a762210a3efc5dd0c4a1bb423a8477178a1c44782865309464f1c5e093c90ff20c942c291e90b4a040497587df27972f6c5f58ae2a793278463a8a84a78f488c78253c5963e16f459353c3a77e10629e0cb33078e2c629dfcb13078e2cb29dec4bf0d194eee99b8bd2a75f4ebc39493a7212e11d423b84fd27731784347817726d14ede59483bb16814ebe39493af1e094ed62f08da5042d4ece59983bb16954ec659683bb16894ebe99b909708ea019c28193ad8bc236942d153ab8c16245a9d4c2bb0fcd4e9e3008916a74b0ed45a04131903604c29d1c6430a5d4e8638c872508e94e7e14d829504f14e76582939b8b7a2c329cccb0f06522bca6f1cbb31796378c5e85397830a36829cacbc127272e7c9c8c5b916dd04c640b81308c472cc46eb8afa826304c42ee8622a71f11a42319388a71b181c035507b96c216f45d246238c4641ec23184690e424e229c5c7770dd54e2686f8bc0a0f7188c098907b10261c84300846f0e164e249a484a3270d4d260479348a7133e2c78253878b423c12971d25925c541ee31186b90262246425b907aa70b496417a507b8a0641ea7b3c8691ecd188e40b8622a7070ddc1b98ae6a5f32ca465b8b408c4704c42ee8622a5330a8c94c4623a70604c4311860b0bc6113437687270e2a4be29c1c1310a0643b431188130b42182c30083b3089a1bb49c193850e2e4a5a9c2c729270704c428190ed0c4616843008f04a703221479c537fa4b24cba9a4c09107f5271600e801b138919169a786448c4720343114c5b90de316a980c86f1d99188e098850308f6130448b93550bc61134376881326920624311801d26fe4c02311c5e30dda4dfc5e18295054602440c486250bc60ecc31186650cf61f9c9a78823203e2f12311c62507661bb4320862302b6055c20c8325022d4d2622681310a06397423d85e30dda4d249bfc7250e264be29bdd33f16dd4c2672a8826a5f32f0c9a78c5fa622317a8e8cb75170e16bc5e64c5f90464be44fc4645994a208c5e14131902e04c217dc39505f5108619587f8881f2ebc5e78bcd26122ee2098c81b026106067239254826306043908181081e11a4409864518be04c421091d107f54dbe5e793610ff11086237846918be0f74210936f1e0a190c4e2442187ba11bc62f937308423c129b5cbb50ef22efa207c1810e42103a992c5f516dd4af616492bc881f204c992818107664dac312840f0dda2bdc5e28843140e33645e0937d0ff1103e09881810c8a204c9928c5f07f61ae41a482f524b2119c04480cd081d4dae62f83fb01221c2c9b587231a461682992c1810e4219141ee8c5f02624c949b78bc117a6190c00e801913de4dd62d789e681431ec4050536f87ba4dea992c181264a4dae391935397823b6e2ef8edaa64b317c322813107ba4c9499b936b26a54db627b844708e54dae2d1936f0b414d7e5958779165d4d4e6d08d230b514c9662f927f0b4119164068644a61f2cc457d82c906c5191662f881307ee04c414a829b03021ae4322846908e202242c280d501a60ea413c806a8c8b06043908644a4432dbc5ad85ad170134ae5c193130b3919163228625102606041d986ed1a5648845e28bc11086281c66c87f90e462bdc2ef832d167148864098c5f07ee0a7c1f9922101ee0c7a910c34307e534ae4098c5f07ee0a5414f83f30302) (ReplayFast.packedGroup 6 0x205c982512790fe18945e184450dda1cb45e28f050ca6195c00e81fd0dd61ddc14b8bc1224e516c5b75127978220fc9f58f81140a0c94652842f06de4c8a050c8170c8202842308b6f102e4d02050c641102e4d4c3218bdb1026205c232855301412f6e2348463102e4e2220cc72917b6510c40d8813102e4e3c09886ed27861c442268bc50c4a4c445e08419278e0c945038cd917ca3dd49e591e9224e11ea9e1d3c3102e2f0476ad45b1da94f0e376881710262f143128f050ca6195c00e812917824f0c8f4937ca27b13cc4124bdb8e52204ca21881b102e04c489e86552712190c323801d0c821894376841917b60c9462a513da886190c323801d1026206c40b938f0c4a04c437682bb227a4d54a27513d8c86191c00e8641102e204c31286ed025244f2a27cbc5289e2f029d2d3a516514fae5e08f810b4a47a407b93eaa8bf2c5c1e08b48a8bb2d046a38b0ea8b716e4a2cc5bb16a9515e2dd8b04a6fb4df457b54558b6a2ceaa29c5210a5a1f9a4e9c9d3107d51465ad8b810b622e7aa27c87d265a1ddc7c0944d864a45b2a25d36b107d4ea63ce8867275151265e09447a1aa2e0211dc23b038d486e90d8b14a88b2d0c1e08b10817302e45b85443903611daa20c38d265d50fe58983c1168950f65898d47168950ee02f88b4a8732db4a1bc5af16fd4eb65b593698b5e2df2120c24100353a565ac85b516fd11de40680150e2a11da54ece9505e911de00a8727153a005423b9075102604c42269369212e11d40338503286e4baca1a83570dda161440b9319275a195c329908109460adc2d29321820210b298ccbc517862efc98c9320a86b221464c531597864c5c98a943508762df2a1bc4750a0647a2a1ad3170c5a10ec5cd54338112022c0439080a86310ec5944a9d802a1c5454e53a7868e4e86103831a8cab205c32a4a9d802a11dc8759075274e2a749d0887709fa1a5ca16c10b10012a7600a847721d641d49d38813089a1bb49b4909708ea13f49dc86250c86191c840942d21ce205c5e29311153a4edc9d9934d284550b606a8cef01123a6492353698e56005223bc01520ea1cac23b534797862efc991934713e54cae1e38d9118314b8e3bc86d8a0f7154c047852126d141d639080149b932d0c1da8b10985f30bc5a8932b16c902e65e485f51741005640680b90e1602e438e80149233372465b4015802a400a083ccb701d237da00ac813002a140c2f180b90d7204c43768723123218342c092310c0221fc782942d057a4b8ca18836f20f60af4376882713f227cc6c78cd918ea1fe41928435249e4dbc9e281070c4a4fe2083c5a301c2041c11281e91c6241d2927d2b914be493aa18c355085d50b651a942d13c627846528c75282a2ccc5e88bbb17922d2ca17c7791bed50b63fc8325279603dc7c59155022150ae6d28b20a83316bc59d5415904e4e0c5728d251639502e9c1940b15c9504e0798da0802b203400a5411963e16d459153a3a0b23f3c41f4da58b5e2c8a270cdf715cd005605c871d00291296312869088e72c7c1dd8b36802b504440b8813017204c437680150e4611cc9d184711b4a138443f870b17822f1425287f9064a161406c806b057a10d408085a50b464fd629484a2894b4dac25289e0a7df2d8c292c5bd174d1386320936909c214942d04da58dda1c2c6d291e927de4fd45e053efa6d64fba6d2cda5179d4fbe4f08c751c3b39f4420942d162511ce39186b90dda11cc9d184710e162f149b58bc116263c1470e93ef0c4a3e049f8c32915ed4fbe9b484e10a3a4ed60d4868e9c3b496470e53a397821c8c86f44738e461bb4385847308e23c145e28bc126d622042c293a30c4a3e0406d93caa7474e8c3464473978a2f049b5888108e62f4c27e8e990d1a18945ef8f80a747154c28e93689b4b2b7c52b8b35179650545e846458c824cda252cc7527dd080660c8b12802b04c46d288132822205c05c86b9026250ac385801504024fc42c2420191021914782864326d21474a0c4015894a1eac9b6847309fa4ed410b801527463c1200ac33d282636841008014a76b019c5e2936b0dda3a649a28af7178250bc31293b4a85f3e0419690bda17a2cea05dc0bb008950ae39180b8a82302e438e94109fbb3f7459a542396560eec5a15411902e023c2709429102602e4a15847108de154c38584a3191e508ca088f04a8472204a118f04a853061ca14542d87822c72986d30d179d50ae04784e10e161c8c251847309fa50b4a08942aa85b2204a11942b97a6195c2d4942982fe17827efcfdf16ed508e32394230bc14fe69fc883ea84f09940e346818d0210caa12c3c11fa5508e0bb8692a84301aca0fc0d924d9507692281c6802b01140238014a8372bfc1968b4c9f9f3f3c5a354198b0a1a5c08580cf0202493c190541784de0ebaa0acb4d18ca2c6aa09c01901de2862a08c647006d503e1b0940d82d604aa12ec7c904ba1f0a808c36720220d8aa05c381163950263c78854a80f08542165405897e1a3aa01cd8f1261500694581cea7fb4ff458340b9901a02e29ffc2cf162d23fe47f87f8816f02dc02253fd876a2ce205cc81701714fee5948c19161d4fe69fb8779162a29e459753f7965629e458853f5a7961fe28d4c1d30449420600c91a89bc72ecc8408de2a3532b8438f801b235227529f1c1f5038d)) (q (ReplayFast.packedGroup 6 0x48c42c180150a0a1dca9c3c58926221894394806928a200548768d9b212e1cdc3eb8c2d13f6208c2f1881b27724e1aa28c6ed0c4a1ca45f785830c025144782447b95ee473c196860108f62d12a51d31113c633946cd881b13c6329459694a3213f1d1484f54a38dda528aa52cb2d23f62d12a51c9e118ea27a44db89e3194a2b3c5478a47176a2cb48cb805f0bc22e7c3178631215222d2861d0c3166d4d7640b935ca94316ec5ad54519f165142a4fcae9293b16ec575549b83a608f413c549986aa06a421b5497819a28d2a4ad4610b7632dc59b549396ae16ec5b5543b9dce50eaa48c9f9206e51ae1e1946aa91f1e0c24386d2a91b0cd418d44dd89ba4e32a45c9e313d227846529197136e31d4a3d805f28f1522604b80990815521e31285a12635521625c85a08a17142c3695483a1523d1aa40c5b9167d51fe2d78abaa8fb2db42dc8b9ca8f71d141c18824a8f318bc3188c09115251de2fc8385104d51d627986ac940327b445189e3194a0e145008826a32f32946728743232e48caa39c041007e1b5aa38c5af16d50ec61c483b0a8df278c672946d97de366e376844d1b360052a35cd7d22ed516e22c87430d594e268858b9ea6af14542cc843f09114c8643e92c18352324a928c871107147762d98b9ea287255422d46b788fa3a7a2c4c817178a205c2c48bc08bbb123c0244589902e1adc2c487230bba0d240f191dd0d860bd402d93888bbb1c8c38e881b102e1adc376945b28d6450c2c185dd1f15477603491dc8b13203440d88170d6e1bb499085890e46078c361925126d64b045a25251a4a23a649a252c19c3a281c66c842125811a164f08c750d09162699086b70e364d5c36187610eda1624a35535783ca4d5ca35c81721bd4c86406881b102e1bb438e936b165a4c8439b8b451bee281c5028cd9194a1fe48fd832d15f94c8639186b70d860784990858321bd3dbe5df8b9f1ede1f0a270c4e115c905a61678be71aba05a40568c0c840308043fc54698b5e2ddaa33c5fd0bf6229a4e7c1e3139e1b0a863d0c7170551962d78b20a8c71a7c3695461963e16ec590545f855a1f22a2dcb2d28a208069b589e118ea0802a28c7f9289e16f42dd94430b06180457883291619513e57483291609510e5758329160d162606e8588a85b0ddc1648360a85318048f454078b6a2e02960cb050b764b0235bc6b7002950161bb8d12a7d72d842da8b86a7a7210c41f921b0ef251129e5d36b10814f0ea2f8bcea713160c9c453bf9b1e46e29ddcb6109062e1a9d3c79b0fcd0cbe19788408b1348c42c4538f8b662e029c6c48f08954d5e9188582a68f1a34214868ea01700648055321a4624c8476a53438036007400c89ef0b6a269a990c6032719449e1eb9126a28717845f24c5f870e209a17dc1e505f51786300858288f706a43ee447795ee05365678a8f148e40dc5e140a1802a1c540a680a1102e206c23b84450b4217849a14131961216bc5834015901a00540508503026211ec395801502620284281847b029a178c22686ed1026205c99b8c5f0262005405085032285317e207934f18be4d6a83acb4907022bea098c72102611a166fb8b2c8263005405081310c0a2f4c40d9075029a4c82223ca8d1fb904c640d9075088a111c00a814d0142140c2f181311026205c38e87ab0b422f145e98bc123a24dac303942b020e01ac85e82bd03520d5421a842d0d0a0dbc2978d13162604a49a0ce5f275d4c8622285a0a63f1f4c34a5319979e2cc40838b48a62b2da429d8b4ea2b34dac5e2401590260284300860b029a140c22686ed002a456487685a1102e4c6200ac72700294bfe34c8d38a5af4f4c599401581420534281801522b249d687685a0a39f2d6c2de8b9ea2b311a4a214417809201142d340158142180440d8417002941ee2d58b80a0ab41545d24c8f88661fec2164bdb96b216ec5b645e18c02105a0a6c5dd014304c4a218021088e11140508817101a05342f0881b0e4e2f6c83d87210e56204c22686ed26ae2f14a148c8f0e2a085c98a9274a0f7473c347872126a92f6e39384471026206c01091cf088a1134376846908c21684232931f20f61a3a0a6c81310362f6c3129443102e02840989347029a4564390844d0dda1c549a09275978a4efc97f51598c4a45649a7844d0dda4b5a8acc14d08c61904910414da68e02340488625088a11a40a686650b0a169438a8c99110a45641ab82b7264105369a3809108c211942a98469029a21ec32a862524ea28146529367178505360a68696a68f4d1c9c7872b28a14e3e329865700394d4e29687b0a68f190c323801ca6830d1462a52d78e2a4b5a992d325173d4c7e38a9318a60b1c4c61752d7a6224c7a93ad44b274e50f28acc36f268d449e15d843297b71c9c050414da85a1612050d443026202845ed814d268205342229386829b008422391cf280a111c2f0881b0042473c0a69305011e4b5c347414d888e206c010844508ce203440985e1239e05344d7c08f24e905368ac814d0b4226bc4408690935f26bc9779262935f0cf4a0389ae97b7510c0508bdb224e4d0623093baa24f111c40d84450e3a17848939305829a16149ab5127a852323c7824bdba886008422380a1239e1f72050c80d014110661b88b448143206ca2181311026205c20c8bdb0142449c23087171026) (ReplayFast.packedGroup 6 0x169450c8653003a00649d644dd97622eb45d48779150e2b1c51f83fd0dda278c4f489e1194a274463a90a31dce20fc8c288410c4a18c41d9853524022c3c19e904117564cdc26e453580fe14d4485945e9c3b3a7c2c48daf1736247c23d840f0b7245dc5b54daf9d3e11ec2c4840f1b5e387495b843b264e52f295bcb9d0b662dfa00ad1e901b62fbc00a9230a1cb178c8f44e1d974216cc5c14daf8b1211ec396840f123e3a7c70e92b70dda4bd48728afd1b5e1fe41948b191f1603dc329865714322b826d7c58908f61cb4207891f1d3e387495b86ed25ea43946d78bbaa1cb10ec57a90e50ff20ca45888f8b01ee194c32b8a190e3d4bd625486251f164bd454d8adb17762e9457e8b190d321de4317863106520b1c63887f903de278c4f488b7136e256c4fb935712d14bd621d8b9d15ea2c44317863106521fe46ef89e313c217dc2fc8ca518ea13a49008ab0a56f2e8457c8bb717921bb402592f5256e1fe41948b151f1603dc6c3817d0ca6169450c8019091e4eb600d8048a5eb2a4c5258ad30c4a18bc3188f8b162a0ca43fc89e313d227846529197136e31d4274943a9c3b45dc70e52d588762e828bbcbef23d24b549974e9f9d3e162440b8baaa083297c6db94329d3f19a448f847b0b12103c39686ed0b8e3a7c5658a43176e2eec39c9041275a2dfc9de8af50b5e45dc41f8a05141232944e88823104a13a40a492f4a77b162423d891f1d3e1cb42078bbb176e1ce482093ad16fe50a498b50e5976e278463a881721c94eb63208bbb176e1bb40d491771b8620fc9adc5e314121a3c4e885310f8541063129041277a50e298bc5af16d941065dd8bb70e7218945dd8bb70dda06a48858b1122ee41045028a09194a274441187c30bc614c434750419832206c5954e9f923e11ec2c4840f0e5a1bb434c904117921de474f94510ff24eb498b935aa75b2f243bc86990dda4eb2a28cbc91b5f1de46d74e9f88f6247c2c4872d0c4a3a7c9dec60103521a3c25f85e09d3f11ec8208bc90ef21a6448f8589081e1cb43768e9f0ff24d6c9d6d10b16320ca457e93ad140e28247178d8b13a2366c4fb8d0308fa07a49de52af83ea4aba74fc47b297e41045e48589081e27a44db89f708fa3a7ca6153bd869206a40258117098a035c29885490f9201ac15394aca75b306440d8b32a62f514441f5303902e4c8a322c6450bc14ade4f08c75102e512a8bbc81726d5410623d843b102e2efa7ffc3291aa9091e12381c6923f11ec2c4840f0e5a1bb448f92b720822eb45d48b410ef245dc7c0832506560cb45878af301b6012c7ff930aa2ef1de45cd8bb1150e2b1c51f930322ee1fe49158421064a2bcc9de8b0ea2ef278c4f489e1194a274463a920710820f0c8559478a0831bb48bb8bb717762d0c5ce9041262e1fe421085b3064a0cb45888b7f277a2bd298bc73913c627846528c7528f6208c41f9185108617dc2fc8781078a2ac2820cb9d1776290c5458acb0c4a4c5c9d6842120814eb639c89e313d232944e8947b104619b42fb87c30f0251e28bbd17717922d2c3bc93ad15fa48ac4f489e1136e31d44fb847d290e20fa9d6d177174a2d2c37693ad0ff210842d9832528de2c628bbc6ed08762b4c5258a93168e2e84a418af9065a1fe44f189e913c23364a458ca5232e26dc63a90371a3251ec773805f22ed520e21d86ed275a1fe421085b3064a2c54a37d4bd277b036c0258ffea75b1a64a3752b7923e11ec2c492b7081d387670e947ca56f51f49988e1da97e4d8c21d92fa923f11ec4408589081e1cb43768e1d275a1894a14891f0dda4adc5d68b4115e61de41968f80a56f15b433486ed0b8e1a6495b8bc916962bf4a41922aa56f10ec5698a4b15262d1c57c832d0ff23e044f189ed19b21e0c3c28ca5232e228c81b947b256d4eb630093bd0bc1387623d8589081e38743209439275a530ca5f491f976e2ea45dd8af5123e2d0a70ec47b11021624207872d1c3a2edc5d48bbb16da2d0ca6285e3290a50e2a62cddf065616bc588910b16fd387623d88810b12103c396881b1c3a2eb45d88b4116521de408394710bc652145be542f97922d2ca178b329c3b11eca5f8589081e3874a61c5af297953060a9815505ed387623d881b110216243968e1d290b52143464e1d8b1211ec20794c12986281470e54c38dda178c652910b102e4c245a584211631530623d89e118ea3876885881726d63872a5fcb7108762dd2a5ecb8308762e1aa5dc0ab019152e64398839086e068c6714015a42a0052968cfa125a22222a5bd4b316c50b5e229857512d20b5c16a888888f711ec84854b58b762d8aa59c5bb16ed3f160c48fc4a9630b2445d4e0f85761e4c7074959803a2562a57d24307ae10ca2bccce519da15e44b454ad8692077c112447b901a11ea927c33d249d52ae1b8832d080952a659182c915d951b659382c915e1400e35884f10e9111ee40b8bc1102e16245d586ed0e52400c40b8589288e206c98894a9140e33643fc90df28da473c320847aa953210c59683c7239e442c58954a782860a02a28ca071c5e5142a51cae520b22b9aa36ce2f28d9520e4f18ce528a3366c2f052b787024ada9dcc1cb20214ade69283c5133201fc0a192b6a6bb427ca415003a6ba400a9c3c5f70e86208a9aec589102e2eac40b8bc326ba205c2c494a3270e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dac42242c586a21cac1624d1da97e2db23afc75f1a3954a603380650ee1549e03281e51875549636180a10d7d289637b8a24aa4714ec61e87c8a8c71214a315521868a3b2aa88c2c7064e5444a6cc2c707820c9ca6c54bda97a2df29f9d3f3163152fea5f8b76aa3f4fb45a04f1f859e3c7aa8ec723243d546e0f191df2a3308bc11582930411545e1a88ecaaa2b21f415d874b0f261f8aa89c87b1009544650e916eaa1f1fa4728ce510fc554365029058aa1703a453c4f3b8aee0bb24d3c019003a006c4d340a3864e028c17681cb1e753a5e1ad8e96aa130af40f08accaa0f28146fb5505833e1a42a81c46d00d53bde2a78ef6aa030ee45f354ff8e7a073462151d7a14a475a92bc04b24ad085e93c8216a4230e6c90852ff8de64bfa964c7a91bfd496e1a792c8a2b3156c92d43978f6e4562148c39705214bc618680e501c64bc250ec03f1439470e04c91c29d0746f4741430180860c0210bc34f042d280e8de8a0285531bbc1544a9d8dde2a72840c01d210153f6378805e83d71a840f54e0f8d06383a965c023259553ee1a181109a9f0b246a74d5d858e3572a7cc60d2225027619c809ca95b0af4a5651598d8e45629edc2c927b54b7e19e92dea9ef192c7c54fd9840e3f62223c35d088d4856433921482530f740944beb85b22faaa7ac3350d15016e13b805a959b0d5456654f3812e026420654f18ea61afa0f5c77d03d61b52a77c77b181153b60539010a9d7455ca0a4fad877637dc7d68be68cc30a1433044fb89f61dbaa74c7eb1df61542a73d1df03c608bc11582b70411539643d88069abf15946af51df83ba477aa70c779078e2104502892f194a281c1bb8d130bfa17ec8518ebf114e234c47c94e0a9c709b43f553d596962f445e494c327aa27daa70cd8f059e39fc45f8361202e06f40f78e30a9bf21843fe54dd90222ed2a6dc81117014b565d28b9b173a4b545d354bfa97e2daaa6ac35b29a9536645f9036a0fb41f481b54d7864e3f82a6ad34d1005534e28384ff0fd54d36406934ca9a338bc621534da69a205c5da54cf8b6e2d6299ecda100324cf20b4c3b502d1533639c86991bc627e44fd89f31c5e362c54e892d237a3334a3994cd0592072c0e688bf0ac61594447888b11fa23c40f886d70daa120c28b823315662cdc45b83b92859533657894cb8b622ba2a64cb630b622e9aa63cb5d298b16c45d054c397921de45e8548b975a1de45d954878a0e1dd2180c04901160c029fdd3fb17654d4600d9350a69b0054390934ca90b16dc5d0548388ae2d8a9a6cfbb102e204c5d5881728be4d345e2520fa41e208aa40d4311669410600c90409ab707246ad5431a8622cbaa3ac1c1008d51be2d58b50a8bf1c9c00a53d1a7a22c8295dc1e104f100ce06280329f9723e48024dd1859e0dcc8fd83b5257514e67e58b8485530aa43be8dd088b7116c29c87caa8a32d141958b1291271014203827d02c2224aa1dc4ef28e950ce579869915e94ef6a408b38a75f2d1c1b88af8a75b0694347445d8d3e11727dfc1e11f7d4e0e1a489cea66f0dc447f4217a75e03cc10b5327947e2b1c5d68b291682319458752f982f6061408a52f5a5f24b9641188271b521ce41b98b46a4c34b0c2d142fd8692075417e525f857a10b290ac79d07c6215287dc79d1b41410600d801d13213d8e9928bc287e3023c048879b07e2215274fc5bb16c1396e0d386929c3b0d5421a4de3a706209266ac12b19aa0aba6e6c34f05fa088408b4daf882e03c42d140159026005254ec9b713a21df4491827f0f8900ce0618032923f058c0ca46459e4e3d8a2c4cd8d13ed15c6139826f044914d657584dd8b5e2bb223dcb43065a2bd200ac80d002910f61a780d7034a3bd2180c555098902767c58d531eea194c32b8080802b1374376858908f6027400a8301087a4dbc7ab8f8b01ee194c32b8a1913a910f626e86ed0b1211ec5d98bcb17a22ef434c809d174e1cb400a830115fe1ce452b8adf0952278c6728de3199a0734652882505be10f2180cba7081e16e48bb8b76802b137423d8bcb0b122ecc5e88739177a103c5a6801515fe3734915401589ba02745d3858908f6103c1a785b9002a2dda16bd2152461027626e8bd108f62f2c2c48bb3177a103c37685c70c8a1fe404e8aff26de0ca48858b8905ae26cc39c8699153e295c29a89f91c5e33340e582dd117e16442b285631a0a1b4c445877d21f50b5e5d98bbd0d3233946cd891e813b11ec2c4872d081e137432286ed1b5e1fe4a148b7725ca16bc5c482d713660c945c4925f16362f2c5d98bd10e722ef434c8a9f14ae12a43768a9d13f238bc6f18ccd0ae2114c45f81b306020b4c36a8d051116027254ec1a910462a742f181df0d1e15249304daf8dda1fe45a6941b084250a458d8b7722164872322c47b09ba16245d98bbd0d32103c4f18ce51b36191448fcb890b5e17845bb46458b1213745d989e317a211ec5e58ca50e72171c16b8aff0a6b3afc78642d78b1211ec39684dd17a22ecc5de8bcb19ca333434c86ed1bc61ce454f8a5715be0b6429a83fd0c8a2ddca2d8ca5104a208c12f85fd126e0b5c45345358b1211ec26e8bb317a22f2c6528739169a47ec72d44dd88f616242078e9f1b5e2f5c74f85891b5e2e6c48f847b081e1cb43768e1d15e613743fc93990096361c07b8f8b033a) (ReplayFast.packedGroup 6 0x67477a804b01da035c04780f5229203cca8c81df00d615246d68cd117a503be0768355009659f477a96790352068c668966f1b42124c246851f2ce6133400f80ef2a32077c615806aacdf59e4076835500960adc566822d03aa07ecb3780f1091e167c20b567d81da0d5402580db019a035c08091df016e59f4264848d091e368407f955b856e556a8efc02303aa477c675801b2ce6124c56c567d816e117c92c806b057a59f2076c35500961c5cb4180ed1b421254b3c84cb019a148c67f8cfb01fd03b638b835500964b640768185033a021c77a849101ae132c26484fd2d0b496492f806aad0707f415b822cad03219c698567f9b0a209ab3ed67b045a10b418c8208acf7024404682b7045a0204216567986aa012c77a84cb0992068c27e9677a4b24b1c035566f84120244046966eaceb52f45c45673808a03fcb38c1d503ee08aab37c4a7004203fa75ac0ed033a3ad2b36ce8103fe2b42b35c7090d7959a6291852d0d29599e2378a60accb05742c2566381ba0d4c9168116acc30d6c77c565f86b6292677c94d484ff06bc13f825903e62924156565d950203a4a0a565b9b1e40dab2ccb251d7e2bbab2bcb011d7e2b8ab2acb311a9e2beab29c8712399058e0b28163061959462de8b5cac9f1c2cae9548396ee520c5d9564dac3a2dcab25c81116595926138827708654d4600e9350ac8f44fc551564582564042b21c2ab04c21f12b20d457160d58fe2dd8b36ac7b1c2c89f4fe982c23fa2b1dc5af17f62dfa8bac73f22e907760ee86beac73232c1855637945e2adc5908b0717d2319270ec19d1c39100638a8400ac6b1d843f25547aa8e2c1ab19c1f9255158c61a78226ac5f04ac0d88366a8cf4294a3391d6a55b1df4956540990ce5022b16cacd03820822b15c2cf165958a6584832915d9589e58a832915f1589609583668497099c125562383c64bf2956c1ef124530de8fb81ff2c424ab461b562183fe4afa142c28506c1587e2d78a7aa74b4e9458755c7ab8a2f1c5d686ff16b95716ae395c516bd58765af8457175d30465b48c111735586e5b68b39160e2dac3788420ac333e1457a5617964e2c341da8b3eab8f1becae356158096546ab09d051165958461958b40ac1f1bc45d5560d973a1bd45d0560b98760784035560991d2073a959c3252565581e8fd8b2082ab10bc21a924324b209dc0aa83aeac0b2e7437c8b54ac07575c5ac96018dfe2ea2adbc7172b6d4c5698a8b70abc7578c5ac8701176d57fe219810b085d57f6025810ea46b07fc91a55fb83fa57e60258228abef1db470255f58686012caae55f3ab124f32af8c04b229157be5d88d07177557b65f58bdd15f5492e391924aabd7078411355e986aa3ac2ae8d5d11655579e57c86fb15e510a621284291bc942b645990aca81b50341b355e58fe20d8a4ced0a5133a3e32af1c6f50df22d72af0c2bf03be08baaefcb37065a2ba2aeed5c115f9576e6f18de19bc23122aecc1db0d7d575e37886f916ad573637a95ccabab0afc11782750fc9574e1a7921eaba32bd41bb8bbaa82f10c4a0b8434ab9f0fb495a55cd8e022d62ae5d27f0dc1572637f8baaab8f1c045ab55c58dfa2ebaae1cbc90df62ec2106c2bd085a083413c53e9a7d22c9aae0cb3317ce2d2aadfc38f056a10b29e6cbb1049a4f32adec38111fd56ee0fe92beab7316f45ad55b783fa1b92adac191080d55a6a658aeca0f30e04ab4457b870215ec163832720f156ce7178ccc82a706ac0a995b182ae1612ad7cb7f0b622d62ad6c1b1014e224a16bc0cf0b0d02868f480db06a60b5c1a98bef0142200aad5c5b1161156a64d385b112b1569e186891b254156963d191c8ab472b4474055a18e2a417aacfcb2f1e262c52a60d4c10355567627f855489371e9c24d86e0ab37363c6aa4c039806006a6e3cdc7107d56665a583c11631565e294852d0dc1565641387390499564e14b82930dc51ace71786b305c222faac8c6df0fc9563e44287fcab1b560c0408c350dc5011e02380490dcd32c64378cb0ab17127c2d0558995e60b1c58755878dce1b8415087b0ab0b0f046c855838dce2b1437055818dc614ac3734d778a3e1a52564c72b06b62b2262acc551b4235daabfc777180131561a28c54aafb040434753eda7da2d0a78ec2c71e3955ee42180e9104955e62d68aec84df09bc3f5557784ea079aabacb2916562cd4597843b166555ce1ac81a91bc935de1a28d7701020c72a5ed4bd16fd547ea8f8b42aae329f4203556f8d8209d435e556d967616b459b556b96364fcc5885569858e0c9ca974cc19982112a708caf515fe2bf47088af2aacf291c5478acf1169559651f8a87158e22d2ab1c3571d955586104822caabf03dc1a395331ee9557615c955b83f608b2aacc727062d555e79d8b12aaab03f46d04f639ec6209aaa9c3c1058e0c9c8044f3b858e0e041e083271fc2329467689691e76209aaa8c1e72a31553e1a28bf8aa9b1db435e554b8996132427e8554aa9315cc1765547967235545755545a99e2db2aa1c5b716b955062db8b56aa7f16dc5745539aa722dbaa9ec6d3176931561f38c549aab0c9c6aa553b858e2bdaa5fd43f297d54e62db8b5aaa6f16dc58255359b8e4f4a66fc0f719bd54ce040831eaa630114023831e9b233644420552fa0f2209aa96cc63162554ae1ac8f0ea97f)) (q (ReplayFast.packedGroup 6 0x52c087528f98ae3fb407a928ea3eb47dc24e81ff0e165604b1091f5008e39e48f89554995332a43fc5355957e204c56f52fd801a029c8ac91190a2314442684dbf988e36fa96ecb3525b720645e2524790362c8a917c0650c3d47963148918a2bf27cc63a8a80a2ab2f443148b96a2a348dc6d04d099a122f428a3cb7b170e17a45bc512f98ea37f2892c81b17213d8e40b8f62a12720645cf507d9b1e58e27efcfdf10263a32830cb0323ca2c62746ce8d2cf22d927eec77715b13c267ee844727bd3c1e2f68b6e9d7b2c2c1e08b3c9d1b59e47464ebb969617b459c4eb5888e3c4a73ec35320c11c363868c7e90530dcc4144e678c961a3272ec3471f163dd407b8bfd0a520fd4a994c0f858e303a6c2cbd1298620fa52ec1fb14b935061ca846b17dd33ce411882709ce04ec91e4cc19a8e0f04acd8a06985720c418b4c0f86e233cc6a84ad99cfa4f7c4204831993221b4437885710d61c8439587fb0e2a496c41880f71f162ff4564852914c2423c8aa86631b4e0fd410c832090631bb44378857106239ac2c18ac901c2202c5e2931115b24dac4908d8f136e281ca5f86250b4211f4a9e483190ae21bc41885a50b420384312880b178a52fc5038d8f15b32bdc589943f1aaa2d12418c06921da20c42c14ac9a24a168a435c72710d61ff2344d147173119965bb86650b762f3a04ac73b012919967178689159219945e84ac996ee16dc32f8ba68d132ddc2db8c4b174d19965bb8bb317963504b308bbc8cbf21b464c45e5a126369a2eec1e500d514be8a98bc489b311fc2408c0a898f447c919445f9b0a2e5c5d285e516e910ae4268f0888530e0483e44178e2a1ffa108c34722a23ce406d8ded10060844110831b1cce105c08b43a3a2a2036c41b83a308d6162a20bd2f929810eaea849502841b33fc8fb83df1869043602583552d060b0c96e8acd00ba0674086827504ce09cc97c820c821b012c07682c306aa4b7456681f90756067403581e7082e51d42488463098e10a470e8437030a056408644298fb259aa20bc35501963ad21d5c06700d2152c0f3846d0eda564426340ef86aa012cb16822c81db03b41aa804b0226216cb3995e901b603340ce83ab0852117c20b80ef085603bc21480ed2bd2067402583550226036c38b964f2d06007456c442b9d764524264954b09fa578403540ef81da012c1aa8113019a0eacaf4819d0852117c20b80db10b63aec07695e900960d5408980cd10b659cc06d80ef075610a40ce845f082e0124248801d14324524a8c94e703be01ac2a5912e882f169c247841688530eac0768689085259cc0258717092a132c2a0806b03be0af45664429812203b4af4819d06aa012c26c872b24a630a4214842b248e558226cc0ed00960d5408980db10b62f4a1d5c0ef01da012c1aa811301b6216c1d58eb70e461ca438b872b181e103c99a8d1c875703b4af4819d00960d5408980cd10b6085c22f85dd009603b4af4819d10b60eaa22fc1d5255e006a1d5c5a5042f197c409866481df03bc076804b06aa044c06680db1856457caf4819d091a007415b885b075602045648216875703b4af4804b06aa044c06680db1856457c0ce848d003a0adc1ce885b2bfe21bc10bc80b272903be025835501da044c06696731856457c1ce885b01de01ac0ef92fc81df117c26484c50e523302076c21701e20eac6158045091e168407680ef0e56005410b9673075603c46158045091e20241ce80f501ee012c26c8da10cc60adc43a949889b302442908209098a52b422f806a87573c1c1d5821701ea03c4b3980f706aa012c2978e5d056e0a7c11294ad03aa01ac022845f09b24e3272ec81907f514be1f18da109263af21d5cf0701de1cac07682170e4645dc07a80f10e520d54025876b25b6011491781d526aa39741d592af1b423af468e840f0f5614bc3249334a5b759cc10b80f722ee03b4077872b002a1c8c0258023091e4b6c262845f24b201ac0ef94ad273e0822b39c35501ae4e160d18ef4a5b74d5422584f50a3a138a783c21701ea03c41aa804b1e0e48bc24784c525b60d549c28ef5034659da9c2c35501ae0404b42522f808a07549578da1092613142a093849e0f085c07a80f701e203b41aa804b1e0e04040d1922f1b4259dc22f804503aa4aba917c091245e008c22f8209295a01aa783c21722ee03bc3918e5d0e5603b407a872906aa012c77a80d72d0a117c05b81d5255e368475e8d1d081e3c1c99ac5b925a93c1e32496729d7b19642d0421786aa4cd40798ebd01ae0404b4582170a8615246d083dd2d09085e025835501de4cd48bb8ebd01ae0404783968b0e561ca439180ed2d123d9c1f0864f042d3c1e1ce8c2b268a02dc0ef821d00d610b422f9295091a3c1ab45d1771d7603bab3ec48d09893af68bb80ef0e560d5475e8ef4a66b45dc077872b06aa012c99a8ebd1bc94cd6077872b0e461ca40768355009606140ce81871dea035cb4280692cfa12e499a8bd31cd23d9cb44cd1d081e5a1e2d79674a66b061c99a567d830a5a14395967d016e117c262854917a559f60c29685030e1cac39180232ce62f4ab3cc55b0ab22de2b39c549098a245c3474c2b83aa2b761ce92fc81df03b41aa804b01de023c07a80f3033a539c6d68c2b00462b72897cbd3225e347496a966f8b5659d2615c0ef06aa) (ReplayFast.packedGroup 6 0xeb619c8f748297452c5468b3702962d1c1d68a1117ea2fec3fc8b4116861bb481492a316762ce467d8497189e16e496785a10542438c59f4a1194224102546d04102962d1c1d68dbb229628460a58b47155e29bc5138b451016205c5a589751679052e883814b2161111e0f48d9082970eb45818b451022206458e814b166e314c745878d1d6a07a4508414b968a111c59d814b1f622d0a0a5cb03168a206458e82cf151a0eb40a58b410d321bc48c7414b968a1d2c0a54c0390ca324432581010d21052e38d875f088e052c59d40f18b2e16842d180f101ea300c9534a8d951a452e61a8b1c951b2a34820508190ca192c42a4e8b875a24744928ca519da27b474587f8951b111c59d83ad16062a344f0907d98ea3074805d00b14f12a3654687f1088e2cec1d68b030ff21bb47f0907d166e420459c920316821bc45a190bb18ae165ca3a50818ab6441a83ecced194a42c4745c6ed075a1bfc5a08e8b2bb62b9a223d107088e41069468b4ca05316342da90bd25462cda223cc350c6620ec2b083ad16062c745408f1f140e363c66c8eb50ff21b2c3768b43088e1e345a2500b9f323da201cc04b0071401e38d92029a771d7469d4e8b8dda3a2a1d6cbdd200e036c6f681df24da2cfc83b83ad0b7a2cda803d07716720eb4b1f4e8b8dfe574c5a04bdf81b643221d6d0b117ba2d1440c881f064a2f7c59c90bd0b720eb459f4ce78ab637025efd229229e036c8f489df8b0e140c0ae861e875b4a341928bdd1b022d2c5a68bdf075a2cf440e8ebb13be189432686491502006450287a32b762a9465292e51681277e2d085a3093a127c07880f513be07540fc941c875b339c32080f101ea1684953849f03aa07e40e3801905f20bd411b80d707592f7e1928bdd1b022ce48838b03064a2f745a18f09169a2d2c58e82cf0ab63a2c5038a05117e329434c8a2916820dbc5ef4e8b9082210c8b88fcf0c4a2cec2d085a31b022ce42dd8b370e52368624791de9b0347a45f78503002533161678c1d1c621b3c0f68f931175314e5a186f9169a2c0c3fc89e118ea30746298b45108645c440c862516762c747cb8f6898a73c2461ac819168905160e5800b002e0bac0a2900687df0fb41f79235003130a639195d295c3012c7c580f71afe05f46294a95ac4247d40ff91f7186a061418f4a7581ea315a223cb1d169a1fbc5408447160641f450346598cb6196400c4a55807a00fc6ca8a6693df20fc147884293cf0d5466249dd91f6222c4edc127202127563918d0e934f14ec2f4920e93232f044088bce931f1ef4206497387de0062045c34d190102262828582810f022c04480870031256639c8eae928331fc9cf82191aa519f61d98c9c84cb34643c185150db101761969036808f0994114404386d239fc12a82328073153c6c0401d85861ca4745401b917627cc6924019803a006c00c802500720d1ca984039808e4d44012804300722754024c85f1931010e02393510032006c00e8025152a27bc0218d632ae656a201cc02506b619f44ee801d0036006401c89db10164a92023c019003600740128a9513de011c4d38991009216c44ac8c3f10da21ec4ea8ae10cfa263c4ee803980ba007400d801912e6010c4a080391b42044c06d80bf058a40a24c7c01d00360064a9842c587820c9c1638428809326444008024808f1edc02e80250036007400c804900860b144c787fb0992552c8d9846f10c2011c840498f98520092162cd1700490176012801b003a006402480431b4201744f3937913de16ac2d68959134e263c4c88115267a06a4162499186b600924c7c72522951c7e06c81a5021d0c062a48a74804b006c00c801d152a402c8be801b00320074820802513de4d0c52a85af13ce1c7c814950306011c7e00e801b003247a406d85e30c22161c570846f1bbe2642180d37513ba19f480589ef0036007400c85af13ce29549a1917d2082009438f82c70ff2278c65283011322263c8648c1715c1263e05f88ff2b7a263a9bac67d06864dd2180c01d003600641808ff915c2178c6925375a01627bc00d801d003216bc4f3917d0e3e010c6d0805d022a044c190818d01b60ecc81487f913da228c20392a1131d45f600d801d003201240218da1064a45f433e832d2052169408989ef01b64dd2a81c01d003600640218da110b629528bec3250036007400c80490086368408a85a522f94106820900b26f21ca49a1537980364de2820d00b0036007400c80491b4241042d29342a083402c00d801d003201240218da10996153c2d28a548e3f006c00e80190092010c37695190e3e410480586f10df21bd4a815041a08222344d35041aa321c7c3798aa12081546600c805d0036007402486ed0dcd540e9a89041134e1324265846f0a9e279c2dc8958860342e418049d38c661de44e9430188de012402183010e361322180c46f0b06186418054e786b6530664c88030e4e2212a5fc81917853eee7dd8b96a95b161c2818584812727c404982249d4f183c75351df80960d3c07a80f123be0122726ce4d16660b3c58c404581ea03c460180449ca325ecac987991ca151d62cf81872b054f7eacb9583030e16929cfc3531b4e3dd40bd94c0a72b20645c85213a42639ea9c6c04b0f9e1f4426686bb1599052e02586bd0d7e118c0eb81e1152a01ac07880cb017a))) (q (q (ReplayFast.packedGroup 6 0x4c045e48ddb0bca019406c81a30b0a045c306920d02ba088c5c98ba11b9a323c57c83b320425b74a4045e586b2179406d9677299247a22f2c5e5179245045e5966121ce2e8483296eb2ddb205c5c956eba1ce2e8457c9141179659845db96cb2dcd41965e4965f269e4dac5c98dc38bd2370a2f2cb15043344045d08f39111a0d648328b8301ee179410c831eadd3597c5c956e790325202b72c9070501596eb2d91b8adc720649b54d419a82453ab70d34d17255b7e2ca88428f0f01e403d87869a23344417556dd90322efa779d03707023bcaa6fc49d28e94a9e69290630589499e4088bbe9cf31c4c7958cfb29be215c93344478dce1ddc2234a5f868e3e2c5fe92a714be39e2953cbfd093e3e2c0c4955e9cf34a9c2cf8e78adb70624ac64a0f868e283ab6ccc2b2da95b5e06d915cadab1ff440183571109301660286b4ada72b9c1e08afe97e32f2c58a8cc115f10d461a88bf0ada31274370441786b6105ab67c5b718895b364358ba12ce62c527f3c3c113e627fc63a88a31a8e333c420840b231218e43c08fe6ad970f1c81056c9811e06843269218aa3f547c5a5542fa85e2eeab63c2a300315b163a0838322c95b0e34c89d8ad8303f42d356bf901e0fcab5ec1f9189d5aee4058b2cad73185464256b798ea35bab5ac56d185d4de69bc8b66ad672e3c2ad8b6cad632d4c2ad8b4ead5f2e342ad8b6aad5b2e242b08b98a7a34f445bb56aba62225a2b54c80f16395a9e577855b15d55a96047808d0f695a8e59e83bb16495a868b88aec817b02f4043569f8c522e7ab4ec3e508655a6e59a82c915fd5a665bf8633171d447688e8b8cad2f0a8414987e2a4cf3cac24b88851096169c07a9266ad2b06a443e84368ebf1c6c3af569385760f8c21a4ec39cd20e7c76156918c6641624d7ce63135e0fda928c61124a15a3e43a8838a047204457b40d781ae408a068c0d1010d4bde25a92f68c9f193cb474caf90de32bab47c65100315a36294968b830e0062ad1c1ff0e22568a955c34325555a260118f60ad0b240c14056798f221e4c00c567390da3ce2b35c17b02f20c8a285c6ef0ef6142c3e156658d321a740f9564f9082300450285ed194a2e4c7498b8c88a3222c22888a89e071e847814f1d9e3a351ab1fc189003158b619e8d00a993140c2c34c2381b2599239ec08f01220fda2f7cb89111a5322170cef90ab61bf422b87b70d4621ec430886d16962f44b3a8a5315b62a6c5dd87790d3258fc5038e2f1b1622fc35686b12bde06cc39e873b08fe0b842f7809518465002170c4570d460b84b168e10ac7f20fc420862507823e2c9f9562d9c5e25e4358857f039202fc51a4c4596ba2d845ab843b16b10b867178979117e3114170857eab3b56748a455db8ef2458aad4cd1716a5370e3148dc2ab2349dc2c28ff72b07034c04350ad8c6242b24eed0dd199e0d8c1b0816d04a62774604531388764c4c68255739032512a6c2cd85177555863c283c9108143de2f490f71d5d552e5868a79164d396e43e8e5aaa7b205c22487349f131a7c7c4553387ca0f8c00c53c988de492a023c1d3008e4f22a98c49108c2130a98cd31917990a9600c8203248a1e8c15240378c9a00daa8cc49d2a171684324947497e711d45f98086a8eb1694a3a85a0a4ef483493b550382f21a3a3d8c0dd0c26161214ec29d26a61ec429585a0a7bf4f7c2d054f58e1252e6acb9582a83b1c2c90f533da67a2e32a01c6292a154e7e3148a78a6f318a45b4537596aa18a45b15345a37a28fa9a1c1871bc947563d08add8f460062345c3d9003118760c2811088971874405844a8c3b0e741a482c310e6338c69881572971112e4178349073a202422581ff24f64a04a7a934502022b4410ec21d086d13ee035861d057a5262225d23515ba1c2c1a480ed073a1a2c17a80cd04ea075410e80870ede13eca4c850508964a9c6174add95ba0e741a4880f23aa4d0c21782b704164d4637195810f614d0e0bd93492b19475621b843104164754371533d8df62e4a952c7110586089a94ad295250148d69bf91df8a0a141c2c147d993c231d45428bc489eb208c319950a80c7018c3c68ba7179e16f43ec8f5683371e34034874f0fca13d48ef40638e221e345e79235254a018c3a7854d0fc9018e5e7923510e246cc58d887d169a0cac5e887110f1a4d0c39b874b0ea22ecc0cd920d00c62ddc4fc8cd9084216bc37f8b890fb33fb45b1419ba3662c6c43e8b4d06561c448958aa503f24d0c3a88ee90fb21e34370819b060a49fc10f419b833607e434790e3267a2e229a1c87110fa205c89581e90f1a1b845e88b4d1636112440c8735166a3c2411882cf06e63ad4a018360a67b16bca0f8b76a54b21f495251df9032477c39a52a58f1a1c4437182a723664a9291ac78d0e2248d437152e58e9e15343f05235a36648d41618bcf054e4a9658d8b4d065607a45a68b1b101620645e88b351cf6246c75a5235a3662c6c388878d179e1f8c3f487370e961d34774854f17662f445b186ff10322cd491a89f919b216ec21087f926de2ddc5a683251ca548d641291fb06de2d34914c2c32931483e92183d90865477e4ca912aa36707fc388912aa2fb2dcc2f68b94a20f1e643cb8018a053438c2d44e8b8c662e5a629c875190a10c254cc49515312a365e68dc7179d28465b586fb16e1) (ReplayFast.packedGroup 6 0x1c2c10691fea90b0d0c5705313859a030c17745798fda1fc42bc52ed9fd61abc35681cb08a14b3e58786fb16291cce06c87670d7a11c4234873300d544fe0b68173261d43fe75f90f3a1e650b20c1c18313213aae4088bc0841f48d489f41838dda4c4c0c18b73041e2ebcae38bd91d562e1487f8de9162d43fe16783c721fe29b48b886a5140a2f04652880b23da2f32755c49719f63e3c6278777162e07a460c8a071b1e3aac7184ac9892e542a107c18316e620ec989835d149e2a5c5e38ad7041e2ee43bc86f716be2f044058817179a2e548be855b26323f9c57d8ac905920ddc4fc89fd1a26371c60088bf162e18dc1d9869f0d420cf4817831d111603848664fe786925472107c1830dda4c4c1ae820f0dce1b848fb81e90eee2c5c60c82cf078e28146c88ca5064a487c5e08ac99016205c5e6917d0c45083e0c186ed26260d745e38bc11016205cad28731179a2e548be8de9162e0f1c107921f0c4627cc63a917114f22e143128cad24fd083e1ae86ed1bd22c5c4058bcd102e45f45ca883b152e2b5c19295d306aa2bec3118b4926325b2c3df8fe683071bb45e38ac916be571c37b8bb90306083c6f4c3432cd9083e989835d162e0b3c1e38de908fa083c5e04831a192184406c8ff70ece49dc399d5d9019d083e58b883b170a202c40b8731179a2e542b0863322e2281c5028d8f1a4e32942ce80e11e0a574c3998afb10624afcb1c873717d61afc107885a9bd34c4c1e382cf06ba1b9c37092cf03d21ddc6c88c19064a281490f8ca517821cce40588170e5e1ccc5e686bf1bd2188c0f080cf24da3c2a0c1cbc715922d7cae3931317821bb437b8bb90e62205c5ca880b179a5694a4285a50b46127493f864d030606245d180bd25da021c58b96cb15f55216a4292912b95521604794df01f11cc60eb81f90d7e1cc40e34ac98dda2f045648b8524062f6462b8c1319f6373e0c3929095931bb49018ac881f703ec05e4ac99782205c5ca863310162f3441d86ed26260d745e38baf17b21ce46e78b4926be2c5c56484f526fe178c66d535f867a59b2989cb3110322f02748c5851fee033a28fc5530a3e3a4211cc5a10b46127c05d80b701f2161400c860f241a08e4921836ca5db1bdc8fa8bb8a5672ea45ac8bbb16da2ae45ce52b1864e596a956c83b2a6945a616395a68a171a642854c0f864e303a75ac2ff1d6945569598bdca26b1bbca7f412f8c22594a06ac6ef2559021e06a8086825b04bc04340fb825a021a06fc0fb010d032e0658086819f033c04340cd819a021a010c02101bd04ce0108132803f007c09940ff803e03fa889cebb167943a63099112997303643098cb897ff012c5ff4d85a2aa3612847c819164141c641f93a326bd419640c8b24a04314843484f19834e43a2695c8191e1133d6acc8bd0998b5b4c5714cbd967a156c59c44a78046129a647c18d08192fce9768b6c81a7021c069858497e316bc55b4ac9979a20c657d8bcf16622c5c1e383772af515d63f688230aea1ab22f2c0650ece078465e43518a0e10c4217815704e201aa111c2190b662f1a10ccf5d24ce088c10c8b71111a2d74873948484472f2cb30821929aa2e4c5b88bc90bda2d1c5df8223123220645974223acc222345ae821916e253545c98bc90bda2d1c1118b15177e2edc5e585ad17062b4c5498a4b0c4a18dc31c85a301c22064597810706a21e1445b4351996e041c66289f2844722345ae821916e216b45c1822315f22d1c5e48cf5110a40acb30888d16ba08645b894d517262f2c2d68b83075a17b448c8b2f07d20c26aaf82d78c923e2a111cb471796598410c94d517262dc45e485ed0ab622345db8ad31526292c69289f91b1e349ca888b15068e088c1d9831d1eea03845c186331a55088e5258ad317922a4c5a38bcb04322dc4b3094d51726156c5db85ed1a4a27e46c79511162a27cc63a919d108640ac5c14219add20c5c10c926717950866184822305ae08644469661168e2c541e08af9058e2edc1a88b830ac245c450287211e322eb21a8cb15078220ec57c8327058e2b4c5498a4b15923f840708ca517e24a9c3128629179216845d08d230a3e21b489a430986b24084401422399320b5c57c858315422eb4b308bb70d32161c05f85e304322c541638223179230ac8478b8306122e4a111c2d715f2086458a822320f22d1a184c86f10ae2f2c90d8a6c85af036c2c3888d05ae036c1a98ded229e0d440ef808708ca308c03542d7803e008416b949723d2078c2818bf284333ce41a3888d2cc2323c5c180f71f162ff429484a308560c246478b831e7217941a38803043220c44424219868e08644014c8f868e200c64790218e42088a647c88d06120d1c4018b47298e59cc5df8721191d0c261a388030e420c226a1d6dd165d30fe06d916886135984446902117060bfc5ae83090b625b32184c88d2cc20d1c8108b8316ba0c2461f94c486132eb4b30888d20422e0c2268b5d176e2f2c184934f26d6350a184c88d2cc20d1c4018223168e2f2c5e48bad20422e0c40c8308a04303dc5644309861218ccb70430996ba2edc24186f3165e0eecb76856122e2281c6938d8b0b3a0c249894c8facc232644308bcb17922edc2f08b930bca2e0c3198c8e9b9b41c45034c8f8b06178c48c96e68bcb4ac47c54223acc22edc1ac91411796)) (q (ReplayFast.packedGroup 6 0x1d416187291f1603ba99fc853173e29a443387370b662e0432c82bb0f3a1ca43f1530990fa0b0c76952c180ea4c448c49473148e0a428e2d20d23993b4e2a78ed29dcb17cc772518980ea2ed2646c5e31951214e534887d00ea06a46468b6f10a64b047ea90ef25d22d6c03482c10bc6151c26989e7293207141b7925916264fc46544853835229a443e88530c9e0f8c4f34853978a1cdc534807510fa06a442986250586279ca299499076607140c4884316260064503929919b215343fc925927e132360d48a6910fa01d439b9189191a214e37691c513ce478c29182a310a61ed2646d1890c4a06a4534887d0e6e4c245c894a10a9e5c1c5e2933f13e6278451487f906de0c94646533f94d231d441f877700394c26320933ea31329a443e92c129413f5690690ee94eb0064374c547093101d603a8207ae222f0203ac20716265c7c5a28075178a205459683b52e3e2d145348a7500ea2f143ca8815165a081c58982cf06561ba44a38d8f19b2108437696388dd31cdc5348b45173e21944098b910dd22054596832b148e5c8ca4491f31152237c7ea86ed0ff2278c4f08ca5183a4c244108d69123e101a7eaca6910ca1cdc3f182a71cf6252640a8b2c8dd30cac50083850be6108441386ed13fe1f8c4518fd480eb29d45cf971f168a081c589832b14d21cdca1f807514021084ae486ed16b6153c3748b810b5e2dbc0b387770fca0a9c8c489471286363c63a8d4722e216545c88d5528522bda0b3c385108230045058143129101d6b8f8207287e2d145898075140e282c66c88a308421bb4ae48b5b2e56059a374c6e90c92304ab95c07914ea2e7c534854f148e5c7c5a2820716260caca44972323e622a446f8737032a102c95082a715ee1f941a78ef70dbe45faae4d71f168a081c58995c90841059e534972b02be441c03d80732e3e2d14103943f16260cac03a8a0b114652245038cd908421bb4502894d1b1e29d45cf87370a9e1f94153840b1cf610140b38fe902c62cb441087f10baa4492b95ca472e3e2d14103943f16260cac03a8a0b11465224b9191f31152241446f8a7514d21edc0ca97168dd3153c24b8c130c9a441c3748018ae2f0abc2054075ae3e081ca1f9723199e01d4036806f133d01d6b8f8207287e21043bb8b451626351c6678a75173e0cacb918a6900ea267c73a863914fa05c45c08b9122d23fb457b8b5b0b7650a45b74075ae3e081ca1f88410eee2d145898d470c4a29d45cf8a4714d209ec03a828d25622bdcb8b8b5b1fda2e042d7917116de5c96a148b90ae2f29d45cf87f52e5616d4012958b170129d653485b30b7a5c5c5c08b5b14ea441ab8fd7252e3e2e7c2d985bd170229d45ad571f94d25c94b8f873710fa0b0c3f5854f16b65cae2da8b812e53193465657278d2a1f560d0887d0faa153490752838ca24a0ab92ca69220e1cdcb8f9187173e5c5e53485b30b7a2e047f68b5a840f081cb8b8b80ae471d0c5d552378b7a2f02103c207246e03f4b29572194522dba91bc20717fa3f6407b8322840f2ff424f82070032062455e4207a46e081c371971f8e2229a2b8ec3190dd55c6e324864d00315c6606f85a4ad831c440ff86e4a46f48dc53491072e2e2e04b8c8b9f0c9a5b0291bca690f2a2f14b888bc1220e5c5c5c080fd0eee48dc36f831f06460c941d98841140e3364ae487f8ae335c445e085bd246d5c5eb888bc10b6a48da54cc797153148de91b8b5aae2b245c34656018a8a132a91bca690e6e0d0c0ff92370e1e3a0466181850032441c14a955d2b6e12ec3f253a7951e2b3c5da8b2d2ac222f2269d5d72c01126643393a688cb4dfc094833d192a36dc07e80df0032126423284d2ae271f8c77d87b4ae23556453451c58dda4712b87c2c12419461e43e9107230e5c3a941c3e525055c3e883801905761f8ab86c3431a015c2e27f8550808b127424f8044ae13441c3f24d0181ee330a4cfcbab0e8a559a148cbab04971d1456788b5176907161ee83df003104ce43e9259086210bc0d382c100d502ee3278854803f0e34148833507aa340418d801f06da0a640e2824b133d007e05d817f003d02ee05d817f026534a64348d28ad3b0684b4e5707a5d24ea43275705893a34662818474942f34643c18a16ae071c5c00a419794fa065ab80c3292dff0b1c8cc4c698f0631a276ec2c706520e2476e8ca8adfb0f0402e56fb98ee45c2b7cc639078a210a16fc69919ca32944b48ccd05be2092b7bc1a910fa279ab7ac38114515bceb698b3106562c74b698b31065203b457256f18c4a1a52b77c7371b855bae3128c12ada75984b6955238dfa14ec61e95230f961e044598094adcf5b9c5964cc98c7633229b8c49726e1592eb258b34add303842ce56d386b63b2cb69511f8bc6447ab69d64b2da55b9e40b8b24adc30d14a6056d3aab25b3659594812d775aec599480790ee201a430c86119315b1e39086bead0b1c8ca8d4579839615e4255567383520cfc21a565b8e523922b29c1ff0645572e28c82831165569e6a98f8b03f6438aaccc3e1067a10ba3a6c2c30a9e1ca400e87eb0e9a1d743b28ce31356396c0d3852d2a6b3f14b638432aa17050cb4254df8f0a537a45ad19729fa22d273ac3c51ce953fe3c094df87862102a64c32d298f2fd46538c16a98b2564597538b8c4a167c9c5883ea92f) (ReplayFast.packedGroup 6 0x47ea879cb8f16da3b7c5a14fe390224c42799c4a10d81316662c85529dbf17b465b4dd395ca36b640c8af69b432bbc9b88c8f8b762ba2534d0f31bad267e6e9916290a74ddc589447799ca3294356911f10450edeaa78b12840f01d4103409d911a2d6a03ac477076e2f144098b91013a2d6c4298b45231201d49888a472e4629a4394899f173e17a42dc85b316de2e048ee8a21191e0d3c57b8da12bea2c4a6d0cd2513f20e0419582c720f232a445f8d1101561bc413080c9158e3cca647c2b9011a012c8bf81f527ca3f8a510c659232a49824cfca69013a2d6c39483b7178a1cdc2a788651c921f84327879b00320edc5e28a6910ca02745ad854f1d5911de1db8bc510262e444298b45013a2d6c5348737070a17cc41389ff11461ca44cf84770a9e21947248ed30c9e0a9c647869488ef214c5a2881f076e2f144098385172217cc41389f9133e462423b86f114d202745ad872913fe228c489813500a61fd43db8b9f261616e40c8804b16de0a048ee890511d233ac57b8da106862c4c556907903a202fc0d693e514413686025915d15c202fcaf94ceb869e5b5a4cfc7f708ef29a404e8b5b10a62d141db8bc510260e145c885f3104e27e466c8729026a1fe4192832d15ee012c6d6915d173e036c9c843b790a62d143fa918900ea4c441db89e313d2278465289b718ea11dc3768015142e2e44b7c91b1258111de4cf8b9f1b5a11da4cfd18910a62d141db89e118ea537c4f18ca52e4629043419477133d1a0e1e28ede88ef4624b079189076e278463a89e9136e01d49888a1708ee46244298b45076e278463a94df13da228c523972314d21edca448a0123e622a44cf890514fa5c5a23bc4770d062bdc1db89e118ea214c5a289e9136e01d49889189142e537c04e8b5b2e4629a4a1f83c51806267c5cf8abd870a17e46544683876e278463a8853168a27a44db80752622462450b947329be27b445189e3194a3364523972314d21edc1c08d2529e601741e2899f1166014ca854477876e33644298b45103e0d0c1a7943f08ed0ede04e8b5b14d21ca41db8b6f0b722e7c4298b45231201d49888a471b5a1fe43788a87158e1a0c1a1834f16262bdca6c857305891a0e1db809d16b629a45b785b9173e153c02584cd0b5e2e0477b848f08f201a4033873700ea1fd441d8abd004a2bdc6758113022a36cc3418f8b2aa133ae1db8b6f0b5e2e044298b4500ea4c4407b9556804b123c249804b1b42044c08a80cd033e075467580249b5b02745ad8853168a29a4192832b065a2c4c57b8c03809659c42a78ef7099a111406693d702250ede9c783b6957b1f843f584cb2d4a14ac14b80248b9b193455e43b790a62d1404e8b5b14d21fe4192832d0e522bdc6d6804b01b648b4af0915d241a47a204ec853168a01d425497111782134c1db85bb16de02743fc842122462c4a04ed711178216ec5b785bd173e02745e28853168a291c4f08cd90b9a31d40368073078a01744218af70c725c922e6d18910a62d14b888bc1013a2f144f08c7529be12a403a84d3262227a44db8c6928e6278c65283b70b1a5c8c4cf804d070a209c2f985f917222e7c45e86411f1650f204ed7111782501c2e68b9f013a12a403a97111782134c4298b4529ee2c4c210881513c62cb416796aa8b9b5c4491b409d813a0eda28dc6d7051a1b4a1dcc3c52ae10edeb88940717810276534809d0bc60edc1dc8bc510262e442ad85e916de2e7c60185848773214c5a29711178212a403a84d3162610844f688a313c2307463a89e9136e0cac3f8918926225c8ca1f8c69233245e450091f32acd0ede04e83b716de156c2fa938917210ede04e88210bc616343f884a900ea5c445e084d310a62d14b918a6922461fe44f189e1125e449459690f9178a204c5c885f30b9217a42e685cf173e0d8c325886507660edc1dc85a10d1a42044cf847d0a621ddc28d50f9965a214c5a29711178212a403a84d30ff227b445194f3262246244f489b728e6278463a89e3194a291c63490f9278e0eec7e99571274d449625480752e222f0426991230ff2278463a89e9136e02748c49311102a2f14634912510a62d14b9185f30b9227bc42183c5133d0a462f48b9e813b12a403a97111782134c4298b4505222c4c04e8b910ab62dbc8918ca906de0e0457b95b98672453a891d711178212a44298b4500ea0cb457b8f8b22462fba04ec4a900ea5c445e084d310a62d14adc8ca9065a0272adcc853168a0e0404e42918fe212a403a97111782134c4298b4523124c4452384210656278c4f489e1195226dc63a8c1d070a51ccadc8b9110262f1450b9199052156e64298b452e222f04254807509a60cac654855b16de214c5a2838115ee0dbca50c34f229d47ae8f588269b47368c57b5123a2462ff204ec09d15ed50a6a1f917090a7092c5e091fd14d1092e4298b9f2b724624b07824aa7e3033c08951dd891e118489b4d878096361a125d1dd1702214c5cf8a6904961fe42dc8b6f0e5245dc0258af706522c4c6c3cf8b1b0e57d475b933f82fa0062125d18900ea4c444f189e913c226dc63a947304962eaa183c30712d1092e4298b9f267e2f148c48a41194a47745c08075148e16e45b7917715ee3b9c125918b1dc22cb44fa8b12a3bb214c8ee538fac1e462299fc853173e4e3c534933f242a)))) (q (q (q (ReplayFast.packedGroup 6 0x34942f187270b0a02fc1768c0f064a2a9c40396e0a8ff284c56b91fd15a6284c56b8ca51d7e1ce4a3f506d989240560e496c69f6b10ec7658ac694b741b455f4a1399da0ddc1649015017e0144026806f00e2013c0368fb52aca0bc40e58a5b142624bc6528ebf104e01d43548969102e2afc2e78f932ae323f4808555f8b6a2acaa92c71123c5405646b9015156d3ed646b8ab719da32941bb82c91f6a2afc75f88270e6e178c2c2938f817e0bc40e495249f6b32947da8ebea04b1d2cab34fb591ae2adc39b90250bc617a4561955f1f6a0cb45578ad3013201c4037806d00a2013404d804f06522a9c4ea8ab30e02525c558957110d22b7c3bc938f255a2aeaab8cab3035243bc96f86970a4216d400c96c91575557e7da8329065a2a9c557871d058621f4b398efb03893ed646b8ab719da3ed246bcca51bae17b455f88d72cbe2b5aa3fcaa1158d235e2f68abf0bea2b0c67683770592235c2ac857715760bb48858329154d235e16483770bda2afc2fa8ac319da235c06182ed06522a9c885947e91af0b244b48ca51d7e01bc036804d125e557c46b88fd025606f49ed555f859225a452d8a13009e33b41bb88eb221238ec6a68329155e2a9caaf888f0d4212acaab555f8d361a7caabcac7292e2b2a884c6a9221155462f98ca8a6df0aec43e81a92d2a10d402d9298a67f178c6da4d7f8e2200521bac375202114965e580130a4a35fc4f18ba717a21ce46528eaf211742445cc4d7f979e1bec5d385bd0b723d5c5b18b7722ee4dbc297cf8b01ee2ff4249804b1afe286499f4525979e2e9c8458bb30a4a2f3c5d390910b7a2d8c2c18a610c3e14bc39186bc8a5f019c297508798da1f2a6a0c6bd2ade1dc2292cbcf174e422c5e79087174d004e5e58f310a4a2d8c5e88bcf174e16e45bb95511766557c235955723d2178c6ef83251a82004aaabd5571699557e5a68bef2aaf2bfca0d94c6aaa32d3423792a31ff22fbc5de85e315fe506c37a8381195114962928bceaa9f1a7416ac2d5117554ae47681d0aa1734244138bd0a9eb173400c5413a742504c18e54ef819e161aa76c27302b201aa8afd15f25e9520e40c8a80a23b59d488e96990c6610ec5cb54778c662e02a17c54908da133207dc0f901f5501e4ac95b313f1076e0ed806aa7ab036c65d53a78a52557a332c66513f14e5ea0f9276a72307a418d538f933e1f229c4c091011a199a7b5cf6b2a562212795c8631e554ace23e859c87df0fbc9404a89862e2a2438a936a95132f144048a88a0cf419c5be4a898e2a2a2255cc3532cc65b5a544c7210e562efc9b586ed269a2a241ab8ab91c5a0e5a55cce2d17792a269888b5b17864acc1cb8bab168a21841ad8b9f15122ae44d68b6f089a20042d8938917014ace9b58bc316b64c445de8ba9171e2d0c430835b173e4acc2f48801135a11342d88b7f2713161c5f780bf15ee41e45898cdf01ee3e2c21580cea6e3530c5dd50a1870e428460f52c1a55a2e0a2b8c1c50032497c0fd857099431c5c65052ad81ee17347c58a190c92006265dc2f903ca32ec17b52a78f861f2c12c82831d8949d6064800b29d948de38b8cfea45b1dfc31b8f80a3630c948f485851fee2f7466f80cea1e711a43614c5f8bd2317a705c64b0d21356e24b8c5701ea53d42d04bf395d20b862de8af0808f07e4023414d829a352c1a98c7f05c247a45f7867b0c1e3b2c93a42e195420b8223fcf0717210b8623f82e093bb3f446ad857e85c3277440d814d18fe1bb46a5886d06a6439c10c88611a3a3154ab58c252a3e31141708bf31b2720645d54bf38782206c10c843b0e722fccb71832e984b2f445d98bbd29062e6434c85ed135927760a68c7f0dda352c436835304322184b69847f29aa347462a956b059e27745e88bb316c62ef45cc87392d852776b69886108fe05346a5886d06a631fc62a956b059e3474a6a86ed21ce0864a8f8c4507760b841b98c252c9e1de45d48a8b14862b2c5c790f317e6115c39c869d0d3627cc9568c0518ea24b44ee4c5599be569a170c86d0b1a2ec41708b96984b0eec1b9964f0ef22ea45f98e0a88ff47640a6c65f062e2a84873821910c21c54708847f18aa55ac163814d17a22d345d98b63177a0e041938739182a464c4fc80bf1c5e19946128d96829b2a84430831721ce1c54708847f18aa55ac163951f064e0f047f090e715420c5c38a951f10c211fc62a956b078238441938d930b4603846aa8d8f103205326c9d51f10c255ac1938ced058e317465283c1043218949e98a071416364c6c791b1114600fc60b9489245a2ea262ac5cd1f16192462a522d9a4a544495382c50aee34728d8cd8b1b1e547c5d88bbb13ee11f42d28bfd01c255ac67a8d5488ff2a84430831721ce1c5470882192da646c45e88bb11696294c56d8b61177650bc9ea8a07140a11f4240847f1b1e362c4978bfd1a0605a4ab551b19542218418b90e70e2a3844376940b23620c26ab585cd061146c6b6982c904320bfc78491b12a3e0c9c8048fe10e7232945638a87147e2ea4953948b29aa593c5b551b185922d345d98b63177a43e419387390d3227e48c98e2f0cca02fc61286aca0130b1c1e09009182946562f988aa9aef192c2d08d77243146263be94eea24b01ac906868d09fa160a756cead0031448e0cf8018a23f0a8c9cb50f98e72) (ReplayFast.packedGroup 6 0x51c0158df90aee02ac0648ca506ee209c75f84f308fe201c49782c91182231c469889709d2095c8198bb306ce0f2c2e7812a9bf30b244b48ca51d7e081c676837705e2209c0a384f3017200ac71d828708fe1954403892f05b237e45d78a87176641ac9cc8257206646cc1b38ba9014e1a8434f8891112a23644638901202a28a40644df9994a0ddc41381471d7e13cc0158807125e0b2427484ab112e22bc46c88c7120249d480885ed1dbd02e6143837719da38ec32a8bc706522c546a68b4705920bc4652881f104e178c05f83250b0a02e40d48f9b17063bd432a90cf050f201c4978ced194a0ddc1648ebf104e428c2798eab0ada37e42f9828705e200ac7b142879bf224bc65283772146209c75f84f3100e17cc01688af12020a1c2e788ed059244244b44df99bf2329432a8ebf0e6e1ce41bb88270bc63aac2b68ced05922e545d7938f1ff93aae65288070caa46c4527847f16e6519c47c88d307622f3c7558377104e3afc4978ced05924284178857701863b7c4b4901506c546c67558df9994a3afc39c90a306ee209c4978df9214204f49ed8287036228c447e50a1805a329475f873906ee209c27990a3100e24bc1648897115e1c6446c88ed120225a40e88287016606c4a074edf994a0ec41bb88271d7e24bc1648577018625a4095816b1dbd37e6652837708fe209c75f84f32146201c4978ced05920b6471d82f1064a00ac0a38897115e22ac46c88c7120249d42bb80c312d23b7c1d99015153e4d847408df9177940561e483cb037a589276fd42d09aa3b7c0de4eab994a0ddc4138ebf09e6428c403892f19da0b2451485f3145e29dc44b88af1156231c48090151bc332941bb88270be63afc2798807125e0b246f090a088ff32941bb8813104e3aac408847ea2fb4014a164eab994a0ddc0bc86e9104e33b44098eab22fa40e440382c918ba3afc2798c4904c215b44578901112e231c176892f24e90a1e1bb82c906c64f6c1439004a2fb0ddc41385e31d7e1cdc40f832d168e444c39c8b41236227548b6cb3b21f716d459b50a18e3225a2755c6551d55235e2d78b788dd333b41bb82c9194a235c37482ed017e204c40888270bc6161423f507796e21ce45b546e990d20c9441386e90c9e0f8c15b916c8dd321a42f190ee82bb0574291869282f3329475f87370dd21954755928d02f232941bb88271d7e13cc3db880719da0b24196896918ba40e485091bb20d505e66528377104e178c46b8865102624bc1649077167a15842e78b3b06c6192c64883b31cce1a44840854702f243ea83bcca506ee209c75f84f311ae19a44098655100e24bc67682c920ee45f41968d4d18ba0bb481c82610aee26644558a771bc141de6528377104e178c46b88650ada41dc3258c910d2204042c2507791ae19a4409865520ee32941bb88271d7e13cc403892f19da0b241968d4d18ba40e413089991156158453d8de0a0ef2e542b08b84a0df2dac2f68b8ca0db1a645be4c0b8f3a193c3cd906f0031271654b8a4f18151ba646b88130caa201c4978ced194a0ddc16486e91022081c5c88a8f148e2eac4e2882b189217c42f981cd11563784b5587112506461a374c8d70caa33b41bb86e9039238ec40889c590ca06a45e0832916260f844f346e991ae21944e283e507c6006432786e90a8e107434a49c591ae21948369215281221543cd89c520df1afc43281a1263d41b646b864b0c9e4ea42a7865510225122785c71d23c52f8e19f83e1242a21543cd934091af235c6314a658b7a2d4a46bc8130caa32941bb88271e16235c532881f08be3afc39b8c6b20da0c94194832d161a2cfc1f08f75228e27545f1506d86ee32946358a3b104e17cc2b68ebf09e6201c4978ced0592312417682611ec722bc4558901118a49d26f0c5cf1f2606c49ed4c6390264a1246bc6a318c5195632a88d718c7329475f8c0f9022081a38cc2612516442232ac65511ae1c646528377103e2ecc75f950b0e72312c5e54a138caa1c64652837714262e645148b7694271954652881f10c2284a32ac7190ca9235e6768ca50e42200c1928de11d7d1c6638c90e7181e235c6768ca5168e3afc39c8737168241b41928eca981f312c38cc8d7181e1c648fe8b3e8e33303c6528ebf0e6e3d8c38c8f7b181e3d8c1bb8ced05920bc401586a3194a209c75f84f31dce31ac3db88d7100e24bc8359033078e318c40b952d1689318e59e8c6316153d8e652837718d6303c46b8f6323fa2cf280ad27505e13d8e6528ebf102e081a607cca506ee303c35187df26462e8463596ec9dbf01e40954c0f994a0ddc41385e31d7e1cdc6078ced05923b7c80a8b9a9dbf3b7c40f883b0e425b5276fcca506ee31ac9818b8c981f303c6528edf06ee207c7b14edf9dbe303ca6a83590e2a539276fcc0f11ae41da607c8d7194a207c60791131bad303e65290e7103e284e22f8dd691af55646528d25125e0eec26a813d182a13cca1682c92066201c676837711ae00ac05388af1156229c48088c511a6032476f8577025601e40de896891af0bc401681b1043222bc60b952a900f33b465283770592235c55b8a1315ae51fc5578c0f182a349440387370bc62b4c60b8ac7202b161405f901505e1303e56f935510c241bc5614807a8fe2abc46b8ab714262b5c04b8ced194a0ddc40f82c91076)) (q (ReplayFast.packedGroup 6 0x160a610c04f00e20144037804d00da559a344c5bb0d11279e04c809b0eee1e343e48ad293bf24ac56149bf90222b7a27bc74b20a211263c688170e6a13dc2248fae925716e48bb8ab69253441456d48b181fa4a423ffc49d0dd616846e785a48efb16bc344c0db156d1a1e3759291063d199653f916314f518763b482ac8bdf021c2c2447f83421a1cb3c932c88ef11dc2f985f1115d11de4138823070a1d0c4574401857a01aa1b3c06b241a336a129cb77023a48745e7411d911a2a841ad84010e2a047423b825306ce2f2a23bc86d0ffd094e5e88bb30e72100438a825316c6047465191d9169a2bfc3328c1488030d9c5e58c9917662d8c5de86f304a653545bb811d10da3092129c317023a326443d8b4d10da2f44848836717962d8c37687210e2a2ecc0a68bbd0e722e24b56825315fe10044fc8e2f199a036c0e48a3488030d9c5e58bc521f2206459a43679896047212cc9a913e61abc41281c906de4c72129c6990906047452b8a9f10da21ec5e88b4d05be30541c089b313f20aa46828e2f0d12254435682c7059a113c6ac411dacc217bc5de8bc5102e094c5e58ba706ce5b643958b630a761c845d9869918562f4439c86ed14ae2a7c56f8b991a122564a0389a7135a11dc4f9877d0ef6115422789cd1296359408e83fd29cd047612c92a7055a240c4b188b309a2047431585d686cf2e9c5bb888d211902861ad80db229e47a405089de84a721ac8fe94e684471c34442840081571db43b0941e80e711fc32a8061179e0b6403980ab0446506c6fc40ab80e611fc03080ab005a201c4978ca506ee0b245d38c6b1d7e209c13084f3112e1c6446c896906ce22c400581b12819088e23f828700c22f2c16180730caa2f3c0558807125e0b2416c887d0c3a0c949b08edf038a0ecc12b942d09aa35fc0d882531732049c11147478c2630ea30ec47f050e01845e5874717661c741bb80ab039233b416482ed017e21f4161861c8e8f11fc03083770156072432a8287179633b416482ed0e8e029c05f887d058601cc40381cd0396088c30ec1a906aa5bdc12b82270c3a02023a3c377059211fc1438061179624bc1b186a987665bda111ca9f005a33943768d7f0e3a1ca43888b9917662d8c5de88871f123584610413da612016c8df407388fe0a1c0308bcb0caa2f3c4978ced194a0ddc16482d9104e42a409e9039174e0d8ca0d936107663b7a030cca500c20ec4354406180e632941bb8655001e209c75f8737015624bc67682c906ba1aa42fc813d207217cc1b193db064a2fac1968b3d076606c459c8a6f167e3dd459d806104464eda354cca5001e3afc1bb882709e602ac130802d100e24bc16488970e3223644b4836707960eec53789291162002cb174367994a0ddc41380ab125e50b426a81b106cd01ce6528655001e3afc1bb882709e602ac130802d050e201c49782c916920eeca1684d5036204f445789bf00e625a41b3c5cf116101ce1308746801f003c055892f194a0ddc413807306ce50b40d88ca51d7e0ddc41384f30156098401688071156195454b82c90e323784458896886cf02ac0168ca51d7e0ddc41384f304c2201c0078073112e24ac46383fd19da0b241e3871906660bb44b48577297501ce32a8287178e24bc6768377103e0b2416c835d026a17e409e903917460d8c192887d03520ecca0b400f87fa02ac0e48655125e33b465283770592209c00780730bf217cc09e903906c60c941d982c302323aac5c58d7f1eea2b345f24073994a3afc1bb882709e602ac130802d100e24bc1648897115e236448086a90e3225a403989291162002c0d8836106ce0f2c09548b18156329475f826106ee209c2798807005a22bc480889711b224bc1649011016604ac03c816b22f901ce0028073000e2a0c63596448d5302ac0168ca51d7e0ddc41384f304c2201c44b88d9114e003c49782c90cd221f40d4871912d2279c1d9942d09aa06c405985cf133204ac0398fa0801f329475f8377104e13cc055802d050e201c67682c905b22a4c4948b93001e2e84354856d076237e438c82e712d24f8488593328d530a1c5d08b9315260b646528ebf06ee209c27980ab04c21cdc0168807125e33b41648b711332051c09e93e127b64b040d88061175a088e9c790ea80c30984016892f0d5240444b489010aca158c44a400f850e2a4c4948b93194a3afc1bb882709e602ac130802d100e0b240308ee711561c644b4800f0d464c0a007c8eb04c20744005800f044622c26fcc2c9100e02ac0168ca506ee209c75f84f30e3225a413088af120219a44978ced05da15dc4cc89290b9e001c80849298156329475f826106ee209c279802d100e37848ca425783525a5405cc5471df61fa477e805b236d02ae67682c906ee0bc40158287100e329475f882709e6051c05586a320d633b4164837705e23294413857d017104661948f62817333b4164837705e224bc6528ebf04ae0d9c0538119206605ac1d980ab104e051c39b80b9017e38ec40f89291a9a0ca406488c111a604ac2e38c6b1bf23d8e58696f7160537e66fc8b3908be3b7e1618eab90fa59ca6fcc71d0d7e1af40eb846927ae02f2494cced05920ddc178892f194a3afc12b8367014e40cc41381471c7611fc32a8bcf078e0eec06488c312520cca055cced05920ddc1788ca5104e) (ReplayFast.packedGroup 6 0x31b43218aa72a3239ec4f189e118ea092c56392bf10621ddc1078adb1546201c555881510322b7c420883f07662fc4312823903ae0a72125ce7b18da1b8c1258ab30dfe27a44e88c6d00e201bc0368051009a013c4f395669cf7092c559857100e201bc0368051009a013c73d95650dfe1fe273dcc6d133e2aec3e38ac327be127c6ac8d0906aa092c55985710ff21c0456996f7058621f4b6d95eb1fa935661258f6315653426557899f0f8e2b0c1258ab31ec62aec3218aa71a12190c55385710132025c20589471286363c63a8d5901c23ffc0ef8aa29ab332442d18c9d15bd31b61258ab300e201bc0368051009a013c55886f918da3ff4636824b156616ec55b806d00de013c038804d00a22ac44cf8abb0f8e2b0c0d48d590c9632447038f67242a03d42a380189ab30d540d48643154e15c456f8d5915a60b0cb4a8c6f190a490c92c8adb15562a8c6e280731fc131be307911a98db092c559806d00de013c038804d00a22ac437c899f15761f1c5618643154e15c404c809b17e22b4c6368aaf0352381c6378ade9c0f21a46bb4c6d8c8634245534bf187665bdc6848aae957f190c55385710132025c1e0840a933f092caaf47c7849616f4559424b80e201bc0368051009a013c12595668f3f16bc9518ab6849739ec5698eab0eee31b4563824b1596026404d879f15be313c55d8bf1102e1cdc55f899f0f8d31b62b886fb17ea31b48704bf19c0e2fc2755c24b15961c5c3714e7b809e01c4028806f009a01b41258acb0e2e44acab34de181c233726e7c19f0d2d334e394854f1c92193c00e930905861e6c00c81a12d3a016c349424b8496334c3948ca3158637841258aaf19462b0c6e78adf0c862a9c2b88099012e27b4451840b076a369a6f0c5710b721fe455b86f124062b1a6e7c643154e15c41e09489128631d46fe8a5a9947334c3948aaf0a9e373c2b88ca3128e25144a18d8f19b2329463a87f91bc22b7c4328e49102a193c5558c070d1937863788ac70c862a9c1e08841159e1b343a591b92c8d328e3218aa70ae2026404b840b1cf6328a684c3b51945334e6848adb15a61bd45578643154e334c1da8de09a132b4c37a8aaf0c862a9c80a8cd319473424555424b8ae2026404d824b1556277c56986f517f627a44e887c90ef2328a63dd20d1ff1277e1618eaa8497308456d901515a61ca463d89e3049601cc43e89df154531ee6108adb202a2b4c39485710ff23b7c3788ac3158e00749c6930884970b0c3218aa700e201bc0368051009a013c4f189e119ca01cc63a8aa3069231ec113956503921bc462187370496478c3bb878f18322b7a80ac5710132026c37a8bfb13c627a403989d115461f2c39b8739197e2b1a17ac1e305e93ff66698aae9ec716ec55b4efd80960d540d48e9b1bca061c0c28fd5057a38723a6d3090e9a1d8c6424cd38c862a9c2b88cd29dbf0b0c2de8ab31d570d548bf4d598ae2026404d8d589bdf03847ff4cd38842334ca444c6f8ef231ba6acc7790dea31be6378bfa9a6f036493b492b86aa4442321c643155e24ac55185711a6e27b445194f31ab20dc46f08ada9a6f0d0c2b887f90dda34dcb368aca9a6f1bb47558abb0b6a2acc02585af156e37bc3218aaf12562a8c378922b158e34dc5694eab9bde190c557857101ee17347c586250c96192456f8019256a0ecc86094889bdf190c56185bd0b662acca428aba8d1306a419e87231d36012c77a950901e650bc035815902b659ec00c85431d6e4ed2321c6891576190c6f785af0b6a2b0c55b8ab319721c8ca8492768d131a246f78ac28d1301b4037804f00e201340288643067a2a545588eab0c8615c41d983e1038a2b7c63c8ad30e3a0b0c43e8efb0e962b3a321c04f00a201b40378071009a559419e8def1586190c76f8ad31d562aec2d785b5156e2acc3448adb0c223d8a755c31d063636dc07e81fb21c64dca321c04f00a201b40378071009a55946f78ac312562a8c2b883b307aa0f840e28aab15be3aac55886f10d3231e456991170a8e3c9c97486490c862aec2b08abe9d57013c028806d00de01c4026956525362b4c3448dce9bdf16cc55d8cdf81ee488c2d28f8b0a520712344c5710132026c3448bf50e72421a570c3372a3924ae4958abb0b6616bc56181df156d24ae19b8c55158624ac2de8ae08ae30c942b88ac319be2abc1958aa70b6616f455d8ae195c22aca66fc57115860c946f78aa306522a9c2d985bd0b722aec5598ab701ee337c5fe804b091e4fc26f7c57113bd141e2f185071bde300252ec71d1a191df643483e114ba02ea344c6fb0dea555a0efc0db03bd15c61928571155e0cac1968aa71546315455d85af0efa2adc0efcded03be49b22b8c3250ae22aec7558ab30b762adc9568aa706522a8c34491e90f62183cb3b4eab9d562a9c19480ed15453aae2b88abb009643422b8c3250b1a16bc2da8ab7156603b402581a91d362a8c08b832901b22a9c0798eab1dfa3d8c90685710a8659f27b1c04b1d3606a408b80d91d56160a77eceab016e07dc77e806b1d4e152418084cd0e2e2a4277ec2bd23513aae235846100d602dc71dc2bd03ee46a26fcc6252641369e40a8aaa82a73e2c6d3817d02a537864078aaa9b9f2b6c610c80b184135fe4088a88937f1de44df4d59870253ca684c3c11947205456f4c2588c2))) (q (q (ReplayFast.packedGroup 6 0x1d652a8a62802b01d454b86f1150e1bd454980150e962a3a00ac0750de22a1c37c8a73002a16bc53b900108de07842d98a830013298493b4007a0020784735400580ea2a3c0028a970dea1be43788a9314e62a1c3a58e0521e90016020872514fe158401e86330b3a349c503897f129a329403b8009000e0014506866515062294549886b153617a42e985d511b63abc41387450e8604ec80d48db8e4a29fc2b0803d008218cc2ce8d27140e199454188a5152621ac54d897f129a329450688da8ccb01043928a7f0ac200f4319859d1a4e281c2c686650ef2312c54940758e4a29fc2b0803f007a010403a8a97106216744c189b71a0a2a8454348db809a17a475788270ba6175413184e7027641aa418c6330c4e04744308a82900f3734aed47c7802a1ff23cfc3e32c9101d63928a7f0ac200542c6803d0082587c53b85b50b6629cc541879f136626e44db8ce511b627a42ce8633153e1f1c543869900ea48cc2268c7d153632943fc8325104a25a41b782db229e298a03ac07510122a6a03ac737150e1ce403a8a930f1e153c43287e08f8f0054901479f802a00fc0208d0524062a1a395c80d15351c9640b8a8e8bc30cb453140158d8e00fc02086ed002a2a5c3cf8a870d3234144d98ce50e562a4c3928a730b5a29dc4038a7f1b3617843e34807802a2a5c3958a930e4a29cc020803f0dda1e7c5438d051372236c01e85610b621674541863310c20472395c041007e1bb43cf8a871a0a26e446d8015152e00f439547c78b622a0a3cfc0150e422a5a395c72b0f3e2a0c4308a9f08762a6c4068a7f0ac218cc2ce479f8b6229ca00ac6ed0b1a1b1c01f803d00821fd400a8a7f0ac21e7c53185b50b5e16cc5398a7715061f1c5438d05137226dc46d89e90b3a18943198a9f0e522a4c9158a6f035221a41aa8efd1faa0af469447c78b6a1c8c539479f8b5e16cc53b86df83be2a0a360c6c114f616bc9518a768d831c2424b8cfb0986148ca3a46438e1e25ea0bcc179128a278c3fc94ab0dda0a9c3f44571a5020cdc568424b8e52478a107c19d1c4a57a204cce8b170d025e4b384d080e3109c116822f03f24892037c06f2226305c837406fab2a208a036c6c1088a30e2028c6592589013e08e8e1119a23112026c24b1576025c56b804d15be218444690691585013652d809715ae0d6c0268bf915a501366108adb00da01bc0278071009a01441078ab1012e2b5c21d8099158e1bdc7878ab28137215c64c409984962aec036806f009e01c40268051041e2ac404c809b13a5092e04b8ad706b6092c04b8ad7013201c4037806d00a2013402785711586190c4018c2b1a2e1bb4390872715b65304559956515a620ec39c93551aca3a1475746438ae22b0c55b86430b6e2aca321c0971a2e2b5a2b8c571012e2b5c036806f009e01c40268051041e2ac4430886d10ee2b7c56d8ad31d9610ecab24571812e200456b424b812e2b5c1ab824b1c5a2b7a125c24b15b6025c56b83570ae247f45694571812e2b5c036806f009e01c40268051041e3ed4558424b812e4c0456b4239864e45a2107c09715ae3be404b835b15ad025e027805100da01bc038804d012e559411c86ff15661bc4565820f158616cc55d84970dda4f7a107c04f00a201b40378071009a025cab282390df62b4c3788acb0dfe2acc376820f04962abc00e86df1ded092e3cf8adb009e0144036806f00e2013404b956504721bfc55986fb15a6153c3768643154e15c404c824b0f8e2b7c43288150fc22aac39b92128f8f013c028806d00de01c402680972aca08e43788acb0dfe2acc10781e90c862a9c2b88abf0782251c4a18d8f18ea0c446a380e10c4a165466e8aba8f3f203c027805100da01bc038804d012e559411c86fb15a621c437f8ab30e9a2abc10781e90c862a9c2b88aab1012393c56f8d8f128e2afa125c04f00a201b40378071009a025cab282390df62b4c3788acb0f1a559a11cc04f00a201b40378071009a559c2b887f913c2307410781e90c862a9c40c88111556020c56f40978ae201c4037806d00a20134027809715a608e455886f5159e2fec4f489d1137e438211cc239012e2b4c10781e90c862a9c2b881fd03f258f455182c70f3e2acc38087f913c2307418780e10b7a16d45618abb21c6168a11cc09715a6092c3808ab304722b2c3cfcd5b0f3e2aea125c737012e2b4c2b880990136421c3fc42398e6e025c56985710132026c37a908717f5025e038806f00da0144026804f204a201c557824b0e3a083c0f48643154e15c404c80970f8e2b7c11c83b30816251c6c78e4f1b4d1f1e4038aaf0e3a1f1cb23423990ca5a5c05d879504720822403c24b0e3a083c321887d10622b7c40391e32d2e1e5410481c1181520c6125871d1062201e4038ab70156092a4cfc9e313c2329463a88251a5e2102494c7cf0d2d20c643e82c3041e07a43218aa70ae2478c77d87eb0eee2b143ea8aab059e4caa403c24b0e3a083c321807100de01b4028804d009e16bc55d85bb15663bdc24b8ab1053a328a3e3c20f03d2190c5538abf07824efc4a3429d8586007415080ee84972b0c38e85b9156e16f49018ab28473070435f420f8ae20264038806f00da0144026809b009e31b410786ed0e221c2c569956517ea27a456789d1101624a2107c99f1ab22aec3e38ac31a12) (ReplayFast.packedGroup 6 0x2a7c01e93df008a22742d1403d8bc2299c1e0803f152e0cac52a8d8f140e307453d85b322e200f43958a7e82f32294549803f152e1784533832b000a2a2c3ca88db03fa24840288a7314f616cc5418809102a219405d854f153629ac1d98178924300fc54b8005151616d40288a7a91b70014545871122562a3a452c03f152e1784533832b14aa24944f68041000a2a2c5fa8421150e1c049518a72906300fc7fd45e1800a2a2c2f087c78686330a2f0c5e114e600fc54b80f70e4b16d453d45e1800a2a2c0ff87170bc212541a18ad1282517860028a8b0e2e2fda259c33d1529010653b803f152e12cc02044bb8e2207fc8da820d2556441a259c005151629dc01f8a9700ee587a188c64b18250ace01f85bd152d0a4e01f8a97000a2a2c38b89d2847301443d491c880ef1c5c00740418b7629ca01ec04d078229ec487894313e600f45068cc11a4a30541638327070208e4319814323e613cc176857d133100fe00296611515003e24b93de800b00140078c2700821a6401f8a8680830104a3989bb124a001403b8325068a295203bc005001e2002020ca63001e352c002403f800a003c74b403b867e0f847ba4005952e00144184015835235da002c03f007a0014533801515261f1c45289bb06520cac4928a6314de38c40768a6b14e651042dd8a76802b00145338015150600ec194832b14c6279c537403b807e01047308a870b7216f453b900714e500560028a67001e1b1c01f803d002a00ec37686f90de229cc543804b00ee0a4c1888d8f140e2a3c3a58db10fc10a4e1d983c12dee29ba03bca67064a0ca4b428a628077003c01f803d007624844f48e3114d61fe419283290656298c537838d056500ee007803f008226dc68286d9151e2a1c3bb874b0e3a1f8200ac005001e00fc01d80410a6215342a78a730df201dc4b089b7002a12cc68285bb089a2a3c5438a771f7e483203bca67007e00f449089e91c6229ac21087f914de0ca40d492431a62298a00ac6f9007601044b084b30b7611342c18a76800b001453d801500ee0a4c54185b914ee2ff4237848f249653ba149c077000a29ec07b889f29ea001453d801500ee12ec2f0902b0525178637686f52bea2a4a149c00f1f022a3c3bb87791526153c38d914c80ef001453d86c714e61be42de85bb150629dc7c58bfd0b9a1924691829317de160c53185e30c222a6c654837700ed00560028a7b007e0104543801514e616f45418f8b0b9a19241498e60802b001453d8015064a3e2c5fe84931eea06242f044bb864a001453d80f7001e227c149819f0c9a045434a84bb0b4d0a4e0028a7b01ee003c00c85e1075a455495c82932ce517860e2808114de354c2f04015808200fc730400f800a29ec01f803d002a2a5c0078a630e4a2a9c5518a87155621a454f87790f8e236c4dd89b7064a24945048841107e0ecc3128ea114d638c45338c9524f236dc07e937295572a0c392800f14c600544f38a9695471c940078a63002a2a5c5518aa70e4a21d44348a9b08762a7a553c725001e298c00a8a97152621f4551ca8313cf16e48bb8a7693a716f453949bf8b7a2a0a1cdc34905ea1c740f1839b18751c963928f9f15351c96537800f14c6005454b800514f600fc02089d314ee26fc73083250656299c62a8724937f207c537800f14c6005454b800514f626fc4e98a77002a2a5c5378aa31026279c53f85ed19520dcc40a8a6a9547003c5318a87002a207c4408d35151d296e19b8c5493cf005454b86f51526219439249d3802a207c0078a63000a29ec4e98015152e010401f8e61150e003c70f8a6293a729bc54b89bf864a0cac5338c55075a3e2c42688829373078c61f400f801e20c654f8811151d1c962dc8a82801f005454b872514de003c194883114cd260e39192028f8f00fc02087c69063001466f8a7a8f8f1bd4971400f8e4a29bc46d8a9310fa21cc5418a9b0f8e278c007807780ee29aa3e3c041007e005454b8e61150e1fe42dc85bd0dda29dc9018a728e4b20ec00a8a97065a1c9454187c711b62a4c4388831151d236e00a8a97114b00fc02086f50ef240d45fd4831802a2a5c19683fd1536220441889e300e620645354831808200fc00a8a971cc22a1c3a5800514f61fe437686f920a21afc53981d70a9e118c93280df0b9a227c00c47c78e4a2a0c020803f002a2a5c1968e61150e299c52a891d124a33b44f6842124562a3c3768a930e9621c435f8a9b03922ab2392c3fd107600543348f9f110500560028a7b007e2a845438725153e1f1c4188a930876340c54d89bb10de21b44928a6f1506384c5338c2b068a29dc68b801490631f1c3928aa1150e21ac43c887714de2a7c01f8041106234144dd89251c265b8453348318de6223453947c78e4a2a84543803f0082298c3e38a9310f221dc5378a83151e20c468286f319a229ca418ca9f0d8e00fc01e89bb136e2494504881914d635bc7188a7f14ce517c68f47c78e4a2a7c5508a87007e10ec3bc8d03153626dc437880f141229bc6fb8a6a8e4b2a84543803f0082204c42b886110be29fc54d8a8315261bbc4ac89f91b163412332c5290856128a03bc819151d00562db8a72800b00f4020872514fe15840028a9f002a20c4430859d150625fc652807710ae218c54d8a6f0bd216c46928a7319a2298a03bc7c70029)) (q (ReplayFast.packedGroup 6 0x312c5c98861023a0d6c5508b8d172e10ec77c8b8e9f43482c4204f9f9d822aba7c9d28502393dce41d8f0c9ec716ec5a94f53916e23cc0f84f47833e389408744f78e0a13da79ad38308e24dfa790cadd114d3c6e642968e8047023c04684a3004608220f2c33b03ca47826eec1891bb93bce1a993d487470e8c6a540078e463fe4b338767000d20de06d8e6b106e3bca77dc069245d3bce1a792c69dbf1284ab74ec7893a3d4a762d1f318193aae3bb96209d1707e4b444e85a7ca043a73dc71d12e70cdc90f45dd8bba4cea1f6c3ed12e531de63b8c189c1703847b44dcd8b2e441c6ff8018953f528c57f418f831e2a7a6d8c80f1649369e3bc89e913c2274463a87690f89366e5748ebf163d35b62d0849f2431357e5448bc09ab30cdc2dc85af173e31545c04d2d81220cf40e28d2c9a6305244cc4d2fa6fa2f0268fc2071045346e5e78bb318e22ef24ebc0f72b9e275a684c86707c22152681c89d117517ae5d18b85261a189c4098b948bb7176c2eb8a6f0bd622aa67dc88f116d33ce1bf95b499773b1c5b64ca3a0da2dfa64ac72118892b1e4c989f9140e17542e98a79158d31b61938a831b1e2a8a632d53b117d30f645988a6987306342054c2794662e1c1628aec98431a6453648a1854e490c2174477acea18cc88e8b9281332eec04c937127762284af7404d809a11da4e2c04d13891c660268718981b01348354c0b809a3c6a002c005009a5bf2604c04d25e52fe6002804d23352fde002804d23112fc6002804d2a452b7e026800525d92b7602680052b9524fe002804d127d22d6026800511692b6e002804d25612b5e02680051de50256026809488a301340028450828b01340a24ad3800a013485644d9800a013426c4acf809a00146b6405d809a001402e4acb800a01348ad42c5800a01341624429800a01342144ac7809a33ca561c005009a3fa255fc04d28012aee0269466956f01349784ab3800a357a051c00501452abe0268ec495570134a704aa7809a0014a6c4aa3800a0134a884a9f800a013461e4a9b800a4b4254bc04d000a4d72019c04d000a00ca49bc04d126d05a60268168952b00140269490917b013400288bc95270014026946a951f01340029478943b013450e4a8b809a001468d4a87800a013479a4a83809a001481b4a7f800a459a53dc04d18c925d6026800512e9046e0268005023529de026923c94e7013491d4513800a01342894a6f800a3e4a535c04d23ad299e00291c2947b001451e43a5809a0e924d8c04d1361298e0028fe494ab00147d04a0d800a3faa4f3c005009a40ba4e9c04d000a3d1a4ccc04d1331064e0028192937f00140268f20912b001444a4011800a0042448c0051121222e002888a937700140268f72911f00144474889800a22224b0c005009a302245bc005009a22da459c04d000a22ca44cc005009a2262456c005009a22b203fc005009a01fa44bc04d112d22be02688ae80b3013402c48ab809a22aa454c04d1151229e02688a6910f00144434925809a3032490cd8d25fd236e296866689f31cd427c953c914b1c3c564489da7fe2cc226dc4db063520c69fb8bbc8e572f3c5988bb9175e2c5c34c8f1e8e4b3c0c56e46c1960e2c849bc8a78807b06a401e91be8bc30f1c63c44bb90ce5a4a1ccc19d01ea0442159d3e5022102b60268005125e0b3c60c8a79078e3da48bc91990a323c8403f80ad1202010a149c81926f505e62f68dde827b08cc03ac36106d204ec80b40418312199a01fc8691c1500f62a792e926de5c6a002c075064a0acc01e8a6f007e2a5c0028a8b008229ec2d98a83035204f4531832914ce1c5c77a81ff15a2041209ec2b3007a03b4537404180ea00f4537804102f22a0c395917714c501d6159803d14de01040028a8b0526278460e813d14f645dc7c78074827b04f44188a82827b0acc01e8a6f007e2a5c09e8a9307322a1c37d889d01da298a1ccc5e105650a4e159803f152e01040028a8b073205e4541813d15261bec1498a86827b0acc01e8a6f000a2a2c161887d0a9e007488381a1027a3f1434a4399807e1fe454b42b3807a29bc0208399056648d453142b385662a4c0208005151600fc54b8a730d82227437f8a87155200f453782c31f3e2a6c1aa84bb14aa24740398a6b24865a544df46c185662a4c01e8a6f000a2a2c01f8a9706524a6c53342b394e61b04531803f152e0acc5418701113a1cac392489d807e2a5c7cf8a9b007a29bc002889d15151b061cc803d14de48d4020439994e600fc54b872514e61b044528a6311b629cc3608399064a01041598a83114a298c3d8803d14de183c06d9676873300fc54b8f9f15360acc54188a514c6236c2f18ddf07322a1a46dd1e900810e6602087b1007a29bc93b8399265d229601f8a971f3e2a6c1598a830e0200f4537800515161cac44ec7f913c627840398c1d14d6009c52a472b807a29bc01f8a9706524ab453346c1952629cc01f8a970e4a29cc1598a832e521b0236fc6492b151b060028a8b14e60acc541803d14de1c448c345e1808200149518a8a82f300fc54b8005151616cc0bc429388de1b0201ec041007a298c36f804101b60d3c0028a8b052620c453d807727be2fbc8f48cbb2e0905e653d85bd00ee29ca01ec03f152e1784533832b000a2a2c52a8d8f140e2294549871102f2) (ReplayFast.packedGroup 6 0x5fc9188e6b00d62e2c994846b09fe158426686ed0e461ca438b8b9b17422e7434c8ddf0e72208c6e089f905ba53420bfc17f17ca1fd45e9815708b628e402385b3057a06ac1338b9d2c1a1554391970317362e2c77d85610eca1b5c5864765873e011c2d98b8b0ac21a645d082bd0fea116c51c87651eae3c543bc8645101e2c9a3b2c85d2b311b5e5ce8699058e0ca48c7455580965674048854101dd099e15e806900961c5cb418acd20ae099c0e9827508c2083c00c8495099614742918735173d06ae0bf8be500961ca40d5901b021906ae02385b302fe2f94394804b0eca09d44ef82bd03563fd477d41ab9012202c43996972e2505fe5f287f517a6055c025845b1472011c2d98b3f065a457405f85810aaa1b5c08a81ab02f605fc42c87290eca44dc0f0826703a609cc5cd836d29de51b4593849106e22e7437888fe90b301a43fa90570dda1c8c38b97030ff22e6c5ce8b8b13c61a642b08969212651b236bc7f517ca012c5e9815722ba16042aa8069017e116c51c80470b662cfc19685e30dae1d9482b86ed0e461c5cb8187f917362e745c58efb13c61a642b0885912d11d9639482bf045d1b5e07087f508b628e419680470b662f940e481e117361b5c994876505de2166407946c8ecb20345c58561121e33b44be89e317ea2e843948809226e3c5495946d7865a34522aac7f508b628e402385b3167e0cb42f18bd317ca39ac035932909fe0e0465486ed0999055e06c81571de9116e3fa8bd305d22f92224cb9f10322c9a023c7f517a62f9422d804714720ba68f480ed01af012c1a780d719d505de457890a808f1554584832913062df422482e917062fd44f18ce50df6113402580470b0a05dc5bf8ca324661ac436b8739039207a45c38e6b10b20d547364449817e011a174c729089a2c24194898316fa11245bf8ca30de21fe44f18ce50d620724023858505d2178c36b81e92bf20afc7358ca9170d1b5e19486f10ff2278460e89e9136e0b1c36b8c7106163654771851702de420c46788b6889316140bbc5e308c211ac584832913062df4224806b1cd6055c5c38ef52bfa0d540708ddf167638ac5c18b8902ee4aa2224c71700962c244c18b7d00ca1d94136835510b22e0c15f822904ea099c2248b8090b32cec584832917ea2e044f089ed183a228c42c95fd01c235744a74859967606346a8894e8ecb1184163832913062df40f481f902ee2e0c5fa8b8113c230745ea417783fa07e438b804b20360064712810f02ee02f2023c46108d611345bd8b09058e0ca44c18b7d1ff63d045bf804717061bec5fa8feb11fe2e044f189e100d633946768c1d1bce07243b2858110b207a40fc8bd59b2a038492b820f167620448b78b8890b3012c115835516760dc44a747658b0a202c0678b8703f20ddc11d8b22808f2c247a08b7f16f60b1c19489831ff6012c230846b1fd601ac3b28585008e033a3b2c46b16120b1c1948feb00d60afc7a08b7f16f6260c7fd8461202a1d949d58b79202e2cec5ea82ed121e31d46fe8b8910b232d25eac37117a9406e24a9600a02f04342a291c6a02b178c1638b871df654bc1bb92469fd703642c285e30c36055c5c38ef52a5e0e0480a4f4196f60b1c19489831ff611ac5be86f11e823fac03580d90b0a186c0ab8b871dea56f480ac35516753d06194898316fa1bc42268b830ff22e044f18ce524661ce47a04ffb96fa0ca43fa87290e2e5c0c5c18b7f16f240545fd4f4190162e1a2aacb0913062df42c380bf0096160c5308f41226e133444d84ff00d615547f586f116fe124402394ee9fd70afc0258329058e1fe447f89e313c233b460e82ef03922b341148b3b03d20e047098b8710122e227a0c7290dda2dec584832913062df43fa8b830ff2278c4f08ca518ea5c0c5bc8959170e5c0c38b8f4082ff05dc0bf81149e8320244058b891e2a512a71dc81917012f564078b22929f2064591445b9c761fd45e9858717ca3fec3918b7d16f61ca45c1871719462dfc3768feb16f21fd45e98a3309522f5406d8a39202e0ff47a08b87228e1ce44ac94071bbe26b44fc89fb039a072c16e88bf13a22a7453785670ad2241c44482ad129e116a80bcb7d16f62e0c5bc8b3b245640564f18ca512b23d0a049c1f703a6024c0e34e3b97ca40543fa804b06862f4c235846100d638ec06781f703a6509c1124e3b8686044c8ae8e3b27ad3fee80a87f517a62f947fd8ffca02b1fd45f28bd301b256c47f24ffd80960d0c2a0801903f609b4035846b099a13fc2c14ffb8fea2f94025834317a64be40799653255604540898b7f240607a40fb819d01b62df40678b3b14721184196919109913fae3fa8be500960d0c5e994f92e063fec2a08feb00322ffe0798bfe8a83012c1a1854100d6226c230826d03ee4f5c9f8426d845609b4116454188d615042664ffb83f608b414a831a9fd71fd45f2970317a653e402583431fd60064aad81aa9fd72f943fa83430096204c5c48bd329f228cc40d80f3033a2c8c0898b3b19d620341dd80bf147252a45c3832d08513fa63788b7c9fcb0d0c77a4c038e52300a7e2c5b917153ed64048b969f47202c5cb4f938efe2582436cc992ab23e8c5b38f93172e21b46158b8b16f20d6c2d895a89f273e4cb308b8e9f272e4c5508b8d08763e4a7d1cfb5171622347d14fb58cbe)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4452487390dfa115c4368e8d23da17b44fc8e2f12f22772607ca0f10ee080c430811d0e26223440f85ad2b423112524cceb141f21dc03783531492080c037835310c21c4c40f8a0f1df259d2509c0a50619283e43685ed04062184389811d0c66304440c915e92732814a1e4877911a01bc389820310c2047473e814d29aa21b42f6956d10ee18cc48c89392da527be5029572927322342d6841690ef080c446806f1cfa1c4c10c814d0406218408e888d29aa21b4ab685ed16fe1de40838e3b2da5217e0cf80f30229212600c85470c924ba23fec02127c901be0378aa1111a207c1018861023a3ce443b814d2b4231142d694bc80df080c873820318961ff4550888d103e15b41018861023a08640a68849103601bc4f9835b18ea3be423b93d2909322341018aa10ffa053440f856d10c20474b698a1306b6281477c8a8129aa11da3fec2030e262234574814d2af11c4e625820284470b1c1e094d68407088c40882028dc702fc70c420392723344101462b805e00ac2bf441790322d6a1c5c18d0221080e550862b04060e2c1118fe3082e205472144178446204c436855b082e17d445f89f9102a5b4c1bb8c0f105518ae101838b0446204c436841715c62bd450d943315e618ac57c885f19c254fa315c55b0bea256439c86ef280e27e44fd8dc1135a06cc6c589d1153a0b4c22984590022222c285896712c218ac26890f68407088c101871319363cac73c841713de088a101c2230ada30bc02887150f521ff437196d11092080c6d749ef902241ea49ccdfd16b50e2e1c58a5f0ada24e23d3c7a70f52006494491aa8b530fb424f971d0b510e2e1c5856d24a630ba1c5c22301ee0d1c79c888d17fa19947c542238716088c9bb8223103e5b824a5c51313e524e65078c2e8e1b18a463a894b108627bc52085d502d624fa1c5c223082e0e2c49c870d203216dca3749398ada0e2c982881f2b1e41fc111470d903e59ba1c5c223082e207c1a28d17023a297c55096ce84472a84446841704461c344368d9f2a6e105c08e86290ab60ff42fa8dbd140e2814652894d1046209c2e985d509ce04ec13195410b6e28ac5ac88af0d3224e445f8f1f058e0e2a6dec11d082e18a441f91fd299e1de4aa14d9f9b3e088a608ca891b7a347a386c2231b3e5352111c88d082e04742fa8c111bf621b440d870d1e12329467e8dfd10363c24b6994d5023a207c5828b3716a20b3c7f0832704462ba26fec5b7082d04ae09588d512c137ee608811d0b6e2c146fe8b36982317d45028ca50e1a3044436470d904e535440d940b0e1a4bd2608c5f5023a18a42db8b3712325b4c2fa8a05194a201640c8d1e85eb0bd46fd846d24b1152e4318804882f22342a591fd0a962e8420b9141174d152e2a58ba10092207c08e96b518225b845864c1198222bc459f8a3b07823cec56d8a1d2cc22e72608ce6d29aa21b46089559174139b63868ba118223fd4436454b882e152c5d34c118bda2d542b683532a2e2e6c60886fd135a1a6440187151739105e40f883b0f6e39b44428e97082e4b5274bc81f10761edc48d4e6d90761edc40f95632cc24b5232fc65f013138ae40780989b0b3ec45e14099911a026268ad6f913de2582675d5a129a92f965f2819481332d8404c8b750b5a2e1c2db8ba5189605325f2c8ad11c525be29e805912dd0266791888d062e3264b308b610dda1c9c5f28b1901322e9444283fd01422bf4b2f82c715422ec45dd86991e464dc45e48a5310da36145038a091c5e362c45f89d1226a03547548a6f144a241c1564cb59f162ff4312847d0b13162441f4be5862e1c9c64c888d1e46026444290551cbe3e2c9d38bfc81333c8cb3083170e4e1bb44468aa117a20534a6a809897ab14a418f8ab7831202024a7c8191abd246e4428e9690bb52fc5994859902a2cca417cd51123635a2245c88b09151d9640c8b3285ef01ac92c815b05ed1b5e47d89608c4f17c4453461b8c4e3c54408861a8c4f205c30dcb9f170215563168627023a204c436454b90222e7a25fc3e51c3912d64f189e11f12307455b4157968e0cac58a4113819e4f94089410b81b2055a084cc13092e195ca5c404188b60424020880b288d042602388090c22494440688391016203c43a8bc5177e2eac5fa8b8117224ec4b7d4041905e1cdc22d8047101218443fa880d1016203c2c1844d0a0a152c3b782710212010425f8543096a561c5ec93110ff2278c4f08ce518ea2f1435693b72795042602386970d1a05f4312938900323c0408581090202398c75b831d0dda1f643fc454b8a9e436c67140419e0243bcaff85210081116e023880b2172511a133c7ef05960b343588011228506ae30d8ce282ff1ca42a584cc82af0d549c240478fea2f4c0ab85830fea2f4c0238be508d601ac06c81570b09011e5f287f517a6011c2d9815708b628e40bf93290b0a160c23080cf03a62e7c40b8819102208f45938f571e2a071c03981f7140a552a0bfcf51008d055e02385b302ae0d541a18b0d02fe3ca402385b3167e178c3fa845b14724ca477d88131a4a3d5c4f983c11c5631d4b6f417f8fea116c51c80470b66055c1a18b0d058e0d5459f83250bc62f4c5f292311cd62e2c9948561070234946548d1113f21bb445f86a724062e6a0abc5e30fea2f94025845b1472011c2d98bd302ae) (ReplayFast.packedGroup 6 0x2d9c63d8b52951f38145a947bb86ba3c321ffc1b308761eea168c3bf12c106ce4368b950df61ce421089e913a206cc16890fd0656377c27583fe85a321b45ca842113c230744f18ce5065635c4168916f11ef4a145cc41b390da2e5437d8a3714f606cc3bf8f0c8f7728dc4368b950df629ec78643ff946e21b45ca86fb0842278c6528739182a20941c1832b1bbe05244f489d113c2307447b918319ca22a44788abf188607cc18583ff077e1f143dd87ca91ef21b45ca86fb0842278c6528ce506561ce451b87ef058e377c41286af287605241c18abe836721b45ca86fb0842278460e8c7513c632946728a3706560bfc1fe87391d5a0e141c188f729fe3af46a3882313922b3c3f786af28762a3c0d94acf86560c2c8cc8acba34622da4e4cd7105a20c2a47bc32b1bbe1bec19584211d5a0e0c1c2838113c230744f489d113c6339439c88f70fde0b44357943b157d23de39c91830f162b3c4e483bf11ee0c2c169cd7103e506ce4368b9517ea278c672825f0e721bec51b87ef03660b4c6ef86ad159650ec6984ead93c632947494cd5869e1c8cb0a4ac38b6a2d4a484c69913062e32206c52d03fe1e8cb45832287db0ff41ae83ed13c601cc5cb840d2d46489a468d485008d20be4368a65172910361b8886d172a0cb41f689ed1146101c16489e319da0bb409f89891a9a24bc1b095ad17cd0fb61f6886d172a0cb45fa922b0ff22e345c7870116a64a8c5b385af00ee2de21f6c86d172a0fb45cc835d07fa5a8c0b08df706e20cb482c8ccf02561034203412b86e20b244a38945122624bc176836117ce0a240b680a7027204aa206c86d172a0fb45cc835d07fa5a8c0b08ccf20b237dc5c98371065a29f4417840d128a101456e828311ba240c1578053032910361b882c9125e0d845f38289158505861b882c9065a281c5028a0b122624bc45182ed06c22f9c2038989080a04fc13e8161014e33521f6cb9306ba21b45ca832d07da18947a08b8b0c96193c5bc89090ff21bb415c8eac87db2e4c1b882c906ba21b45ca832d081a0fb458583b51ea2278c4f089ed12121ef46768c1d11460bb47278d691312101471f80a511a13d460c6886d172a0cb43fc882f0dda2e2c43286950a9e2d4c37c85b5171e08e45bc43ed881a06341ae886d172a0cb44048b9700e6278c3fc882f1716219434a85470a9e0fb45a988550df21e545c7482f8ce63d02206c37110da2e541968f510ff21bb44048b9700e6251420682a71d5a2de41ae886d172a0cb47f18b8b1e8218942d18f8b01c220bc5854fe390da2e541968c9101c220bc07b8b0a9d5b21b45ca85b3171616d44328b530a9e24443f4879d0c9e3ab27dac86d008e2e52484c9091f6a3f8a7f5c903055d3f8e4368b95065a2c94164837113c633b417689ed1146278463a892f07fa2e64b51863d080a101c5f3813f14ce029c8074fb5964a3d464f180731f693d067a0886d172a2c941b8832d12121fe42dc85bd0dda2d9c5a98f51121e31d482c8b9914421e747f68b8f0de2480c5c64f51859221b45ca82ed017e170c5c686f100ee2e3a484cb2513c627840398c75172e41644048b9891a3039c157890911a13d064368b950cd2011a77bc6a1111d0a7640f886d172a15b451b87f90b761bb45a9804b00ee2e3c37a86f117262e342a78ef7285e124c7a08b991ea20064afa8b0b1eb62cf414e89de9eb700144898d8f1b3a15cc5514f518c9a03d40cf868f021e056c3104f418a9e2194325965b2246324a79dc86d172a31543fc86ed14b6012c03b834f171e546c3788b8c98ab21b45ca8325065631545854f3998262d4a797c86d172a16ec795c0ed16a53c5643688d717293bfe4368b950ff21084192832d16162bbc0ef8c551d2f235c5b34e8d8b5e2d9a568cb8d10262eca18cc31915a138060eb870b1c0139f63c687e49cf3061ca814229809608a4afd81f90032033c7a3451b8d32341428d8f52934f113c3564837aa5e02fc2e1472799320c5c3fd872715c6269c5818c81228221e43908ef92ad51c9e73c8ef3161e036c64c83170ff61bb43938ef9162a2c4434c91e90b0e178c41b844d135a2c624d3c3fd19320c5c3fd8e790e421c9c68b8ef9161e2c545828477161a269c58c8c2b2b5539e6583806f1aff3cbc58c47338e6616124d3c6a3160a207c3db87390dfa5984ab58813161635fc4d34e6d8eda445271dc5fb11511ef64f688a313c230741df8163080d05963de8bf7080a059420647bb8f76143c41288b30706229a01fc1a9007d35ce24b870f1ae65464b8c4e1993c60a1c4ba8aee9bfb0cac1e08dfb0cd6351a6fdca0b114642ba6decb9d256e16f4a428b5889333d6c5dd447788ee197a208c3e307ca0064208805b0931367e163913a99d701fc4854a758a9e4ea432791c50d2a0b040d08a7499c31504afa801899370d5477f4c0f866a15342a381c502651f6e21687db086129260f09000941f556448dd041103e195441d891b2a3d195623b8861023a207c6258aa12a3d11de4468c4b10c204745078aa1103e053440b847710325b4c83886551409283e550881f040e30544f98c7518960c26b2f8861023a4f2ca2583c1061211da4eec819176921de1e08ada8e275be489688b284070aacb62406f80de080c6778713111a080c0a688770e2601bc446856d141e0cec6078b8316fa)) (q (ReplayFast.packedGroup 6 0x1f3c30b8b971966178c3e88e5b00511f461cf86250fa22e643ce864e8fa30e7c3458617172e32cc2f188d710fa1ddc4368b951252314c7c046178f9e1f4443e876319c6321430b81a708661a4c15181890a5a0062659c8d7073e1a2c3e787d10e6e21f44368b951b6a314c34b96690d2a016ca9a4c538d160e7c4368b95034e06843b6910719651a2e345930916a52b3e0c483fa94bb21f47758f1a905f2e3c3c68b908d171a2c5c8478f85862972374c2c722f11a2e43e839f0eee21b45ca801f15de202c3c7878d2cf22e5c5cc8b8f0342235c37c87f91f02278c31280732e4e2c9230ac54f0e361f8227dc9e300e62b0a20ec8d710da1fe45ca439f883a2e4c1cf96f6883b42dc5cb841d10da2e5446b87b717f63c3220ec41d173242dc5cb801f146e3864561441da16e2e5c1cf801f15de21a405d841d13c61ba472b441d90da2e5446b87b717f63a5c200c1fd171d0f9643a8c8518a610bc0d38400873f21b45ca801f15de0f944178329172e2c2c43a81c503520e7c8108f00873f21d430886171cd218541cf84fa87cb0ecc00f8aef0cd221b45ca83e517323cf45cb841d159e2e4c2a3854f038a107c5a98b0b164a390c039891d140a5c048bc868a959f10744368b9507ca2e6479e8b970766007c5778669146e1edc63c8b8f159e278470c8c75183a2c9442083d5083e1e045858543058e46645a9868b8b6a2fe220ecea107ca2e641d9886d172a10745c98c790d163c365678b8e9d4321b45ca83e517323cf45cb83b3003e2bbc3348a3710fa2e4c63c8b8f159e278470c8c75183a2c94420884307aa1e0458582c723323ffc2ca8bf8959f2e4c4368b950ff21bb4380933d16a640f4a848ace8d170ecc4f08c7503523a8220ec86d172a0f945cc8f3d172e10741d9932d0fd21cdc3768db50ff2178c4f08c75108618940d48692883f0f5c34543e58766007c57783e107b60f941f1864f1c862c9400c8f3d1616007c5778b970dd224744f1830b03d2107c9748e9790da2e545c98bfb0ff22e3c95f933c883f21b45ca85470a862e4c6dd8b52883b21b45ca801f15de0a5420e841f07b60f9459280190a8e150c5c98b530e0220245cb8287222d107e85b8b9910da2e5420e82c31726107c29882a70766007c5778a37172e31e45c7962116163c343808b53207a4a8c74b4f0d858e1fe44f189e913c2329467689d118ea30748518edd0f96480466791990a1f1cfc61e441f883a14c41618b8d054e21b45ca8b93267a1fe44f489d10f961ce479f441d854e21b45ca801f15de28dc1618b93083a2e3499e8f3d172e1ce45fa89e313d227846528ced13a231d460e96590f8a1f2c1ea83db0a1e2c2c5cc8ddf21465c041638edd22f213ac61e441d883a0a5420f8f0d0c9e1a52786c2c31726107414a841f0766007c5778b99057a21b45ca8c79171e58845858ea1140e363c7ff8acf01c25c6c2d14ea1ade2210a340c87d0a8e153400c9259242a0f8c15d86809aeb41445c8401f803e2e4c7978ead16cd32ce5c686f1171d28662da8b7885eb1d0c45440299dd22e4200fcac3003e2c2c4368b951e7e4a145cc88d714322e3c17a87f913c2307463a89e3194a28dc1e382cf1ed2333c8cc80e1069606a40148c5516cd2b0e9ca8b24803f2b0c00f8b24958721b45ca8f3f250a2e6446b8a19171e0bd43fc89e118ea2b0c42088430eee2e44659863d16f20eb41ee81c525263c0c6ba971d205132ce9428b991e7e21b45ca8a19171e235c17a87f913c231d475089e3194a28dc62a8cb285eb1edc4368b9505ea4cf2750c3350a120714a094ac387664a0250ccf3f250a2e644368b9511ae19a451b8bfb087631e43bc86f513c627845c68f81194a31d40b98ea116160cd400f8b250792286462a8ac316cd286646b886d172a2fec4f08c7513d226dc31d8a189d4321b45ca928517323cfc46b8bfb13c231d421d8b8d1f4a3a8459242f590da2e543808b5306920bd250cc8d710da2e5463c87790dea0ecc1e5883f063622f40f48264803f206400f48e3912e238a46bc82f1432235c659c1df16cd02269bf860f181e21f488d868d0112104c6db8cb30bdd02269bf82c3085e071404494529d5b06a4637937e91af20bc79788d698ab43744598aba91af2864417886d172a2cf462a88d6943321b45c58b9514323ea2561cf35172128665c5886d172a2994174882e92131a6450b88b481af035c8f4482f90da2e54577832d06523ab4484886d16162cf45ca882f02162b0c5ff8b9319c21c5c3918b8f171a10ec5cc804701ee28645104ce182162b0c7fe4bff8e523382561c19d17fd20be4178b8a921321b45ca832916160cb459e92ad16f22b0c4368b95065a2cf41948b0b064a3ab47868073164a0f547408b8f2dee2e4c37a8ca519ca1a244848b8d0e723f8e3578fc585c62092786d2ad035228147e28f0d271221a496f4fc5a55a2de40d4886d172a3f145c785b516a61a24990810b1d4e2e345c9806b08760af46948b989f8b4ab45bc886d172a07fc5618f518352012c38b810b1d4e09b40354f0d8c4a193c5cc883f10860eccb7b8b930ef247fc5c74ead90da2e541948b0b065a2cf45b38ead01ee28647868f41ae363e2a786c86d1f8a2e52756cf1516cd2a3e16196948ec321b45ca8b790b5e2b3c2da8b670ec22a3a567c86d172a2de42d780470b6a) (ReplayFast.packedGroup 6 0x130e4f18a01194a44f44cc440190da2e5400f8b3d065606cc5a98b67164a0fb41b98aef19520ffe37f8e1f171908163788db4836706cc10283ff17222e345c78b9310162e5c21d88f687ff2d9c1ff84010eae2e42200cc7b16cd0ffe63d82418e462922102cb67040a2e3438d846f1ae9081604f8b67025e2e5c46b886d172a007c0d98b8f167a19a451b86f10ff2278c6528b91040a209465487450e86178c4cc91cd140221945cc88192d45081600f809f16ce04bc5cb8b91167a0dcc83241b3836608148d98b90840b06cc5b388f7040a007c59e871703fe203c59283ed0ae22bba102c83b10da2e5400f8b3d17264a8c99e8b8d013e2e5c44088d70ff2531c6ef89e315de178c65284010d221a3487c82050a862c94b3581d5048106ce5b392a3171a1b1c00f8b3d16160ffc3878b9303663cfa1ffcb6707fe130c00f8b3d25462e345858b930d8e06cc5cb868b10765afa345c6c725462e3400f8b3d0366489c5cb44c396ce027c2a7812f172e130c5cc88650f2a1f848e282710fd10ffe5b3801f167a0ffc2a78b9325462e345858b910d8e06cc7d143ff9e7e2c2c9518b8d003e2cf41ff8b9309862e6443287951c9202ea261c01f16163af4261886d003e2e5459e809f18262de451b859503be2bbcacd80048987007c59e92a3171a21b45ca832b146e351c2068a05194a077c57782c715ae1aac60a4401984a17ba1fcc89921390a76407829c813f21b45ca809f16f23a3400f8b3d1722206414ecb2507da077c577409f8c4a007c59e971b0c962e641fc8b97013e0a744f08c7520b22b0a14ecb9311ae21b45ca87f917f61004345409f87f22e5c46b864b1732007c59e971b013e189426186ed053a2c2c75e8d47140e28145058cd9194a228c3b0838115de1e4c79d8b528f2721b45ca86f9154a2e3a3b0c825080a1cdc153867f8fc619fc3f2429d803e2cf414e9395164a0fb43b044c387f22e5c46b864b1732007c312840d272a5a8a1fcc29d07f22c2c2618761875a2bba286d1f90ff1130e00f84c316790fe600f8b3d07f22bbc261c3ed1b610fe64368b95003e2cf419583f90c962e6404f86251a8e203c5038b251b1e336472787f903d2185c69d8b8c87f3007c59e886d172a192c5cc829d0c4a203c592905907da281c5778d8f19b20eb4585832b1c9e07a434587f8853b189400f8b3d10da2e541d98189053a024414f84c310a22e64333868b07f1130e14e84c3109a14345a9854f2cb514364368b950986192c50c44c3853a0a7c0488189013e189400f8b3d10da2e54333850d0c2e2e342618b2507e60fb457791e7171e1be45708b528c2f21b45ca86f10dfe2e3c9378b52898721b45ca801f167a2e64312829d03120244333850d101e2e5c1f38b0b0766210c5038a0b1146244c376861716a61be42618b8e8c2f0ecc5cc801f167a189414e81890122199c286880f108628146528a0719b22e5c3768295013e153c3f28737182a3cec577450d803e2cf44368b9517320ecc1fcc3f916160cac206c86d136a2e521fcc01f167a0a7c1f38b2507da354c577429d83120ecc04f801f0c9e5c6c56083f90a520a745c98761171a103400f8b3d173218946658efe881b21b45ca86f12d822e3a14ec86d172a027c31287b7081a0a7499e86f52c422e3a206c8d71e7d0a764368b95136a2e6204fc52d0f4a027c2868b98813f007c59e886d172a0a743bb86250cd228dc04f8b25107e5a8c5038a051416336465288a3081a2e5c46b81670ff20dcc65b8e09080a1cdc8f984f3054e1f044cc8b930b763b4c5a9440d8eee21b45ca8625003e2cf404f883f140e363c59283ed15de20ec20681e31016185c585832b1c9e07a469d87ab26a61c2c14b96308c2f4a0469d87aa881b1ddc4368b950c4a007c59e809f107e281c66c8d8b1b1e2c941f68aef171a10345859281066e2e3c3789391124510364368b95171a007c59e83ed15de0cac7b4842101c24cf437886ff171e2d4c883817d069e3ac204fc01f0eee189404f8b0b1d7a21145038cd9081a2e447d186ed0c4a1ddc00f8b3d10da2e544228a0b1146281c66c89130f262e3c3c6933d098721b45ca86c7065628dc35181812ba62bba0c0c38115b60b1c0c0440d90da2e5400f84211679027e4368b95107614b43bb8625101e2e5c46b883f1f02281c3768cd9081a185c04f8b8f2d4a1ed437886f911b62e345a992b523e2153c2cf80df08c6130a04fc1ff013e441a206c793081a2e3a3c9c8d710da2e545fd86f117262e343c9971b0ec1185e4368b950f564d4c99e91f527110a764258b990eee18944368b95107e281c66c861710e22e5c46b87f9053a2e34378882e853b21b45ca8871172e235c3fc867b003e2cf43b0971b0f322e3c37c8b531ff22d9c79d829d15dd185e3bb886d172a212c5cc86250cf614b400f8b3d0fa22de49c488db0b6a1ecc5a986171f0216bc99e8ff916cd185e4368b950656185a3e8c77710da2e544258b990c4a20fc5038cd9003e2cf4b8d82a10d1610847c08b0b064a03dc19047a5854658fa30bc61716151a2e5c9886d172a1c0437a8b53189e2e3a286c64f0f4a2e421cfc56512d100a639f850c803f23dc79e8b97003e0e7c0148b910eee235c5c9886d172a2bbc51b8819164a01cc70c8a050ff22fec60c86ed171e4d7c585461783fe4aaa014c39f0d16))) (q (q (ReplayFast.packedGroup 6 0x27e47178d97089e113418b86ed0d32358466689f3125a204c00f8c9906b628ec578913503962a1c5f38dd10766585ca668db716f653bc7c580f70855053632f806f029a0d5c57591d90cbe01bc40f88611896545c68e43578cbe01bc0a68b392cc211da0a6cc4b03be2a84b30814c861318cc0f2c817003d053632f881f10c21954708404990222e045ad9141185601244308813003e2d145cf80990bd2026454481e5029a1bdc10c41e595424d3a0a6c04f2da620a44fd89d11ace086206ec8090131013e02791fd029a037440c8b81173e203c04c966103ca17a4a6a801e83cb037440780991032053440a811d0c3630442d88f6b16b5037606e865f2cc2439c32a404f809e30d206ec04f10322d144078dad0132510432e404f8cd655641ab81e50d460ff4b30814d10322a2406e88610cbe203c32a83092cea248402740dd903205345c081e51032597c40d801f2cc2390406e8727101e0264050856107fa096463289f89037079435187d19032203c9a74357acc227720f2c81915422eaa0a6c1e52cc22a84335814d18560d5c0508af086af19ac615809915422064b2f801f03ca081c7578af713f62744550866b185659840a6835710320264544820719a231fc3768f6e86af079440c8da283cb55643358c2b01325984550814d1032081c544965f003e1f441ab8e2d03ca04723e8caa1103219ac615809901ba1c9c16c9661040e283c19388150fa10536615809910c2312c0a684a92a26195402747d1acc2037408e88190e4e2bdc8048a0e8f830b1c05147bb9036007a3d5d58301f51e4e59c8aeb064e551c6798787813e0324383d20501cd148e29685230d1d0ede6138b3a83cb370c96a40dd9036205471580dd06823b2c06e82ff03ca206442940dd81ba207c9c082ff10320eda19dcca51d5e2e7a12cceaf104a2bc41c08b3e83cb037408e801f10322e7c2f486291821037612c80dd1b261c1c82f40dda20219543c38dad0cd60cec0f2920d2b2249ac06e927683cb01a40f247879b260966880881f023a1a8c40c82072b42195498883451896200c9f68e110dda0c2463a82588ddf12bc2ce466b901e026432ec06f1d45196e65a8b568cb328fc3778c668c2f00ac01682f289f75b4c598441d823a2f3a201c5bd008e01dc5b143ed93c231d41f688bb0d322ef4a118c9687db27b445189e118ea278c676855b14de159c2b489071116224446383ed166a2d341b8828105da064406443ed8c52325c41f94230f0634544f38b1c874b4ec464b439f865a45ea1b2c8411bf63002057c3a5059a0e7a054c0af137d027e0548a12803f2b0c04f8b3d10da2e5400f8b8b07da2bbc2dc85bd16ce0ba45a942518776299c20188d5115209441b2440d999e0b3c056800b137d0ffe1dd8dfb0cd64162143c2cd111d027e3d58b8f050e027a147c6310f0e20fa143c86d003e2e54143840d051e0a1c0c48625003e3cf45cb87ab171e0ffc577883b0cba4e545928073140a47d453c8b0a881b2e6432d8046851f0ffc5778f3d172e0a3c27d841c851f2e34143808f10da1eac5c78b950dda4cf437f810d16a50a1e312886d003e1eac5c78b95050e185c5cc86630a1219645c6828f0dfe01dc5a9428f90da007c79e8b9711ae2e541ff8aef171628dc20e840d1f02278c4f0828f194a01cc63a84e9270e3b9c59288a90f26258232cc01f0c2e198c29687ab171e02444368b951716490453246178f562e3c143886d003e2e545c586590f52185c81e8a648c2f1eac5c782870cb21ea479e8b9707fe2bbc5c68f7300e6278c20e81fd0c2d1ed60ff8f03038a47fa3d9c25d05591eae79f83ff15de007c5c5886d172a235c9ca8b25059201cc1bb85b913c62d9c20e87ab0b7a1bc42f18b53106e2e323c9cee10f251eae436801f17162e5420e85bd0de22d4c7fc8b8c8f4b3a749f247939616007c4368b950ec327d402346b791fe418c654468b8d6e3e021ffc01f171621b45ca85bd1e550a1e00f8fb483670a1c6f5409f803e2e2c4368b950b7a3ce4023401f803e2cf404f8aef17220fb4832409f9e7a027c5c7868b10da2e5400f8b3d07fe2e5c46b87f913c632940d98b8d21f210ec72c41b3836630a45a941b390da2e542dd81b28ae314cc3bd87c2813f15c44368b950366027c6098f628d1715c41ff809f10da2e5437a8701207d15c678a81b285331d2c3c691e709ee0a6440c84c383863ef2200c20723f50ffe43683ff161606cc04f8b950b5e3e2c5bc43ff97260ffc577886d172a06cc00f8b3d0b5e16ec5bc8b530a9e3cec4f18ca508022e5c2618b990f7621947338c071649130e0d9886d172a16ec5a985af16f2007c59e8f3b13da228c4f08c1d18ea0cac33483c11082351c3bb8fed171e537c5fc8a7d02e2102c90482a703d20d3c8bf4401836621b45ca85bb16a616bc5bc801f167a3cec4f08c1d0656027c404880f1732168c7058b2487ff007c59e83ed164a0ffc4078b9687ff007c59e83ed164a21b45ca832b0366027c51b85af0b762de45a987bb078200147ad8d8f171e37846aa41b3836623da14ec6d90d423d4a0d9c86d172a0a7458581b316a6027c7c58a18853b007c59e8b6707fe0a745cb43ffa72a21b45ca801f167a0f0419581b316a62d9c3348a37164a10041f682cf06e62bbc1ff87f913c6130c652892f20650ffe43683ff1729) (ReplayFast.packedGroup 6 0x124045809d04320264550806f16d61ce404b86fd0952026c98a8b690022013cb699141023a053452f87271ce62a2440b87ad01d21b0204ec09b01390126b3094d50022558c024801106b2320406e8b6f102247f468e409d812e12a4617404980221fd40249141083901260248153003e025c02796d301be1c9c04e80992d96426a06fc1530092025c0088c5b26ee16c441d80de809339740a98049023a007c008804f2da61c9c98080992d9642ca024c58d012e12a440880491769054e06e809709521fd40a9858d01362da45ce8169009210720b4c83b00224c046ed8ecd10f21c8496a4153803e3264008804f2da621bc43d887910c602645788b9d16f62e8408e8073140a576a06ec06f013202769808010812f004402796d3012e03745a7806f0132197c435880d16ba007cb58809d023a4dd40a98ae902d22d643bc8645195e19520b4c0dd012e2d3c0378099196200420a9c011012e03745a7806f0116026204ec8110139037606e8aa1012e00448fe801120ba4c040a6c09900de347204bc88d012d037e00895632ce903762a58010812f025c4088b5a812f004408e80971c52022c06e956318890376008811d012e0d3477c40d58c5e2b4a04bc011193221bc43c809710061c5464a4097809e5b4c5748011193221bc04c8073140a247404b8b5107fa0c948058f708137439c00840978022025c04d90e716a9026e008905d0022358c1ac80111e1e38b44008c8110f64b5204bc011012e0d0468b8f5f012e568404d40a380e628146b5409b802247f48a08aa1188a047204bc5550022013cb69872722824c04766811d013221e41e38843140a01cc4468ae92cc2387c622401186b6004404b8d17166d025e1ab80a320b6004605187f5029a1074008835b013602640378b652cc2345c0248b7e8023598402796d3012e1c9c1da80df064e03746c78f130fea053420e8813003e158400880a31b8a0d6c0a988bf0da2345c06a4153812e0d5c6c58011009e37142d88aa1117e0d6c18b8d170dda2d645ab86cf1a0d03763fa814d083a013c1ab80df2da60dc4409801f13f231ac06e414d812e1c9c06f804f2da60dc41ab814d128e27e45038d511ade41643378827003e203404c414d8146053430d80970e4e037c1938011009e37146c796d31ed203841b8891305da02fc53c8a0b06b6228c1c58d5081bf00440518aed06ae2234a6540a39542028c04d81528147013cb6980a301be1b1ca6a80970e4e16340088357029a026422f806f281659fc9fe8aeb167227e44ff832720f2363c4518fcd0f25054e02796d30146037c36394d5003e025c393888d00223714aac8357023a18a410c8a810ef2281c50283171c5e363c6c5892f1f121bb432e86d5117e1b4cb5896af197a5a9c2408c6702d1037e051888d06ae5984aa240a38146037cb308b4281bf028c0088ae70d8e283c06f40a3911a1634aac814d01460124615943481472a8405140df98560262051c0110146598457a40a386ae025c3938327009e5b4c1b883b50ada22340088dc50fea30ac04c8073128a3f84679841d1026007c2f48c6b20f227e44f9802b017e244c49694ad0b0e135423a9661024e10e40518ba8812f494c04b80df06ae0844aac8aa104320aa408e94cf0ef216dc32d40df812e063c06f8a5f16d9037e04b834502a6213c3d385a10b4616a442a849f093a03f406f927d1fb2136c3fd92c882a70d1404b815305510d1604b83470855084652f8096831f025c363818f09520844154c34501ee2ff47c58665100108461a280972ab204742158b710ef2548465a8b6a831f55640088357029a013cb69818f04220264a059521068a494ca608ae9166e2d745158b571026007c1648073182e1a6415494070e7217a4a7589b3139a27cc0e581cd0a1629bc4968353937655c20a9c097029a417c0a984bd17f908466158096831f494c5a7409780220d5c92995692ab2086402796d30592063cad092532ab20d5c0a68c99062e2a843768097023a2214406801f1e2e4e8c5038a091c5e362c4e88659042216c42398c2116ad08463bc8b3b16a2328c5be8fad18d23ee4092812117e1025e18b86ed154232640c795a124a60bfcaac801106ae053402796d31026007c42b80990c3617a448d80731bae268c4e689f920ce38bc34c94cd18ce1ce44d68b511aca15c422a853b012e19da0c7d25301ab0d5cb3095ae814301cca864011814200441d180d48023598405083531e1e352c008931106ae053402796d329aa007c0c7806f0ab6026442b811d0c523c7c393894120f502861ab80112a72053462080a0831f2dbc008c8110021035606d83531006053455c804f0982453c17c92170b15025e0c8818e80230d5c0a6804f2da604740088ef3102e007c314880b0bb5004602796d3023a0534b30835729aa223400f862904221c9c5408a07140a28246c5894d13a2179c4358219188231fc376865d1e3e159c2b4855b2d625abcb598a2f262a1de406a8ea91c4209747dc89bb0022025c23b465d997616dca6786558d322d5a2f3c353029a5302108c88d029a250410885e68bb7176c04c45e7829a30ba2edc45f00de246459c44778bb6179c2eb442b829a30aca604357829a3ca40a6809900de2da41ad955929820864050814d00de2da44468b5515422e6c39c9661173a013cb698b3f21f2)) (q (ReplayFast.packedGroup 6 0x12c33384cd08d6074c906806b034a1c7c06c8fe50d1e061cb4680ff0572079c50841d380721254025854f2a620afc114827503a61f940678f47220d0a7e6a9829f075907ee41787a7063220bc3d3885703f60c942c685b5166e1ca402580390a9e4524295848d1522575440e8541241a4eb240ec58d113918760d286070d1d07ee3d3882f03f60c664068b3a83f743ec57387a710ae20bc192831903f618747a08b3a8c3b012c42f80190b1a207454b861d08de2272550c9f71b1a576a54bc58d0ac22274631846f169a42dca8f481d8b1a150c26687230c3a158444e86010b0518765a18b410d322d1c30e8b4d102a202458e8b4b29621ce4374c9f31d7d18765a18b410d322d1ca8f89f713663c9cb5443198f4e20bc42b847d17fa2cec30e85910dd244e45a2881106311ba642b8b430c3a11bc5a08699089a2b9c5a386e91b2e26a461689fb29622c744078b4b11760b6c41246e9968e1ce47be87fa8c3b1e9c23e8bfd11390c665a68c7d2a3d0ac630e82b080070b2c00140b18fe202c218ac3150631199e0ef82e88b8f171c333461f8b8e187a331c5c7103918862e386628c13171c31044e38b8e138a26fc5c709bd007e304801e8c1b183400f460b8c16007a32bc657003d191e323801e8c83190400f46078c0e007a302c605003d180e301801e8c03180400f46538ca6007a283c4ff0a0d05161e08c6c804b0d3c012400380060512212c3290dd101c62128070951b46f456f4a898bda4bf2532c0911ca1297e9c38a9694a317a48f2408986920222084c1091ef1095e43e82568aaf019c78c451f8a3e155a527d61b08e529269938402943b287443b435786ae152a17bc2f706b128e638e960a82330cb408c4a378672300a50cc7291b0d11460178450942721d476143ab8e460eaa086c7170219284638b95fa941f00b455f49d7a6c612d24e2c70f20350fbe38b83ee93771c5c9af49b590ce2f8a193c3271b391c6601687189323219c669435180b60d42398c70b0e611d3643a874c92831c8ca844929869259da106c70b0419248e39495f492430f5cadf4347868e0d620abc157098d186630c8cda826304c426d426184c24422269c4a909a5246e96784da80c720440314907942211ca47bd3290969236eaf3845e91af58142aa48d5ac1a1552468d62908ed227685e8516912b4d2c27d4893ab8612d2448d45101312236a278480910b31842a54883a732100a440d44308e521fe8e7809890f7518427d4879a6c21072437d0df013121b674a842a90d74f1427d4863a836107223dcbe908e5118e5f6845e8637111497b414b8296145a14ac463227107ee3d3882f168e203459d81fb0096215c23d86f5064a49a4a0d8fcf06360ecc14a8e71045a4d34391801f18422d02430c8951b05215e41787a7064a20dc42b8b36906f012c42f883690af0c943d38d0128a9211688391b4906f07fc02588369037012c38b881a905f20bc196884510a72cdc428c5bd167d21369118ab7063d212e40593c6908b23443d3482f905e011a41bc7171986206caae9150905f2bc43d39485212920a663a8c96903707fc650826d14a23a0240bc5b515d1204e39487231c2120367c5971b100707ec18f480195d6381457447fb95fa12d41968b4a863f03dc1a1831e8feb1bd436a47ad836e224a05ed3e50179018653c8061140900460088d2e8f4f0044af647938022346a2f5c0110bd51e260088d028e5b00444eb40138022004a292c0110a491cae008889c8e4f00444e2472180221caa012c01100491c56008913e830700440c146fd80224c62031c01100c51b460088a8c8d9f0044ae346c180225952335c01113211996008964c8cbf0044b0e465d8022571229cc0110a71196e00893c28cb3004483a465580224c2a311c01117d5103e008840e8c37004498745e78022188a2edc0111ead17660088f04810b004404245d380223fca2d4c011147115c60088f448aab00445d1454b8022293a28bc0111691136e0088b16898f00445e344c1802221fa25ec011110512d60088bcc890300445af447780222e12239c01116e5117e0088afa885700445dc440980221cb2201c011175d0e8e0088bd8872b3394263438b83aa4f8a1adc01107fa20443db8ba3179a2dcc20e85f506b216dc5af8fb117722064598931912320eec1b98cb70a321e1431286730c6227cc4ff88b31f1624b44518903113a102471b836086b300445e94357945e16bc51940b18ba617640b680b0869b2bf42f48af0868f00441748f04868b021c2f78d190b0d0d060f68ea91cc2145c3c4431780220ff4af6940b1952371437895d716524e9458793cd1ad247ac05f80e1031a57f217bd4851da90aa62b08dc084b31a9c60f421994de5b9204bc09723d1084639495f0831f1fe403989e282d316d45ab415380222f8458b414d93c61b1c16384b5194625a208ec20704b102f606580bc81bf07a412340dd90ca1a4a04ec01123a1026e3ca91b4813300445e0409797de140ca508ded24b60e5490b408b80222d345a18b471692547c63c8bdd1852387c861404f974e10743fc86f108062ef2024c36f03924ce2008c01100920d344019661269a0124027808b012e2fba045c0110092013c0458cef1df647a204bc01100920d3404b850305ed025e02491e9009d01be84c8734809f00440248e290022) (ReplayFast.packedGroup 6 0x27cc63a8b19094a10542a9881925d5105636f81a9268e00dc34b971b084e10540fe91d3054a4a749c580cf24c512963d3805b241a0af413484a50cf6168436e84f8894b032c3d381a91c0e21e46b6867d289902e65e780b9094a55ac5d1c81100211296065888d09b61e9c64284a52d724e6a252c0cb111a136c3d385bb0b7a2c1c5868583035221d497040b98196223426d87a701722e8c642854d273502e63d382c309b62b8c1928b190b3e2c3408c81a910fa02e41d99533083e21e45808bc100e628142528842979f2f3c5ecc59f16192f4e2de84da979f1e9c1928bcf056e07f4113922517aa2f4ca264bd5811a0244ac64bd38f4e0adc0468091082a0a940084bcf8196223426d85b5179b23445e3d71b0dbe49825e0c36f0bc6284c02d8b192afe1f8a44dce931631167e26d80cb09ff16f44464115822a4d0c348448b82a65c6c34842258196223426d86ff16321ce441289fb13a216d42de87cb11a22c34298971b0d29032e26d80cb044a244458843ab94fa064a112c3ab09b6122c0658b0d044a1e9c27f88830e46480c10744ff8d8e2c3426d86a32ad632142dc8619160d0eae245822509b62f1c03b80cb161a1e9c2cf81a31136012c3d389410e460eac03584cd09fe3fe4107459f891608945e0859f11370874ab547fd9b661ff22cfc59f00961e9c1928723075659ec5e395e911364b0a5e3c4db0196011a5e0c4db0196244603b80468b3f136c0658b0d0a8b1e9c085820e89731d4c008448b8f4e0c94065872913be012c161822f0382122a150c9df0e520b0c15080ef0f2e0432245cb0d0096136c02385b9160e4774089426d80e62c02116c729058602442a2970901dd089602587a7064a0894161872913be219c25f8911045e2b1476880810382478c0aa875d2aed089663184db01962c3402584a915c6287c3d383252c4e087458c85e9008e16e43fb85b300ee2c1c58889831442220c15b873912b2501c34c89f913f607240e582dd1b1627441128dc10a1607a42b385690916341210ec80b0021083e2dc88808197012c3d3832503522ee40658117043a15241f2820f163621a4a268431057a056492183ae841f032c2a18bb9043a012c3d3885b03520c9441d820f04da01dc07a8b1100320adc116426d9076083c5dc87a7064a0874065854907ca012c0d4811710b609b425c956b0e460a5411581d7016d12e6025885b035237940c38f51026109b602583250f4e06a446884db0196152408b84b904da01ac06c84a78b5e2202107c7a7064a2ee410e80cb0a920f942a1804b10b606a42cf801901ea083c26584a70411083e02587a710b6032c2a1832503522ee410e854907ca167c00c80f517821c5c0fc84c9041e11840984bc180961e9c42d80cb0a860c940d48bb9043a15241f2859f003203d4104956b279204c22cfc04b011a07f40fa8de52ad62f1c9f240cb9772087402587a710b606a4192859f10f2032c5e0808d056e07f40fa8de5086a2c449f2887527e62f1e24782949783012c42d81a91782061cb8d8de49783012c0d4811717824ed434a815b10ea132c104956b279236ca265c1a9009601dc0fc8491041e3792065c04b0352045c42d80cb16221c5c03b968304da132c2668de5098a5a3473c8f5102b6140c3048b528b3f1e9c42b864f1ecd032e02581a9022e08b415e84c527e61c8ca1784cb0456133403581d7088a032a262c8751cd21a5a116c22d086a1c8c43a93f2843b0c9402587a70352045c42d81851bca01dc588859f178e30c426584c5178221e439186492e364fcc04082b710ea4b8410e4bc78f4e0c942a48543003254cc15b88790102087611682250e4653b49f9887504392f0602593b5099613140ad85810e46008448b459f80960c943d381a910b606146f280771622123c249859f27ca00640409533056e4abc43c822d03ae12e49f988750d292ee63d38bafadee4c8401c8ddd13bd2e8e43982c3238e1d8c6718c8519352e662da888c972f18047fc4b95977e06cc5964b93896a2eec5e487fb19ad2e468fb870b09421af25c7d3a12aaa0c725c6ca1117173fdc56f4b858e3a0ae43f144b78a9e1ca43f0426f90e220e4864858302b22ff469183670a9e12dc1374b798032441c8214b5f8b06173400c910716be373482190ed053e39925b9c0f7113d2a6e38294e31f790b5616a8a9a96cf01a4032860896bf1c146e6485590ca21525a9c6030c0e01aa5a4c1a1220d1e3e43e878e967b0aec15087e69663107c2184b2590fa191c7114b178a9e37d2585c71d10fa0b0c0d08d0d241d2bee2d6848095df49642a692e88e5b1cb47c54adf97fa4fd47c547e588e615542db83591ab612023ccc1ff26a11b961aa92a486371c2c3cc81fd05721b943f2831b0d792b6e23486bc95a71c2c77847a58f4a168a32bc5550b6e4a3c24046538cae194c00c4ac388be136c3d38d98958329bc4554abf929a24bc82481212bc92ae64dc8eda956f5c347e14a978b662bb2548c07709b9284665c95f690bf01dc57a480195e2117c2dc85bd10011e7e3cf864e90af21a41f182b728991df616c89e30ff248ac0fd877d10220b644f180110ff11df60948e5f07c2488c00c8047035221a4b34877c903b156c8ab8a28891b0d5421b815902210c6607b8bfd17aa3e2a114c7c509da1f220f3c517113a011c951854f0072)))) (q (q (q (ReplayFast.packedGroup 6 0x53c2608555096a131c43c80b508be0b1c03387a7064a3b8409a843107ca0f1c31384fa87cb0f942aa41358e6e0ecc20f88431082333c27d80990c521e04456896106ee3afc95e90ff22a6236447d89f9200a04d44898fc105e10f96421851d0131053e25c84b51746131c43c845f00ce1cdc3d383250352053c00c82b70b3e281433e842d07660f9233ec3250f4e1cdc22f84b9174612d405a81a900ce053c00c82b70b3e281426388790cfa13ec1e383e48cfb1e9c313c3910231167e6528073104a13ec1b783d708590f9642087770ef256ec215414f816a117c3d381a9097212d45d184c710f20b1c033873702be167c1f2836f104a27e44f98d8f18ea00443aa91532486053c27d83c721fe210c86e8fa5199e189445b818b11e60384416831287cb04643d38325016a117c0d48067174621e426384b9096a167c21682a707ca54a22cfc15f058e1cdc1d9841f031213ec03983771d7e4af487f8a052af627e44208ccf21ba3e9448980990eee22b44b0842b22a6236447d848b026a401423b82f10c663f022c0c0f52bd115163d495ba8a8714042a940679746019a284c2bd04ee5262283c8110131019e20880b50f4e0c9443c80670a0e142424087232406220425c86690e6e12d42608ad513e631d404c9153034614744218a79076613ec1c884308a1302d42838411098e019c43c87370f4e00448a98753096a142428ec62903c9142629d81350a120ff428e87810a46208c4f989fd18ea269477081930ced148e2f481e48a3b370c0f2450780ce13fc08c854500cf02d4033832915e2141c87481188a0f0c943d380b500ce0ca457881a9110200448a983a1094b16ec44643a180961c8c2a18ef51d6e3b5a033c0670233454c00840678aaa1e9c05a845f082221e4192806700ca046415383a10ee20f9425a44278c661584241880687cb131c39b881903ca1cbc0c184fb078e01cc1bb8a052af645948b886250856122c23b43a18122023c70b83e482331e9c08c887504db0e8464d4119864a1e9c05a806708be06a443c80cb00ca04d41638411098e152c39b83fd0ee212d408c86ed0e464704240842b0ef221045038a051412363c6c58ca513a2428c3e287c30a6e2abc0f786d9062611f424180e108ee19242d34119864a1e9c05a8067035221e4065811908ee09b450283c9a2e20792136c45f00e6089640c84fa8233024432481190f42122a08cc1a901de10ac24086f70ef221049ad832e81970ecc1e3842d248613ea05ac26d0196223426d85bd09b60f2458c80b5044a2c543d382c315c60c94586811910fa5a543c783b324862c040398a0510821ddc78584118e9600421e4c83b044a2c543d382c30196223426d8ae3064a2f4c586811903521044b4a422589b6032c446939b09b61e9c0d480cb111a1edc1128b1b0b6a381c4684225844a0f2442087770ef2109c588448b8e165b4495f81f91b5d109e05a80cb2b76109a1e4c21d16322b8c502807305ce2c02112c21d0196223426d939b16320ecc3db822509b61e9c0d480b50196223457183250b76054c5838e07272e21e4034925f248609dc5808ad300e628149fc422589b61e9c0d48b190766032c44687b7016a1a8c57183250c4a05cc2da85bb11a22c1c7038879272e093c03481e124be0dbc921827704d2371458090f3079200447df80dd0bc618042c08dd70c6e04444fc89f300fe22b49f28913125a23b448088c7035a0744886901081bb1a3c2a9851d0a461cd205cc38f072249da05ac0cb0f4e0c9405c80dd044a2f640d480b5076610c42168875056e55ac213cbc702a502d63d38bd9035202e406580b510ea526415e82b71cd2122a05ac4db0f4e2f640d480dd2c4e089443c80b90196223444186ff15c60c9458c956b0e7202d4421957b02a6281c50482e306ee38bc4e886b516021b7c258841f216a1f2a05ac4db01ba589c4418b190e7202d45028ca52cae0b9e40c8010816b136c06e962711062c6439c8ae3002202d40b692bd023f206458040b589b60374b13822510f221043c08ccf15c6032c446888317b22c6439c811f0cd2287c3d383fd116602d44e68ca50b6a226c4118bf90712189a08fc4db0dfe093c2748387039a27e46028e2f1226113422b86af160e1fbc90680eba1120bc205ac8410f02333c45b88cf1166240c4b087390dfe0ac43e5853711520e2441289f913fa38bc2da8bf901d612c43568c050fda1fbc50682e7023e02d2204c6310c5e20f43e4825d0ed233ac1584225844a202458c422589b60374b1380b91106032c4468ae30f4e0c9440f85bd161a06a44348857293210c415383db044a0ddc580426d97462c6a06ec0cb111a136c19280b90f4e0b0cb4a939a8173032c44684db11062b8c3d3836f0172102458a82c30e222c4434c859f161a04640d4887d0766037443c8411163209b42f18507104e300492189f30f0a37145808c75125a22ec42185b506c605b42e88bf884db21f40d48ae304da18943ee426d8766210c2458a0507ae09b2208c87d190a0e841c98ce32d7215349a492992c7e297206ec7a70352215c32795330a8e104406e44098196223426d939b0f4e102464296b90f4e21d426d81a9019622349708583082b16ec44044098172032c3db8409110600443db80cb0f4e136c446836f113616d446881a90b762c1c70388790dbe) (ReplayFast.packedGroup 6 0xde05a87a7064a019c01b82c301d60304446832904d62bc443e8509045e1052135c0c10f4e00dc0338325058603ac27f40cb8d5a1ad434e825f141d03065d187a7006e056406088790aaa12d422f832505861cdc05a80110e9e3ba40d180cb0a3a55ec1bb822481ff033c1cc40c1864a1e9c0338883006e02d422f82c7018221f4284822f11020b0cb4a805b10fa1424b7b81a901d612040ac8737223647bc34b806b0ee6490c0c485470fae123440883fb0102089c91280ff17aa1904215855b0d321bcc45c422f835231bca1040c1864a019c01b87a7058603ac2268665018221f40d496950a1231bc02d8f5500d506ae154847682b30b0c671887304d9030601b844d00ce0c943d382c301d6199406084b50aaa1cdc05a801110221d3c774887903460364065858b0bc618344118629203d03ae0258729142a09d411740c18356160a01bc0110f4e110431380c110f2019c36781590902131c22f8883016a09ac22686650cbe12c440584b5081e00dc2aa80eb194a25640f240eb901612d422f82c7098e1cdc1fe89cd140a359c3e592011dc21dfc15288b313f2240c48982b1049e0e1c0e680ea806f12d42c686cf098e1cdc1fe83250cd212e436f85c10fda150c4c684c5121a273450287cb006e0ac4127948684d7189c43c806708821b3c0ac8481098e117c4418737016a1e9c1fe85370fda1a64215826b0aaa14ec40584b50cfa48047708277139a359c15287cb0efe27e44598e2f120617fc35a427799ca09da33eca07140a38bc13bcca51f8a1ad2135c0c10c4e21e4033844102b2131c22f88830e6e02d43d38325035209ac25a84b911021b7c2a182770cfa521c502868f194a47b4320467d84d612d40d484c70a8609dca43868f0c4a29e411244b984d612d40d484b9098d14de060862710f2019c22086cf02b2120405a845f058e131c44187370f4e0c9435689a9185a339463a89fb139a48041528555035209ac25a840f11721b7c2a18536854b131c22f854b07fa14ec3e5880b096a13a49c38ee7155d09ae0d4826b082100de36f81a9006e1a3c2c580190c4a0adc0fe88430ffe0ecc15280ce8a6f1fb435689ad185a178c4fd80370fbe209400c84fb06de0adc20f842c89731b7c25c82778e6e093c03482bd04ee10b4065841f09f601cc1bb87df257a43fc502957b13f24804667816d12a21b5c119426b8eb609aa299c5330efe375466440c18f4e0564313887907fa02d4033888308be110423b8537018117fe0e682b08a6f02643ac875b034609ac2ec40c18d9e120416384c70a961cdc25a876b08760c0c33e8c75183a25f473b8cc9240222cc45b8961120623cc06082e30396073441281f3056227e44fd8e8913a21f2c29b88bf0ac6159439345378fda28340718313107a1bba060c4c7199222cc4818961096a1b3c240854b0e6e030460286b5070e0e2467282b11152273429b87ca818322cc4cb84b50d9e120439b844d0cca197c22a844f0182014c36e85b10bfd0306459854b114e0e2441289f91c5e244c35782f10d3a152c45987270182229a36ec737096a208c4fc8913049e0e1c075d48701d519f64d489f3139613a4411882505c60e2435a8fd108aa34c44548ecf1aca2414256c78105590c0e25a84c70a9619ec2f885f3060626a44f989cb09d2209417186b5095a1e0455784b10f9512b625890fc860718cc2b08c7512fa45c473b8cc91f660c0c459859d114e12b41c381cd180919ee25a84f50449189e033880910221daa25cd1df0ee91106008881102b2019c3d383250882104440584b9081d10460d484110ed5110600880b500ce220c0ac8879101611022cfc07706b1140634c87791ec911062aa840f00ee11dc2f58183098e12d421d84a908be152c39b85010882339465284e9104a2b549c38ee700b20b8c4aa8e8288831fb44bf8a0519923b8467e8fb3116e0c0c4ad84410b3914063b584b508be1cdc2628a05189a0892262cce5194a3f8a0acc067016a1e9c19283292046056410e8e1100ee011c25cc077009606a474d8de525f2061c25c805b24be521a25cc7170d221a3c038854924be1dd2208c8750a121dbc28084c482b305641f2c0b506523cda135ce6910ea13142ab850100d5056619287a700ce589c05a832920462bfc57e88db111a16f457881a904d60f94708876b02b220fc4208c190c4a0ecc572868f0a021dd4921925e82b302d419487a70e6e019c4468afd0b7a2bc45028a09194a27442da85bb0f86234444085310dbe056401b8ac50e490f9639b85e300b6521c19783b324bd09ae3d380b50652019c811888d15fa16f457881a91c221dac19287770b6a16ec46888810dbe150c0ac89f318ea0f9402d948704ea09ac284925f0cf616842d1849d030a4f9404081c687cb408c57f868f0c4a29e414ac81915c9056636f87371046178c01b801903fa4a740a7d1730b0504d612d8aaf0562358422a89050d3a582435a41198b7a49b457840b780963bd4af48e01016e124414a40678022019c44080b502320ca43d39153021622342de90e915e1019e05a81190652019c3d383250ada00448a981a30b76223439184dd022f012caf48581022e00643fe81592cf5046620887a7026a068c08c413589722e8c0a784c1096a117c03387370f4e0c9409a8a05194a01cc41284fb06de2cc209ac4b91746)) (q (ReplayFast.packedGroup 6 0x1cd440c873115a6569412444418d7a4db420a8ad3241910562c28ad31a6d0f9650283c980e60b82173c067096a117c43c83c9140a01cc17343c980ce02d460c82e0871f480441f8a3d10810b9e17384fa86db075c0fc8226848f075c0fc824686535c6ca8c8dae85c313ec159c81901310a9604c827ba80a089211fc2bd071e08fc95d4277920a266c1568079032701f431f413783ca026206ec7a700ce117c43c8555016a03741928137032618a40f28010841f07946af4193898e12042aa853b096a152c0c9820f0bee17a413b88a9070e1d04abd83c7045d09de2638555096a08545028073045f1eec27d422d8f023e4a10ad2011dc23e4c41f420f832619dc67c89a313421e043bf8ca518ea428c4118ee10a1d064e77385f91b5504de23b8555096a064c1c48ee7028604dc4f9892d1cfe13ec339894f0da1064e2aa84b5098e152c1fe820f0cde18c431781930f020f34197873f0e82302a107c4c10aaa1204263818d096a0ff433a8099041e10ac10a88270da227cc3c0877f18ea3b840c9421586de0ddc218843709f6107c24f8f03042a4f7a107c7790da220fc1b78a09086e27441538a2482332b6c72580cf056503762d8848080cf02d4194820f111a0b84107888d016a0ca406e8ae50232019c1b787a7064a06a4116842d056e2f341078b98845b107c36f8fb6845747b43dd420f816a0ca406e8ae50232019c1b787a7064a012c38b807715da08b457881a91d3602dc1078de525de0db44f8822b03f2132c71284c908c2129a116c119016a0ca403b8a96841f012c03b92f91bc9037606e8881016a0ca408c820f1522223205bc1a9016d083e06e8414821b0434047822c81bb037405a832920462bfc1e3811900ce0dbc01b87a7041e2bc4117884114f21ddc57b862504ee0f24576427780ee1b7c24585a10b4608f424e80f527ca0adca4d9245241a01ba117c0b50652083c57887a70352589c03383e515fa0dec08c836f064a281c5028e2f194a08bc03b86df111a08f438082b703fa10b415195bb253a220c52687390bc6160c226847509ca032a117cd8f016a0ca41078af10f4e06a4167902315fe0f1c08c832515da16d4446804b1d3637940708187062607a47a8420f823219a413d41bd90ea526441c82bd1cd1046605a8329204606f408c821d1c21046605a83290f4e083c13b806b045e042c06c8118845f02d4194821d037a08ba13bc011101602d419481bd04ee08be44085b90b762bc44468723045d09de05a8329041e260c238888d0b0616f49068af0841f02d41949023037a019c1b780370f4e0c9415e894103c2223413c8011293608fc2dd8881043a43cc06785bd041e06a4578420f886e10b414d83fb030a498c26041bd816a0ca4033836f064a1e9c161969515e2083c06ec06706de0c943d382c32d2a09da033c0b50652408c57f806701ba06f415282771fe10a9605a8329037a2bc413dc91109fd06f613d81bd01ba1ddc03380b50652408c57f80370f4e0c940d48fd71fe20a94025810b1d3601dc154cde5030e0614753806b1dfa01c492f42a5816a0ca48118aff0f4e00dc06e877704f63f5c57b8ff1111a16d446886df2b4a08f213dc0b5065209ec394888d0b7a2bc42da806711a2037405a832904f61c4457b87290f4e0b0c0de8777006e0c940d4932d2d2a31bc611806b04d21cd484b89850b0619e42d0427b837a220c06e80b50652286c8118aff2c4e2bdc7f887810efe1c5c44682e10cd2202c57e8739104a27e44f98c75125a16d440c8dc515ca0f1c73f8a7902db05b44b08bf9024e174450688be847b5c6c93041bd81ba02d4194902315fe06f438e870b1fe106f603380dd016a0ca48118aff006e2b6c72580cf037a3fc49518ad30233046444641bd80ce00dc06e87770f4e0b0c3f1887d04ed03763fb8067016a0ca4811821d054a037457880470b7a223403b89831c210376152962700ce087405a832920462bf43d38325035208f406e888d00963a6c7fc88831c221ce403b8e871bca14c473c40dd864a1e9c05a832900ce087457e81a9047a0a94b1384a90b6a234406e971b21d206f211ed02315fe483415e827a81bb1e9c0d480370d1e14c4743873915ee220c9cb8ff70b0a01a4067823d01b909ee2f1920d1a26300457283b3071e10b20dec7a7035202d4194902315fe019c10e8afd064a06f42f1920d1a26248457241bd80ce02d4194902315fe087457e85b511a212a43d381a9054a589c19281bd00d24e5c4418739104a3a1c4f9853118ea32ac34741bd84f6024450d806b0aa6093c490868f1b8a2b943128641078e29e4689957b0be617c450288a7125e23e473f8361037a173c42342a580ce087405a832920462bfc57e80370f4e0c94161827717725bdc43e81a92d2a22341d98c6f248616d4600884111a2178c5028c230b061a4465283af2e36209413482a3170a081c84b873484ef1e9c16180b506522bc402385bd111a1ca44ef810b251e477456680ef0382023413ad3e5019e495a136c2a10495019e05a832900ce3e52135c53b0f662892117c7a7016a0ca444083250b76223426e81a91dea3a6c81180770ffa045c1d08e1080cf1e9c05a8329041e2bc40d49023103e019c44083250b76223474d8ef50b5e234403b87fd1c22204c060c3a1022d019e44080b506523fbc4408bb90949) (ReplayFast.packedGroup 6 0x1434196cb9b0dfe2d5216bc4d3134d09be02085d883ef13fc59f412f8a2e2b0c26d912f121d024e1a18db6808320240208093025e07dc86486111ae6472c13780d919c507de30885832192203c5fe82d701b211142518ce316be4942097c093101604bc0fb845b013104be85b88710c2204bc2a78697034a067c67185c70a5a12da0fbc80b0132024c86480d919c649441b780bf101e496c7e181fb219652a45be8b510dfe23fa049c041101a024a082c3431035024e3088041020a496c85c90c90b06118406c80cf00960d0c0498366820b15c419680410c22203c7fb90c90e66160c06780d90d7211c40fb9277038e08dc08283f7033e26ba196d25b101e42dc405832d140e11d2196c6cf19b22e043fc85b52bbd09a640c9446844f133c8b88c7916fd07ee19681fa80832024308925b044e0104438880f025e153c34b81a5033e338c9288583074e3914134827308c24324a2987e7019e2b140e340419016026430880410b0a089c05f851e8083202c04c80411e611066070819f021d0106405925b0046184457b880f1b8a42dc20d8a071226161405f90530081089e4058099044e202c5e2925b1016184457b8585101e496c6e28871004602fc06c8ce324a20dbc72288ff05da1bb448787e318ea3f72113c571101618442c280bf24b6008c4078dc5044e2bfc5a68b6317962cd43809336844f18444078f0924b610642c18585017e008c113873308e21bb47068a812796189436f85532afa168a113cdc500461b3c57b82271659106640584188a473314b5044198c22148c5e2925b00461ccc37690b71c1a1062291d25b00461b3c3fc89e118ea2f1420c90b68a3f496c7fc8023178a2bdc4078dc51e122cb428f8a07122633641768371275e2fd45a0451fa87a143eb7593ca89ff2e9c1dd8b2687df0fbc1d144d997960eec59744cf979645c45c1407180e2004a265d69f278d132682c8b4488ff13f428f447588362f1221cc6ed12e61b3a20dcb81276245c220cd42917010c567408cc30e2e0c521dec32b27390d7e429851685cf06a463742d1a79e5c3cb3942a19c5e336445f86af05ba1fe214dc6291f0109ee04f80c884af0ef41684227883223fa10ec7f106be175205ac4db09f61cac6f940798b6a2c7a038cc97216d019e3018b5324b20b043a8847f086d00de2f68ce68047019c09b801180ce004410e84b48023019c1708067002211dc05a845f0a0e21e4010c63300c100465d182a10f4e01c416180b500ce00dc19288790022202c25a8475085609ec54796f706de00844418023265a15342a3924303ca1204379869908be13ec03989b318d224741d9858d058e152c1138257126224cc49a8e2f117e23944ff8d610ab611cc14d80790f0a0b9a14dc5670b1a106c21c815f0c72006414d8735099e425c8a285d68873249445b8e31119e039a20dc1250242173c4b0882b0e8a22a212bc45f09f601cc4d98c69123a152c30d942d024a08c417387350f0a137c45b8439119e24940738e30844f15a4093841a80475bdc54782c32cf21e4488f864d07b20e642d392e925d653b401187d3044d0086b7b887d035211d4161871d1e160464a8a82572cf2447cb8d83990b4e123401084a284f7019c008887904f602d225cc3cd0f0a07bc7d041198e3a046213dc555101612d413d845e88eb0b0c388830908bb3ebc0cd8f4f1cf9104e24f86e086131c4416196f71fae095c883911f193d0b96439841326920fec41c970b25310a863d3807100ce117c01b80b5064a00f4150824b0aaa219c4398879096a0aa613d8098854b01cc719427b903213ecb6581e4837f1ca44a0900700d6068c08b419d833a160201fcc63009606a44348ef5007e04546f2815b0c1219442a48f66807f06a477a81bf007d01c603380710cd508d608580770e2e012c0d482a91d3501c60388010837f056c253407180ce087425a8475006e06fc03887231a1e132a038c07100ce087441d823508e906fe0388067043a20ec23a81bf046b103c03b830908ed06fe038821d08ea019c05a87a7064a06fc03b80b70bd506fe25a84c708be10ac3bc827a80e3019c10e84b5098e20ec23a84a9016a117c163854b00e2163403b840f08561a8c4c18779110220fc5038a051b16329403990a3076245d44538897115623e44ab898b12a60a942aa85f50da20b94171845d0fda157452a81ed037e1b6c11a807d091111764bc88bf08ba15fa152c6690b8901c6033821d096a20ec23a804b0f4e0c9423b84c903523a6c6f28185030e0a942f195050d1e152425c840f0e2e01c492f806b0216132e44085ed03c912e623a8067043a12d4263845f0a9602d43d38325016e260c21588810ab217b45558224854b11d426483250f4e019c10e84b5098e117c05a84b90e72100c05b842b0ef20a9225cc06708ee087425c80b48993019c23b821d096a131c23a80b50aaa0d644c188830e72148c25cc67b03c9129e0258cf72bd1129643a81bd2d723c042a48c8488eb087406e4441a5c2160a181c5b709010b9e75486d50da607bc26c424994de440c44740dd9746019c25a84c7016a117c163854b006e1e9c43c80dd0cd20b9c3bb8d5f0ef21e043bf842b0306092444187390606163440c84fb078e01cc1bb87df257a2814abd816d13f10c0e24084b5098e1ce41fe847706060792124c70b0882))) (q (q (ReplayFast.packedGroup 6 0x177a23cc0412e1a11e21d3c3252b450106405809910162f145898b4500e20104265875d0a5a42dc4078f0910e2001c1d38dc50b8a1fe43768b6f0ab616ec2ed8d9115b2281c48988bf0d961afcb0c8b2a8bb71ddc30a8b5a8b8b278c676871d0d7e2cb47c28af6874f01c469d804196260104195814a808314b4988880f1e12010400390b70b8a293c2dd87f90ab638d41d38b1e8b8b17144f1452d901e3c2402080710a5a2f122e7cdc500463f820a6d199029914b685b800702962c4c3db832b0b9e1fe437685970a59173e19586c713c6278463a8c1d2df217143f7814c8b8b2dbc2ad962b12d117068ed8af28a5b2a9411e414da2f22a2a020c80b00e2053426580411789132e69d80228083132c038814d101e3c243ae8871000e01042a7871b0c2a1fac3bb96a5054e0a5c56c8019141614b4451889d1872380a265c071029a001c264c75d10e23b6c2a786151536441c7348dce829b2f1403880410a9e21c400384c900462d1423c84cb13c2053463a8605101e44cc9e3414d8046278463a943d0a4618cc31b8a3316ca2c245bf855b07820532265c5c1149d11e60208071000e1c3c2a788710996012c01c9107099a12443f0876308f1132e387854f009600e40cf84cd0922245c34b44c980e201044078f090992052c00384cb1082281c66c8a4f0b820cac09845c18ff216bc7f48bb489971ca42a788710eee1f8421e8ce289932a642a788710e1e25ec00c804b069e067caf081159cd20452038c80b0132132426580710b3303dc7c5889f1099162e0258e848993202c4078f090996132435180710b02162c5e280231b8a4dac4208a07140a244c66c892f0ff2118c5df8c7916862c445958d911a9a0dc4330458b80e230a426445818e122b221f3d22307ce3d022aec1fb0a6915260038b6e899715c440584ca8a874c4c506453b8c82168228fc51f0a761e8cb8d453b8a3e22c466e451f892e410c28f450f8dda2b241d1450d965e292c58a959f059e4664286440b8816257c203450d94e625a2267c1050c450e9611483a4812b258445988a9012a11646cb408597ea278c6768ce511663d4c6b880851c8d02be2cc80ae8993202c0388007101e133c04c8bc5099214345a2853b15ee143c596453b8eee4dac29bc4972b6e147eb8d8c128a1f07ec91f44c98992143603b83a289932cb49d8850d13c231d428784c88a1b2dbc3fc8d59112113fe2ac88bf058e041426d44cf8132132e003937a80e3202c03844b7890212ae2d68472894731d460e8ccf29fe5be45658e128913120423ac5ad08ed0fde1958e4e87db16ec5ac43a592de1f221bac80d16090c863348bf885470c2cb328968850f434c5ae40a78e1658848fa82a30f3101c6003886e809f1c045ad40419db6001e40580991012001a009c70b1d15001e02780130082001c59b4041802601044284013809e004c3ae8e05101e01c400980a7008242dc9f7804f0eba496c020882f050e243c4f087f910d61bb47bd8d4c850f496c020804f050e18a463a884a850f20bca368b2711ae0dc43fc871d13c627846768c7505d6132c0e494f081a70b2c1434071809e01c4009c04f1306004a053c04f2546004c3ae8aa90e0a2b6c5698e4b147239ac06940718eba496c02088008027496c020882f009e1a8c2b680131016203c59683bb06420b241b88b9f00e2281c5028a0b122624bc4518d4d05da26245f3836119e606c40e880a711da23240644321a4b601045f9427d824a5402137c2c914de2a1c47e8375115505f62de8488825f01dc43f404f9012013a042c37f012900466318325002202146bc404f825e203c0be8bb324b65a6c4318aff166a2d341b88041009e278c67682ed017e10746a681cb073e004c3db8ba714ae09bc2c2860b251e0fb2137c0410bb505f62b8880f025e496c020882f02fa42dc190827d16820e945038cd90ff21bc413743a5a90a2a0213ed25b008204bc407817d216e0c841fb882f0ada0e945038a051416244c66c892f11461fe41d382c907760dc46a68be729560bb41b0827d21e23f2c46043a796521bc403b8b2a874b496c020812f101e05f485b8321074e202c1d2446188fa146a1fbc82f15e62a7c5038cd90ff21bc442f43a7905e2e6c5939059140e33643fc8bf50de22e849478b9c864320bc3128629182651b459f8b9b164e2bc40fb8b9d0de21a643fc89e3125e25a42e88be684df01dc5a140af895602ba0bec041008d04be020812f27de1072097c80f04de496c02090b7074e145c240840309f61554097832500225c345fe80f71f1610ac23e85290c4235bc37986990312281c6bd8320825f496c22f84fb0592145c1b880410aaa16342b6812f17fa03dc7c585290c4205f4a7d80bf05da5adc487412f8c52145c27d83bb08be0dc454084db025e281c5028a0b1982363c55f88a3014a09ec7e68706874f01041af856d24b6010440790b708b620bc1fb83a704de118458f8d6f140e5c3466c8dbd2bae1fe2230d25b0082203c85b882f07ee16f41d3445b905e0fdc1d38dc51e122a045038a051416244c6c78cd9125e228c1af87f910d616f432e8ae916ae2c141cf837117ce52ac17690f11d82412c15743f7905e18a451d946d167e2e6c5938af103ee0cb41b887f913c627844f6892f18ea228c1b194ab080e049c2e88a67141a3c9a1d3cb3f164e) (ReplayFast.packedGroup 6 0x18665de869914ae1fe44f18ce5194a01cc2bc945b09d20ec459a88a714aa25a416383e71635184630183050ff2278c4f489e119b233946528579136e31d460e8d3f09d20ec42fa8699232e53f450b88af116a23d4b8081f11cc211f401c45f58b1a153c394804b00721714266848f1622245c00293cf168511860038bd11776001c34c86f114a6163430187f913c627a44f08579136e31d460e8a1708c225a42ad855f14c619047c58b192e0217d2230c0070d32285c16482c708c22ccc58c89f501ee2d2cb7c85208b83098c30183050972170437894368c072ebc0fd45c1a43a153c3fc89e313d2278466c8ce5194a26dc63a8d3f09d250dc34c9197142e2a5444e887d03520074b3482108973001c04e4461858e118401c44378a9e473434b8e0f2e35098e647800715e62bfc18285c115ea137457e8a1b101a008c57187f90972278c4f08cd9194a465c63a8af703ca17b42ad8a2923da098c21b8d7d0e26229a21bc00714362bf45738df9158d066643e93090586007439b8ee90eee59e40cc899e860b10dc2838437060a154e2d28098860b001c21b841d08e6117c25a84770b5a120418280990f1a007444e865b233a0792182c007086e11cc23b85ad09021c3c2ac841d096a1b1c3db85530f1a07946ff85ed0c660c140af8e5f0cb2252c5144553813210de21b881116de10dc13890230f2a205440883190b763b6c43d94f70c9642040398b050b460ecc48e8dee894b01cc596427190ca1e54408870f0a9e190c3f487e10c9e09c44d5868c886f001c21b8aeb16d62dd42528553251e2d3c37f85ff8ff217964f18073211e2dba2a9c007086e2bac5ba8b77145e3b6c3878b6f0f1a46cc00e8b07113a232c43b44378aa6169400385af086e12942a9878d1db602745be8b89146646cc00e8131113a0edc1638381000a15f42b98d11117e1a9c65445a58f1a1c44ad28db9065115c659d8557800a2c222a9d37b251e21ba290c6410b4512960fd82e5004510d61a18434886f16bc2dd8aed251e2ba221ac9bb106d10ce37f8b4e872319046094221872208821fac207182a2d1218cc00717850c560038b411762081c60a42e590fa0b0c19e83df108909b619f803c82033ec45b740ad8d3a1aba003c0070ae202b4080880b04da1d34a23426d8ae204040234159862a1762080c0ad086612942908007058621cc0ac835504da040418c800702020fd485b880f101221cc9a4862105ca168421b8d23106a160a080c00710e610bc21a8c85106a160c2c284fd02021f9c89085a48a43129400380ad10e605641368ed50ae109b6297826c894b02b400381a902b20d54509911b1e350f7e0d083df086910ce00380ad058621cc3888aa50b2e006407881891c39088620f8432815b15c440480ad1e6106f670f8ed4815b202c0de80ad272506f60de880b1306088223fc56b1ea5112e0e28b8e88831c5c670441181da3b520dec1bd015a001c1ceccdf008d06f67ae81bd1e950e4e2de8b56837b202c00381bd01da088605691ce837b203c05680231b8a2fd44f189e118ea30740de880b150a18a485b41bd961a2c9c0239199078e30642c6840c822f5bcc58041158e2e0422056c80b178a04540568393000e04a43448f411db504560568393000e21d431181a906aa04540de86970d2208842908723022d06f600396b9106606f2110c00706aa06a4311839310ea1a5c34885570a421d9c2a98c5925c21b0c1108cf710b504560038355035221d476d85e5009604521c9c00710ea184485c85830aae11c42ff40ad901602b41c984a51f16001c094971a872718440038875035210442208f1a815b202c22580ad26220e8c003839d00461fe44f1863f06de0e4c57b8dc500e22dba1cec007073a18fa225c44b0c22001c43a847f0c32321431f444b9016001c43a84a5216e203c5ef8602815b202c22580230c5e12942c6880f216e18545968b6f0ff216ec2ad89e313c2194463a8c1d2a9e02b4589465180ee2d5a31fc007082206f2252c007094a3b6a317c44b0046001c43a8611216e203c30186150ff21f6431290ee8c07008c3018a0719b21fe477e86ce8c4f431c5b885bb00ee2d72225c007073a112a311c007073a38e205bc355016d143e28786ce8c3706a496f8f408897112c0de46158dda2b2436744a588221292305c55b1dd918163198b508c0751dc542447f8b0611fc78045ff8ece3c6a155c3b51aa210140ca82ab11c517d6466896101ce367a2edcf891dee25a2003c809000d0cde19b941c8a7f306c29f4549a7ce0cac9de452d8f1a479a265d19917f1132606682f8860f29cc18340079016001a017c02f005600b46f38a1a800f001c04c4041967e235421082f71619001e003939310160264405804088f30b241b8910f1a99106ea118b2b15ea2a2c4208297850652aa020c041178901c6676954912d101065a2807110e2106c3ae804108f2203c0038549099216bc2dd85db1702132c376886f0a9e18543f596a5052e2dcc00c44cb8d0a14b2264c0711a76106a23cc007108a1734264441b901e42dc23c804100e2001c2658b6f0836580c2d785c50de216645be45c596fe16664918f408837156c988841b0b7614b44f18af71e4e2cb2296c7f903f61664574441b8ab6106c50388bf0b5e52a2265c04100e2001c5b784cb075a0ce418c44cb946e)) (q (ReplayFast.packedGroup 6 0x2dac575801b16e2532459c808500465c345b285b505522d3a042c00716ea2bac2f28bf480e3001c00d8071010a28fc5d88af3175a2d0412681fb012a0e8c5d48ca90ff217ec2f685fd13c627a44f08cd915a232944db8c7515060014a6f8203013b2a4c4548a1704ca23c435081f0812b2eb404a8701060902560038bb10ff2186c4f14085803601c404e83a3010a318c81181fb0ff2278c65280950bda5bd46ef8b46812b001c631855b17922eec5a58699231a2162042c007074638440fd87f913c627a44f08cd919ca26dc63a8d3f010a0254a64951f1699025665284e9168e2f2c5db91970d32285c54a4085800e0e8c70881fb0ff2278c6728d3f13c231d44f489b726e22f245e88bbb012a31c4420869929be285c1e083c501090276038801b01ba408c13b80070b7602741888b6081bb006c03880dd04c609de13b86cf0df601dc8634277800e07ec3fc85bb13c6329413b94c91bbe2cdc44e8ebb072109de2d78b4717060a1cb7a839084c7001c03880dd03f61b1c00d889317922f445a587f913c627842bc8c75183a53fc1318b1919ea384cb808ccf1595098e0038bc30972147c74f40dd80e203741928023106e15ba06ec00715fa006c57c8ddf0bda16bc6d08aec80e3001c00d807118c603745d8826310220fb4988934f006d098e0038bb118c617b4408934f0456001c5d88db50b5e18545be40dd800e01c4434801b04c603741928023102220541f081a92ce64b7c21882bd0c9e02ec1d7815d82ba1eba131c07101ba08ae19290d700450376038881118c6006c18c85ed1bbe2efa038c27721b2001c13b822b00e2006c76d8263255a037213bc007003608ac1d1807107fa19a425483070ff2098c4f189e913c228fc5d88bad17662ea465289d118ea0ec48519175291631e4454883f02e601f451e95650b5e1f24896827680fb01f43b483a4860f001c00d822b004614bcb434263800e0e8c1fe87f913c6339469f809500e616bcaba967513ea55ac30c82c70ff2278c65283b109d2278460e8c7513d226dc4e8970122f224245db873922ea22a4557822d0f89025600383a30ff2278c6728d3f13c231d44f489b719da4dc45e48bd1177631c442095ef107e1a6489a805f02e6145404a83071f9224fa115c26321b2001c131801b045603742b7d70d0bbd08ae00d82630d9e01c43fc89e3194a1704039828710f61ce4115426389520aa413183058b5e19445be42a99376008a131c077000e16bc00d809d218e377c2f6907280e3001c00d8e11191e01c401185af0a5e2bb2038c00715e62bf400d8af91bbe17b41c884dc8037001c00d807104c6145c1ad809884c701c400d855508e60c0c00d8507000e006c22f8071096a155420e81010552136a086c9bb01d6043200dc07100363b52102c00726b1006e038801b105e008c080ca1906b1006e003807100362da45758b6b16ea0d640808b7718c6204494785e9040e08145b64101800e0d645ba8b69145e04045b686f10ff2278c4f489e1194a01cc4db8c75183a13a47738895148222d4b808683160e27d459c410182020d6200dc071260e001c0388fef04c60d642dc93bd174a0e0400d8ba718c64a3c2f68b9d0de232a200dc0070b7228ec5d293bd06b201dc17b8b9d27ce1a64163801b0589098e0388fef04c616e45ce830510224e4a182c0070d321bc42dc8a3b174a0d6497387f913c627a44f08ca5136e31d460e8a1909d20ec450b93e72dfe22d2131c59f00e3098c2398071004618fc24085ad101a11da038c26308060c14215869908e6117c31f84810b5a11dc038856f058e203426d407188e612042d6847708561a6422f887d0ae65bdc91483b306de01c448e8643017e0bb448788bb0ab604da321d2631f36038418684da8ae70b2416384fb13ea136a2b7c00708be12d428b865900360bb4a97890f0ade22ea00dc57d0ae6006a31fc0070c7e0c14131840308561a6423984b50c86197e07593088c87196440e81368c7f098c22f82c905c1188e00e9679013103ae161835501d517161c485fd018a54ba230c387039a36fa131c30504c62dac2308b6d15d63b6c2e2860383f617fe956802288c3098c575830508c22dac5b685c5800e1bc42ff8b7488c3180c575426d871232a40a388fe84c7001c182826318c62044988826d1762081c01b83eda0460b2440a8b2884db098c408886f060a098c408931118c6156c811826d0bda081c1f686f11b820b1c2d785c516210fb6131826d18c617b440882072046180c6da426d800e3c8c131c3ed21b2001c1f68bb117660c145d48a3f04c6153c13686ed08c2012c01c84cd091e245c9e78b410c4624742cc8b0f154618be2b982c48c47001c5d8861b994a01cc18a85f590322ca2230c3ed26d109b60038bb1147e16bc5be86030ff2278c66c8ca500e62ca41368b0f000a2d0443e932103521904b8d8a2906de449a136c007176209b407b8b412dea14821f6c30504c61184b018edb0b820fb42fa87f903f6008c308c87d0c3517d676d89e313d2278403989b718ea30742dd887b16c632941d884e92c06339469f8699142e22d4b8083e7160917060038e9e88c3098c182854f0b82163423086110dda1bc402580390b8a2ef452185f5099a123c5888913089a245c9e78b43155a0c9c35586a70ae61aca308c30504c6170423086030c22) (ReplayFast.packedGroup 6 0x1458243078e2231d41838c1503cd0c1e36382072366520c31286330aae42ea0e9c0c5009a074c1838ba1008e0454b28430785861c440e989e3194a011c183830f1d5e424c9f4430f8e6e117410343079f6209de103833a83a7278c65280731a860b0c43e814f104a0dbca4c414f8e221cdc103878d1fad0316003804d00362f240a78b4b04ee1fe437f8b61018a4a3c47b40c5800e1c4407c8b870c6610d402581d316320314660846b01c21c7c0354277800e2d2c5e489e1060e2e1c13b86ff1b0a2d8213bc71104ed0c1e003897d18ea1584319916322e21ddc1d98cf503fe5b04191847d2dd1053e0038bc925362c6400d814f04b72e947bf8007021a2f220a7c0071792096c0a7920d0ea22f0a0a7c00717921c441328b610b6a2e1ca8c814e84ef09dc146c62501e109de00387f913c231d47c08d470eee46d458c40f98e22153ca9896bd01f214da12dc00705861c4443e93091fae1fac5b08777220e1bfc3ea87f918ee2cca12cd28f008d07ce2d98ba68373001ca5f40c58e1e45aa026c0070d8e2bf450d8af315fe0314571804d204e065e6ef873917ea278c65288250292278463a920113d2274437d922d0be206e445481972df208ba0dccddf0be22fd44f08c75240230744f489d113c6253439c86fb04be096c61987c50fda1fbc34d9199045e22dc4b28a0d11e61344b32830b061e20f4796404d809a409a0a6c54f0e22012c0e984cd08d65082042c3b31d9101360038af9018a2bcc57e814d009a1bfc57481b903e62814652808483e72b9c5718aff0a465bac6a341b9800e2bcc37f8ae9018a05346628aff15fa081c3528fb115da29b440c8dc4809b001c6628ae715c62bfc50d8afd0d8e1fe44f189e1194a31d460e947b0a46351c420804d0c4a23d42d180e124120c3414681b903e5053638880c515c62bfc57982c3029a096437f810d15d103e662b80f9220d09968df8b490039096600383fd14362bf436387f91b6a278c1a685f10be6329443e8825032e093c84f8ae515ee1e340cd87e900d608862a381a70441065e3fc89e1183a31d44f18ce5115224dc47882cf078e020c8bc89c903e5053600382c307fa1c440628ae315fe2bcc50d8afd0e6e081c3a18e7d0f1a14c47eb8af1069a18a40a686ff15d204542d4414d8ff232a44f089eb18ea269453c8677028229da09ac1e5040d03561e3814c818b001c57f8af315fa006c2b680c50e72377c5fa89e313d227846728ca513a231d44128149032e03543dd940a81ab001c57e8739104a1bec50d802715ca437409a80d5230a297c4214135800e009c57290dd15fa0de41fe81490e72286c60487cb137604d45744197800e278463a89e913a2278c65286fb14362bf44ba85f115ca009c573947b29fe5be4454822e818b2be48d98af6810b20940038afd1b5a502a038c1490d5e50ec12f899880670aec00c401b800e006c038840308be131c042840f074600cc0118007096a11cc63185ed080610ac34c8739104627e47178ccd05ba1cb429c4033898e001c25a847318c617b421586990e72117c4d6882313f238bc6668033102a1b02042c071010a11cc2aa85b70b3e1202042c085018a008c038801b08e6117c26780dd89025c3423a40c580e2008c23989bb090202643da8474810b01c42838007003601c426380850d9e1074239845f080612d40628a0501ba27e44f98913032e1964132839108ee096427f42658a2e107436384c70ab6254408284db0cb6128a0cbc403098e1b3c0628a0501ba27e4489891d0a96065c1c884770ab233244dd84db058e466490088bf12c21a9c2a14197800e1b3c20184b5098e1ce42f689bb09b60264287867b08ed037600384b50e72152c1d88c170fbe47b4132851709f60e44013847709b639dc664920112c1031600384b50e72152c6528ced00e60ec42748c1722ea47b427d8517114e0e44013847709b61564163896914fe1a9c9894085800e01c420e8403096a006c263873908e6117c2a58085128a273450280dd0a2e196460b8dbf13f2072c0e68e2f12f203140bad4ff077208ba062ca6302ea17f406285c50afe0b34229888a82eb38ec4548a8d08b2065a06ec007010a28144e6891d00e2107420184b50036131c39c847308be152c06e89f91c5e25e413b817509b60b1c8cc92010b8a08bc4548a8d0bf611642af8197818615fa0bac00700e2100c22f84730036131c04280dd13e624b44fc841d096a1ce40ba87bb0d8202fc0d48f9b1fca12220bac007032e12d422f873904ee38bc0ba4197800e12d439c845f018a009c3604175800e0ff450289cd0cd212d439c845f004e13ec360837721ba02fc0618a8d24c6237c11780e1032e1c541e5812502e9037600384b50e7247b406e4305858e4664900822e84ef0e1c0e68c4684cb13a48ba88a8845f25841168cf121f9037600384b50fbe08ba042c00700e2100c25a801b098e1ce4239845f194a01cc8f6822e80e3001c00d807101ba02145b48aeb16d62dd45b88d1d2992318c59c85e90b7a377c5a783590a5e008a042c071010a4c1a131c55b0bb5021600d80dd00e20214131882f00463b54297835884c7001c1318c632669098e2f68ddf25f503760388359012b01dc76a4085800e275c038c007003601c45758b7516e2241c0428b6d1a3a3a8c59080730ef90216003807116ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc0388bd11766532437d87391bbe2fd45a689e313d227846728ca500e6274460e90a3104a2cd41c480c509d613bca1d90fd0f961ad43f7828304fe009c1568b1b12060c2c6ca893b02de0f4a062c00717a22fd44f18073166a329485189e1183a27a44e88a570df653245a687390d8e009c58d82c7018a3e7c3e240c5915e271c7718aaf1d661e2a038c02f009a03140a6807102c2096c37681d30cb9058600d804d005e03140a680710ada532437d87391bbe2fd44f189e913c23394652807313a231d460e9345214620941c48161060a4e1c2de88af11522c7c59b890b004e0ac458287cb0cda0852182d0a30e721beca6493e9167e302401390fd0f962c343c0877f05625c04675425b8ff204264f18073021101c606281e5003615b4026802f018a05343348bab000e1edc9a794c90df6377c5fa89e313d227846728ca500e6274463a8c1d268a428c99180711a621fbc2758b4521fa1f2c12d87810efe0ac48cc8cea829b031407c412b800e2d2c59993b308f10316017804d018a04ac0a68b9b0b7a05845ab414da9921bec39c8ddf17ea09442f485f313c627a44f08a3b167e32944e88c75183a428c9f488a9004e0c14586412b800e031401787b711262e9414d87771efe001c6a48f48818b00bc3db804d02561b3c3fc89e3029a01cc062811c823f0e3c3e440c5805e1edc09586cf029a094402687f913c632948518ee500e6278460e8c7513d22744672866929921ce406291bd0b6a22a448282b10f8a08b4b80914b04b60a5c3da811e852f2c8c0138b0884b72cb40138b1284a31cfc2f88db4829b001c01787b702561b3c3fc89e1183a31d40268b61029a2d2c2da8b8704a20f046a38f991ffd09460038b872e1a2c620a6c007005e1edc09586cf0ff22d8418c89e10b6a2e1c3da8b1920fa1d92095c669005e01342548717025603140798ac9168228fc01787b7009a1b1c5be8633020a2c3ca2e80050782282c48988a30301031637d80c48257001c38b802f17622fd44f08c7501e604ac5648b868257001c8b191710eee48dc67a40f38e2e03ca08ecd93165103163fc89e3194a428c77289e913a2339491694c90e72377c8de85f1115e22a4485896d0a7a43f425687ca805f0314017811d175a04ac5cd825b17ad04ae0958b570e2216d40b48b7c8257053400d411d825604745d089112ca1058608a8046823b001c5e4804d023a2d1c1c0802f02c21b3c3fc89e3194a07949914161805e04745a3804d0d8e0e445c187bb000e2f2459784d900e605846fb8ccf128a39d414b83f88257001c08e802f0256094425e82590e22011c9ef80f1093e394432942f3967e2c341e08a8284a31eec12842af82a60b1c8b68381182a2ad48c989f913e602946c7817198ea0f046a38841199e05c42ca89be84a3006ca05814d03ca081c41289f919b21fe437f8b5a82570134017811d0f76015e0038b4b14a62ccc9d982c906e205846fb9059199e04aca5583b9080e0a0c56e8903055e014c02b8989201a0942132c3c10301096e9478392823b00bc026811d04b6099402382f3069a1fe2132c71104ca0c560788aa50ca5099608e804684b7001c026802f023a096a0f3c3c70106333c4e48aca823b04740f3826505e7278c03987bb165d09963fc82358dda08d208ec1e70036053c300887d023a5bdc87789f30766331a0f3c007003618045e4871104ca04340b4c64101e1043600393ea82131eec59440ff83ca2efa07cc0071f7500be026802f176603e407f8b9b008e16f432840ff96822eb407f85a5062a3294111970d161d03fe0038bb1049a2d045d68b7d0ac218cc07f87f902d2001c5d88a3f0d8e12a438189bd086a23a4587958907822a9cabd826115ad03fe4f189e1194a31d418a91b328b903e60178bad0e2203e45cd804702120e4a07cc0f916fa16945d540f9821a05a2017c02f018b2f2c0318bc4805f0134062802f0ff21bb437f80ff01f2011c0e98b55166e17a4b868d252aa62c120e9c109008d03e607f802f0ff2031402680f90d9e18545a3838117061584319810524362c54abd86a51e3903e601787f90dfe006c07c80ff005e1fe437f80c5009a074c5a88a2b166e1584319838103ce55ec1d983c12262054a0f3c2070d4a46cc553815283a703fc01787f90dda031402681e705e630544f98c7507ea46cc0e943f5970218cc21a943c85e70314026802f0ff21bb407f81e70702006c2b682070e8a1d0c35591b303a627cc4878ee50c2e0bac17988ab059a413a0e9c6c718ea3074b7c8d2b22e22a2c2128b0881ff00bc3fc86ff0dda031400d81d3008e03fc1a6c0770d9d03fe161810916aa0c3c6e1835501e24f7c3bb8529093a36e407f862083a71fe437f86ed03a608d636780f380360d540858e9b009608d4b4180f30a8200620e9c14f03a6006c07cc0f90b4a2d6a0e9c11d13e631d40e98b5106771aa48b841d390fa0b0c00e930904ca1ddc883805b1082068470d411d90fa20941b79228805f0314026801b0ada278c4f08cd9194a01cc0e9833b005e04748d98047251e206422d433b965e2d1c1c0830790324c8a017cca5005e16941fa402f99da329401786ff060e28ac18891b316b50c1e19d8c15144e0c1a19dc20723660c1c0158a27064e287a017cced194a33940178307067646cc1fa433b862216d42b84311966e) (ReplayFast.packedGroup 6 0x1fe40bec34d13c505ae3a185f71b69016637887f913c61a646728ca504be00bc69f89e118ea27a44db894d015e006c2b69197142e53f40ce8ee7121222ac02c88970c623b84479895b12ce210c0b580470b1a09d4147856b03e2398421f817c851f159c2f484d10bad09d605786f10ff200bc4f18ce51a7e1a64652825f00e6278463a89e9136e067477389090c623b8402383fd12d20a3c42183b30f7609d2147c5e90e1909d67bb8dc4833b1bc43fc89e300e6112209ec5f90c52159c2eb867709a216f429f410b815e2bc400186f1005e1fe44f18ce51a7e3294058810b215217e44028ae482172bc457f86f10d321fe44f18ce5194a097c4f08c7513d226dc484918b1ba5000e05880af005e006c5de80470006278c3fc83550dda580c161917f23ba06740858acd038209d2001c01b0ada00bc0578af5194a13a45218b9d270e3b9c09e8ced1156000c03987bb1655000e0018a6e827b006c01780af15ea011c5ce813d0dda044eb0180ef858614bc1aa89df23ba012c07781f5022504f652187b70ff2278c4f08ca500e64e1c77384e9165622a44e187bb18ea18a42f4828f0a2502c600387b7015e00bc00d8afd17762f4402382df027a1eec00386f10ff2278c4f489b713c231d402f8699142e2e940588ee113ea2c6209ec00717761bc43fc89e319ca33b416f87f1247227a44db89e118ea017c34c8a17183a24bc5d28b33231622b403f88d912020e4458c93c101063da464b81ed02790e460038bbb0de21fe44f08c750d3227a44db8a1700be2e948c588ad13c60b7c2c687b70ada0bfc058856b071f413428d40b18ace02c216fc00717761bc43fc89e30d323c9c42e42ad8b363982057c38f003600bc057902329ba1bc4334856d055a205488b86f119ca01cc69f8b2f0de20b7a1c7c02f015e53743788811071e0ab4103881528161b121c7c0af03520d54b7b84bb2a66193c2a38f6685af178c9e742ad800e3c8c057427f902a2caa057c0070cd200bc00d856d015e09fc1d18e110ff2278c6728d3f055a0b7c16b8bca85bf1a643fc89e3194a13a467287391bbe0b7c66688252876072c0a48ac11a610b5e00382ad07461fe44f180732aea10ecb6e42ad800e0e8c3fc89e300e62774aba427f815e00bc13f82ad0de21fe44f18ce51a7e0b5c1c4caff069b01cc96e42d78de21fe44f187b705ae05dc57380730f762c720bbc6f10ff2278463a89e9136e017c4f191970d323394652825f13da228c1a68a7d078a28040bb840a869b1bc434c8a1700be242403f83851216529c65442d78de21fe44f08c7513d226dc34c805f13c6465c6728ca504be0cec0e9914a855b00bc13f80af177a0ab45a1894515ea0e0450283b90f6e2ed440c841a855b00bc57a807313ba2caa13fc2ad03ca0d3457f8a5704fe1a6437882ad058621f4057801b0712247416b8b89042a2d8c956922903520b9cb7b82d1163637141b783b3166a3ffc18580e103da498c24680bf00d60bb41278915121e30b449688bb1ac209be2b3826e871301cc1688b34869b09fc37882ad015e00bc00d87f913c6339469f81e50de21a643fc89e319ca329412f89e118ea27a44db8a17069a3b9445a86390d52210a1a6c33b05a22b9212fc745104a097c357433b8de21fe44f08c7513d226dc4f1830506f65542182cca5213e1bc434c8a17232e22d44e991ac84ff09fc4f180af005e2bd400d807316560b4643e82d085af16d432f8b6285a348a41739242855b02bc103801b055a1bc46da87f90bc60e544f142ad805e2ed213fc02f0ff2197cb0140b1800e33b467286990de2294c44c88b71382034c4b4923914de072c8018c42815f001c0178bbb17a22bf400d8319015e1bc43fc89e118ea27a44db89e303ca001c5a586990de2285c02f892f19da2bf4b7c807f1202206409540af800e2eec37887f917a227a44db8319015e02c45e493710d1627da058c007042a2d840f280070f6e2eec34c86f10ff2278463a89e9136e285c02f8c1d13c633b467280b118861ac48d284f105a2001c5298899116e2704069827e8163001c3db894d19ca2eec34c86f114a6072c16888ad116e0ab446c8a6f00aa1154a1d89691e4e02c427386ac85a3001cb80880d16310ab600381cd039633945dd869914a6226445b89c114de1d244b482d701a5085643e843724924c22057c00717761bc434c87f913c231d45e889e9136e017c18c89e314a62e1c10a8bc926e227dc63c8f8102e602ba10ac007170e2eec37887f913c231d410a860104b642fa13fd2390e91096e00e93dd2cf10856003833b170d00ce43e96790fc21f8c2a3803283a71fe44f08c750e26229c1c29550829b15842b185650c02222c8e689e71939031699093cf05a248340e287510582514a04dc1e90dc900be0178811175600bc811809b17ea278c0a680c482df205458e41618592322204dc09b02c205bc48886ce82df00bc0238aa500a105860b7809b805e499c00d802f018a058437f902318c61e54408881510ca081c04d8dc503a627e410a8271163d085648986ed1a9e312405f86a70b0a161c45f920d0ac20afc3f187e90a9e45ccb688b5083a7366c4128991281505be062802f0ff2278c6528c631022081c757881527d1058681187f913c605360398811129103160038f23005d01c63ca88672a4900be00386c7009a)) (q (ReplayFast.packedGroup 6 0x1cc502884300c20ecc92784da888758b409495548153000c04c8819015110fe7178d610d5e1ab445581cb089e29bc06988be8153000c00d8403015210ac20e845f021213ec039891d0e224a6c89584db03d2020a187c2c30e220c3a003c007172510de0038b66807f001c01f4431800e198a207c0070c3d0fd6003860887db001c3fd435b800e0d6a1e2c00725ad022e003808a876f001c1db43af800e309a1d5c0070a490ea60038d40873f001c90b4395800e4dc21c9c00719e90e460038d80871f001c37e4389800e31121bfc0071d750df60039060869b001cb3a4317800e57420aac00702a90bd600395ee85bf001ca5e42cd800e5702147c0072bb90a06003956a84ef001c7084275800e3472135c00725a90936003840e8497001c9e04219800e4eca0f8c0071d31067600392ea8333001c7264191800e1dc209cc00714a5047600384c08217001c25e4109800e12d2075c00716c1032600383ae8163001c1d440af800e1dca054c099083a15542b68819000e1a6422f84b50a9613ec164807306ee26cc5028a1700be462c45b807f12c2231448080a9104a1b046df89f913e6401445f892d27b604e4a5d40a986ee0b243a280171dce17e44f9952f1a2224b409c93b8802f1d1417a4003800e000c5d88af3005e2ea400b8bad17f6278c039811c802f001c017800317522bcc5d8801718c620441f69311040e02a45a08c1513f2363c66c88bf0ff21584aeb8b7d015e324440a94f701c22ca46b48b0e815f001c631881107da4c445798bb1040e2d0460a89f9117e15845be8d8f12262ea45cd85e9290a205418b40a98006005c408802f26220fb400d80a9000e318c5d88811040e2df42b088bf13f202bc43385b516ae29d40d482e726421e7c3b940af800e2ec47578b9a8153001c017801700062bcc5d8801b102a2ca4039891d0152192c648921501c202bc3cd823c815f215468483b31ffe2c3a054cb9b0b7a2d5c39480ee802f000c5d5800301622df40578017176600bc5d4801b015225fc4f18a050ff2575c2a780390096084423e808f03ca18cc2b0945d0b3a2ffc070871e8163000c5d5801b0b1a000c0578b41002e19a45d9802f175215b405489e3140a1fe4a6f84d303ca1c4c4c385be8153001c0018bb101522bca057c0031756005c001802f1752006c05795d72612492412d40af800e000c5d880af16fa2ecc00b87f90b6a06645ab40af80062eac00b802f00062ea400d80af042a575a057c00700062ec457987f913c602a603985f4802f001c0018bb1176600bc5d48af31736005c5a0824d015217a46928ca9008e329405795d68153000c05440af800e2d045cd8bb1140a5214587942528b902a60f28baa802f011c0018b9b005e2ea400d80170dda03bcaeb4017800e0ff40018bb117661edc0178ba915e628fc3fc89e313c227ac6528c75134a3b9c5208017053618a42f48eaf18be1e1460684ed075619da00bc00700062ec43fc810915e5000e003802f003615b4057800318c6408c00b8bbb173a290c2f48ddf176e20449888d1f040e27e44ff8db51226228cb01804714421e744918b11058e37042b4856701522d0c1c0839f0af62ab43e0813f03960862054c86701d6092a02cc00710b1005e003800310221bc463180af0ff2278c13b8bc28007001c057802f00060e8c96a8e110ff2278c652801717762edc03989590f7655d200bc007005e000c1d180af0ff2278c6728d3f13c231d44f489b71c224b542928699142e005ca8f868300b2530c7c088410c4a4c6c7c58cf480b332942748ee71169005e00380af0006149401783a30ff2278463a89e9136e017c34c8a1713a2278c70892d507fa005ca618bc91f022104af7863111662264481895d00b20d7449f82c712d209ac9ab4059800e02bc017800307461fe44f489b713c231d42928699142e017c96a801b0ada384400b94c31f0218c4456862d05362f243fa88412aea0b7c1e3847e802f001c29283a30ff2278463a89e9136e278c6728d3f183a329496a807309d23b9caba89092e021d84ab54003800e02bc0178003002e2eec5ce8af5177a2d0c023838100b2580c0548a05290a2c44a228fd31a8d02a60038bbb194a01cc6928b2b0bd21eea02cc00717762d0c1c08b9d195237f46de8b10802f001c00180af005e006c37887f913c6339469f801707122f4200bc0070de21fe44f08c7513d226dc4f18ca519ca1a6400b8afd15e22b9c12f8683157a242200bc0070f6e01645d28b4b0152005c02340a98de21fe44f08c7513d226dc02f8699142e1a0c459890313da228c029837f03220a0200bc6f10ff2278463a89e9136e017c34c8a170d06258446189e319da33942b68017247236241be40178de21fe44f08c7513d226dc02f8699142e1a0c4b088c313c633b42b680a90016032400b40a98b1a1bc43fc89e118ea27a44db805f0d32285c4b088b7183a27ac4f180b10fe2042c1e0884101523ffa085c007071e2c62058c007115233944b482c7059a034c58c8a8d08a22ff4273847d088501663db80590de21fe44f18ca51dce05dc59f40598de21fe44f18ca50d32339412f89e118ea27a44db8cd91212016459f83c500b9016637887f913c6329434c8ce504be278463a89e9136e242403986832295000e0588003021601640ce41ef9dc607bc3c9419d8de2) (ReplayFast.packedGroup 6 0x3b52022c0e901221c145548a39008e4f7c1aa81a301b201140884091817a0534048851702ff0d6c04c409181d20b0c23985550e3a0d642db848106aa277c566804b020207041048091037e11b40bf414d817a4b9c05e814d04362e745788b3f14763e0c5b482f7161a09063178144843702f40a681ab8b724ef417b8aeb1f3a28bc5b68381160e0f0443b8dfd06ca1b3465441759f3a01cc590414d829a02f475185b92125053605e814d173a2bc47c18b2700e6278c3fc88d7089e0404586414d817a05d457b8b2d029a0c620bac0e9017a1d2c40088951f4e05362dc807316da278c3fc844f1daa040458340bd817a02a6074845f0aaa10740a6851705c2042403983bb140a33f4054414d883a0acc2aa814d01321d2c4ea85d8829b13ec04c871d0e962b6c28e844880bb2bdca1f805d168904b6803887e817b02f4023411998d6079205ec119021603a40a68bf301d20464085814d017a08847c140bd81d20464085814d27de03a408c810b029a05d412d886b035602f451d82f311ae3b6205ec819017a1cdc3dd862924e624e205ec14d08e211a438e8e4b29d20afc035812d017905d607481190216053438e8bfd15be11140ba414d8e3a11bc7fc96670eda0904800806b02fe086ca69411982322bc4137909482330464074871d1f06053423782218b7a03aa0a6d05106310466023826f01d20534110828308e2490c1aa8a3901b2068c172858502322ef45b185e30e6e1be46da42e586aa03640d1858502321f6c2f1860d0e6e0ecc4118db513e620a446b4283835603a2137d00701d10886803825b04422cb212dc07313c61fe446b85bd16c62d64122c44f16090886803871d0e96414435f8e4b15b611c40e48a392b0621ac8098d0a842b12944f1414d81d21d840a641ab8e3a05d6530954c829b06ac0ba814c83570b241bb804703562e2c07b8adf0bc63c4405f952e8357170c7fc80bf0bc654ba0bac71d16561be458f846f2c25053638e87f913c601cc596874b1a1e21aa074c0030a0e03a43db8003083a117c20181090a96053428b8659050505361228003029a000c94d84db048a21f411040e9800610ac02f841d08be100c084854b02ea136c16381ab0a2e196c43b8ad70d9a1aac42080e9182906ae001810908be107402f842b02ea136c22784fb058e091400d84030de6120434c809926121cdc08487bb042a096c2f181aa82eb0914001805f080610ac37984810132117c20e82250a9e1edc084854b00e60ddc502826f0a2e21f400e9309067a1ddc41f88410c4a0ecc1a8868c80bf000c20e805f05ca000c084845f0a2e131c201873908c219646df81cb182e27cc63a89ff114627ec4e8817511f60b84a7f83bb046643fa186c54f0e52012c10885411d6e4eb2172c0030a960424201845f083a017c28b86590f6e0a0e170826f859201cc1dd8945140a210c8d0884115ae0ee456e8283039a3faa0a6c4fb029a0262110c00308be091400d82c70586042403983c7123a0c2c18681e901c21b94173949929da498a02fc0030132206402f411b98ea25f4664904680bf000c084840308be1074137805f098e1ce423084770a9613ec16487df00e60ddc4fc89f3140a36fc4968cc9039607942b09171117e279c50688fb13b5017e0018477048a017c0f28633023608920a6c78d10fa0b0c38895250fd20884774411b88be042403082e509b5017e001847700360914201845f10fa10ac187805f05a213ea02fc10908c21a642a582c900e60ddc75f89b3140a36fc4fc89f3291e017c0e58e2f117e24b40a686ad0ac615942408455111e23f408d9010861f000c201842b08ee04243a2874303ca20642b086330d32117c084854b09f60f2416486450be629b43c189d284df000c04c8003083a100c137824d1032131c20e845f021213ec3ef87b513e641f426d426f86a60914001845f03ca100c11281090a9609bc2d2842a84df1a64164807306ee3afc4d98a051b7e27e44f98a1700be07340e58e2f117e24b4187943b04dd0d4e12280030806042439c84c70b4a000c084840303ca1d0c3a2845f08561a641a988190793117c084854b09f6179c1648d0b13f227cc0e588bf125a09ba1a9c403085604243a187450a9617cc00b82250d3201cc4d98a05142e017c4e991ad12c10c3e1648dc114de0d4a122c0030a0e026a08ac77719fd026e04d80030212117c08a83e50bd6145c20e905905c10456001845f02b2281408a41598792042208ac0030aaa026c2c68517083a117c17080a98d0604242a582c900e637dc1dd9059123a146421485d3013e26fa04dc0030152026c0c140ef876647fa04dc0a90006026c2f5845f003603bc201842b0132089437984810dda1074084844f19c2136a054c003013602a412682b30bd6107422f810909f6018426d833d02b103be170841d08be0424030929b09b5026e001809b049a03bc08a86ce81df000c201809b049a117c04c855501de08920f3c1fd0f460f5c122918081df042426387390fbe01cc4fc891d139a281471780ef0f6a3e3c6af8d67090103be20e810908761ce426d918b21ba079a04dc0030036100c05480ef0856107418782e10006117c0848073123a3afc4fc89131892072494d84db0136020a187c10901323ec418740ef8dda1b1c37980ef0901113e039891d054a1b3404144498212))) (q (q (ReplayFast.packedGroup 6 0x32a408389f90d9222fc2cc8dc4846f03a438d803315ed08562c680e9095219a411b82c900e60ddc6eb8d0b2a5e28144fc89fd039200b410a8315278e18e431b8bb5063701cc5029561116e25c446783770592420c2df90cd103a1a8412443158e3634ca11bc0e5042b0d5401e41a780ae01140d382151f86087c11b810c861f16d40754237a82201cc43689e3140a1fe411b828fa2da416437c8604846f21f478085470b8e43ba10ac1a700ae03a435187b7042a08dc50d8aff1f2a2bd45728ae915ce1be41dd87f913ca278c4f68a010be209f665288a31d8a47ea11bc1a7046e2ef47c38b3516c601cc37c9116846f08540d38057046e04e424c90b12d76086407582c90df21fe44f189e1125e31d4147827d225a558482c85d1024e176c45b4237842a069c022823710f609be5ed807313c61fe437c844f06e908dea058057008a03a42c280bf171a371478482ed2a5e243c6438c75125a2a042e585c909aa1fcc5958a23163a28745804215834e015c02280e910fa0854574949d0b0a160c7fb83311a4611c426f823715ed08560d38057008a03a410a80eb04de0ae62dd8f9c84df21f42c285831fee0cc4691847109be08dc18c4215808a069c02b80e9042a21ec03989e30ff21bb401990de842b21f407485831fee0cc4238801909be085211bc74b2cf21cd492293d8842b21f405581a9272e3a4434b95d9046e1f4c3768735042a1fe20d3c04501d228440d385350572069c02280e91422015c64180e914221c6c2a7820904de5aea104c0e9041250ac44e894526f60eec8d0874b2cf2469a15cd3cf0089069e02280e91422153c02b80d9034e2bfc7ca8ae515d62b9ca0585ed0776246415c91ea834f03a402280d91422015c0d38bbd1f0e2cd4b4d8b77169a502c03985ed103a279448e86cb1d6a166458d41a781d2011406c805701ca069c137c2c914221c6c2a78499216208647ce83710ab6071ca558407054e063434783190e9659e433f41c7928e250c66c88bf18ea1fe43648df6834f011402b80e901b203941648a11281601cc4f18a050ff2069c3129059107e2d0c59c86c91039069e38d854f0d1e06943b687a52bb21d7c03540e581d22844b5d8b2b14462c8458e855b028a166458040d98a9e21f48df868d034e5c6c3b682bb162d015e3dd80d9083a117c0748057008a13ec07281c709020c3c300847308ea09bc084430f80ae0364084845f09f601cc20e804501ca0c3c07481c7011e2814164854b0e0a2c9428b83bb1bee2b5c3bb81c91e661b82187c10908be13ec137c073123a17342908e0b09b5071e08484fb00e6251420e87050a9e0c3c2f18b5304de145c1c783bb23421ddc153963481cb036422f80e900ae01140e39107021213ec0398a05128a24741bb841d0e0a1b1c3db903d08ee49c426d83c71ed2020c072826f0a2e2b646678e3f07f10c3e2a7810900e628144a2841d04de145c1dd905925420ae631291608507153c382803900961254266801903fa0c6c15c86bb2bf1076e43e878f248648a206cc283008a015c074830f1db62aa430080ab0b0a3ef474880d903b50c3e95182e583ca4dea141c04500ae03a4382816884df153c43e9321279e191c3038b53220e39b2108c70509ee1d2ca8a84c28347291c1208b12822b153c10840578f76045402280e900ae2ddc7c3841d15fe2cd4039891d0b762d8c2a7871b03462d342d78b890c823e2c025861d163650bc0358e4f03c20afc0f495f883472ddc20e85bb16c6068c5e2405780ae04da10dc073140a247416483c7054a46647718bf883ef04240398a05128a0ddc16485170b8a0eec6fb83b9080e333c3c28be480af045402b8edb00ae045402280e90a9e1c6c0fb821b044708147ce421b8a6a502c074942b00e62514502889d077641646fb84050c4a1ddc153861d250d07de07481f70632068e43e871b0a9e1d2c0198b170342191c16081a283ef03a40fb8535041301cca1541f790fa153c5029321279e18943038b53107e1db43bb911483472d4c3494057822a07dca4f87b7008a068c02b940b0c82163433481e5165a01cc4f18a050ff24f1c7c5820880af015c7ca41f7808a07dc074420980e6281448e82c91e1208245888ccf22f25c0445e41f78c8207da104c073140a2514227956116060ee45fc41f78a9e1d7c30e8a38834703a402281a3038f079408a886e834721f432091cd0346181c3b641bf8b823e720d1c87d0c82473458b82c116a50456022860101d202a60558e9101231c7472540338e9600ca022c045015203a43f28090815302a4022c0e901221b1c3518045022a2bc47c18a3b174e2cfc0df81a316d25bd44fc89ff06b23b5448988a31f1e099458641a381d202440df8045022a2cfc5d38af10216068c02392a30e0a2aa451c8f830702165c40c8a6509c6006476387ab03f2392c0eb81c70e6e0dac41291f5194a088c58641a3808a045459f8ba714763e0c57880910d8e03a43518b2703ee011c0398a83128a2814489884304ca189481d4115812203a405e809101d24a8c84280e901224a8c11080e9012206fc02280470bd218a438281150e0a2aa451c859710322a9427180191d8e1eac72581a31b710456a05965d022a371a0e0c7bb10d506fe048804701d21c1418a41a38eee5bba0a6c359251e3b52022c091008a03a405ec3591ab6) (ReplayFast.packedGroup 6 0xc2046c17515d502160748031008a0214054808d0e0a4a3c9658328815303a43828597154a0062042c7050b2e0214046823c810b1c142cb80192b26441c055867f01e100c601882b3008a03a4058808501523b6a042c0b1010a015c02280e9142214d45088c83142212e4508943914222274508860b020e5bd44fc85af1b1e03f45198aa31611041e508860b145e051458380fd8e36153c08a803900960d0c295942f2baa01ac0d283a081eb0114072c0a901d102c602297290161036607e83e9063902c601892db006236b4058804501b203a40548bda81b302c4042803100ae011407480d9216203ac37c87f913c627844f68ced18ea228ca6f96f90e26237448190b10cd21edc1f380a9072635fc7ce840b058e3f1c0ca40d981d20f9c05480d90ab616ec5158b37028a2c1206ccb4f011e1be476c40a98152183c0ad40b1816236b401840b1808a03a4042805714221c6c2a784a90b1a19a42cc8039092600640588bb5063203640d18b4481b32ce45178b070b7e051443b89870ad2159c0f6888881631d2c932408f967228bc0028b06810b01140748085011e2e2494b8a1128d10216042808f1db600c41688044811f00c402b8045011e0f64058864d034221f407a92e90d22062c2a6815107e902c632681a110fa31bc348970f241d023e01881b900620114074887d0352212415d9127295e0dbc686911b0dda3232042c045006203a45088085011e12e2042c04501d200c402b8085008a2c2c07440858e3600cc5088b6f0bda21f43c793090586007492187370eda1ddc042832e811f1c6c43e80d9007a023c921842329a5023e43e93210352449cb8d403180ae1edc07281090a96117c20e842b09f60b240398377128a281404785171bee0eec56b8785080a00c43898fea811f039427d810908be01cc4bf842b083a02c402b804501d221f40d0808f0902041c23b86330ac2120c2d6859d08e6038463782c3091a28e2083c1a110fa193408392e901ea1a442a682c3091a0fd2083c64d034221f40d3408f811e04fc08a40e58162015c02280e9022203945de8f8715fe2cd4b4d940b00e6278c3fc86f916c628445bb8c830bda067c07a804b1be254ba072c1110162057c02b80e5020e04e47ca849921620864164810f01d61be43fc89e313c233b44978f8918ea35340b082cd2ac244b40d8812719f5043e0838111016201140748a111f3a0814326819f01ea3e2c02583f3021e3ae40c5410781ca044402b804501d21a8c3db940b0256286c57a8ae70776041c57486f90ff227944f189ed140217c465288a31d8a378a083c3bb01d2153c38d8a1115d617b4514810713fe1ddc57b88a30e96469c202412b81ca0444058815f00ae011407486a300e6278c50287f9025607d42e6828f10d907d603989451e12071c5218b4316222a0c4898264838f01cc4f182090ff104ae0398a05281619a407487b7095228440e3812b0b1a18cc82c889c838f01cc502894508362d0a095c073140a0b24ab0912d115a262c2df85ed145254bc4fc89fd00560c6a072c1110162015c02296bb15ca288c58e80e5042a50443fc8cd90b9a3c2454140e595ca03a450880e528550446058804501d204440958b630b762ddc173939700ca28e2095ca11027e320a088c0b1008a04440958aeb0b5e2bb4647813f834221f42a78c508257068443e80e914222ba42da81c715d90446058804501d204ac09f81111f3a170409f8111034221f42a78c5109710446088826f1db504461bb82c9034221f42a793dd18a21a542f18625030e54bc03080bf02620cfc088413f834221f4508813f01d616d47a181c78c9a069e637869102b7184c51c413f9422023c03989e30ff21bb409f886d2dee1be422781c5160904fe0d0887d0c9a1a442f18d0b03921d1a095c1a110fa04ac43d8b210a9e31446d2412bad76068443e80e914220854a0887f90c9a278c3488ca50bc648340e388268163015c022866901d204ac084854b08be107421584fb059201cc1bb8945140a056c058851703ee0eec82c96f91bee11cc2148ad7254210140188099017e072409f82a715ba229c3a5926d04f217c41188a6882b703a4022871d00660262095c057008a03a40ad81a71f0e3e5424c80eb0df25aec3fc89e313c233b44978c752ac244b40fa90b102565be436b41f58e3a08da0d3c15b034e178c02280e903ea2bd45728ae90df236d44f2873715ce2bdc43e96791e1507d60ad81a70bc607d45de8b3516c60ddc37c8ca883eb056c0d385e3008a03a40fa941106ee342c76d8ca90392184c3768c3a83eb056c0d385e3008a03a40fa940b19521bb410a8d0b03921d1c137421596561be458f41f58bc603a40fa82c906ee342ca978ca9039202fc376874717b63e6c104c6f9048907d62f18b2b163e21ec37c920d1952071e160836f10fa52620adc04501d228440ad8223008a03a4508815b0a6a056c02280e91422320c0ad804501d2284438d854f0412284438d803326f5056e07481a70bc6056c7c38aff166a342c0e483151789056e02280e914221c6c0d38057042a3e5424c96bb1f3a0b242ad833d216208641b881c7080e10140c682a70072012c249848f285e00641fa815b0b1607d40eb95f8867b1c6c11bc0330631085602280e91422069c2f18057042a2bd45728aeb0ab608dca058ae7282a)) (q (ReplayFast.packedGroup 6 0x428c4f08c1d19da1bd41288815000600c403e811f018252da08fc0b9130615b435181a90342381c1d98a57163622bc44b82c711da231c185827b03da0744690407d97f6278c6528ee52146278463a89e913a21bd4128835d0cd20ff43bc8c79245a20fc3128639023e287c589893f1b4e29c403e81a90e6e14c42dd868f047e4834751411f97f6278c65290a313c231d44f489d119da047a0d0c1a906aa497c9cb418b98f21bd43bc8f8117f6278c65290a313c231d44f489d119da45d41d8818b023f0b1c62e811e8317287c0c9818a833f27d401441958f7600a20c9d0a322ea0ec4454418b82e624f44cd819307a105d6927812908865c6c7474029805201948118aff15ee00c423187f914362b944ba81e4805300a4001806502ea2fec4f18073164616d458f85af130602320bac00316fe16bc436815b93062db20aac68910d900a6001806500b600a40ad8155165601cc4f187f92b9a05864c180c082ab37141fe80310dea2fec128826d13c627a44f08ca519da01cc4e88c752146149c5808155023f1bd43bc9201023d056e406805a82ab2cd40a9c811172900a62c6806500b619a41fe8c6302a200a45de8b1104362caa014cdc518c600c437a8bfb04da278c4f489e1194a33b403989d118ea3074851852716022cd490093f92e021de445e8029023d054602d812d8c823e2a08ac64f1fa903061aa81a9018103fe40a8bca80cb00c4933803100b601940118af9022a180c5c18bb7175a1a645258bcb01fe1584096943102a625a416d815082a718cc4f7415180623294183412d8ac218cc34c82c90c8a29b445f878313ce27e475f8ee5002d03fe01880fe825718f41e5884280cb016c01880030352047409580651306381c5e5411d9706431c2da811c80cb00c402d8003022a0d540d48af9176e04ac4c193972bc6071c0348065057a1fe45979243085a27841d98c752796454c11f412b80620d540d4828701831c8c06084a6823b260c5ae41158d122d7495685b51705024601d804680b70e74011800300b63e0c2dc85bd1f3a260c075405b80b6205402d9023073a008c0188091173a2c9c0d98ba08123008c63185e92046000c01885b90b7a024408a8983011a37ac5b64115abc644a458f409196ba260c5b8405b873a008c01883fd0756016c1ca8f830932431437a8c7901221fe202dc39d00b600c41d58023023a0454578411d87fa0e7402d8031023a0eac0118355025628ec7d58b9d174223545868c790ff20b1c1e683b313c627a44f0826d194a274463a90a3023e13944508228823f22a4557811e82570e7402d80310756008c08ac00307fa00c42dc85bd1d46260caf18b5916ba1fe43bc8c79012327a44f08f8113a231d4338840880b700c41d580230122016c12580fd893203d663c90c48123008c0188af515c62be42f08ae480b700c41d5805b1f562c9c1528b0c80b700c41d58023000616e42de805b1306096c58f405ba7ce225480e82a4808b2ca4a628b26806300c401183a70062016c4089023008a07ec04c40458122016c018804500450246018805b1022024441780988123016c018802307c2219c40a8325058656640ce81550586219c01d89b5097e514c10b405b81ea045423b812b0062008c02d80fd096e026438e874b15b6024435f80cf03c249b202dc1150132045421580f508ee117c02d84030a2e1074112869907760b2453681e480b7016c0954115825a03d4576812b0062008c08a80fd102d0456018812d01ea2bb409580230036205c08a87290a82184c18640c590fa0312096c12b006207ec02dc87d058600c401196f7245206a40e285472cd21a5c02d932c825703d42ec812b01ea260c1ac412b81ea04b42ec85eb083a117c084812b0a2e028605082e08257006c018812b004504b607a804682571ca4670411186f646ba083c80d004503d6018802301d33e2c5fe8529109903962478493038a493a02bcca52152462c484403180ae141c018406ba2da054ca088073123a0fda02bc05700d6043c01840a9994a28a4046405780ae03a4508810700d700c4792803100ae219440a80a92816192c811881118c603a4a7b8dc501ca21bc38d91cd1926178c21b81a51a22072403540578062204402b939280d71db4777806a815300c428380a9006203d4087c81126f503d607a80e9142202a4083c0311022511a07ac047015300c440880990062021401888112726015c01880858c964854b94884880af03a40188811025901164da833f035212ec3274031810a03d41298107015203d404280570062042422f851708e611dc32d919c8063041c05480f5010a00c402b804504461b1c07486a3011e17b444e8edb026216bc1e083af15da389c05f828300961062047c60b15d62d9459c8a2f160e023c163863310ee2a9c1e089131a8e06ec7b69254820f041c02281db01d1041e05480f5010a015c0878f0904a6041c084845f0a2e11cc8ce8476820f088c6e281070c6618e431b889d026228cc5918aed16ca0edc54182a50186363c4df410f81d2011401882110152021407a8bc524424c8431280990632041e09881070b5e2c8c0308aec820f2bac0308b20815733fc8fb83431cde3a02054c0850062011407480a9015502c610c91711e8502ae3828cff03fe1e5c883819f255606245c887cd0f9e1a52054c045086a) (ReplayFast.packedGroup 6 0x527203cc00b001a00bc6ad80a5012201e40598b630e021fe44f18073166a52cc01fc6df083e00fa059c00b005e02cc05c40bba4025c0403240b980ee02e408a80bb1d4603043808077082d03062f6855b0ff248b44f189e112ee329463a8c1d0c56064c06040bb858e02ec58f85ed0b8a1c040644115854a01843bb8625091503263fc8251245a32a44f08377070e31d460e8a2311520306900970112c102ee5178b21169e25d46dd40b980ee5902059c00d001600bc36f9397047a0ad41aa870b03fa57aa052c00d001600bc29d8521093a127c9f2823d06aa1c2c15b836c812301e40188af9162a2f2c02a8d42811b356c1434079801612cc017400d801601e4011800d1f0608840178f8325463e9a03cc00d1f0601e4110400d808e002c0468023005e0034028c54500a10236048800c80f3002c7c78046801b011c005800d00b75c34011400d801600345788077212900a68c28961215622a2006c00b005e12cc01883ab00ee00a43fc800d0e022c1402a886b103204ba02ac2c700e640b2014c00b00ee00bc25989e313c23294676807318ea307401480550e02105c58f4055a14600b403b80552e02109476e805b00cb48b41288c3c80b701dc0e04055961a2f4c5824029801601dc018800daca22e82005c00d102a0034018800b218a126437a83951f0e01947a1802900463e0431987ba8053002c0328f430052015402d406580163e1c0188029001a431424c805b255a008c63c83b302c203ac15c803f81720682014c00b1f2a016c00186031e860c3c0058031218a016c7ca80030c063d0c0068815072a3e1c0148f4d09321bd409c803f1366281417a8593107d00fe2548699003615b4672896905ba1abc39d87bb04ce1214550400d801600347928f86801b002cb5d803f001a3d0c01890c50932016c02a8023049631e202ac689061d00fe005800d1e860d5402d81a90036000c011803f10d234a496f82bd022900fe24c8f4d0d323e541648031218a0e547c380290a023c9c2c989b313ed00a67a684990b22163c2c4400d80b606a4018800b218a126495680231afe000c5fd89e118ea3e947c388691aee0d544c1803e8017016c018800b064a008c01481a9001a2ef4434881107c234a440a892b25be0af432780bb02ba0322006c02900b6002c01192ad02aa00a44ee800c806b07945da400d80ca00a45d4873900b6002c57a80310746008c9568b7f035219a41fe8b2b062e0b2403987df139a28144fc89f30b6a332486e812b1c5e244c496886d116601fc45b89611d363f94481896b1202256c07080bf05e207340e582b10f961f1429e80552022401454680b3285a003441e811a8053016c0149023006209dc005803500f101ee53585d5024e222203ccaed004616d43448ae8806b016c083800a80530194005802300b600a403c803513ea20545c4856100f602345d9407b8dea1a6439c82a113f2209416d82e31fb500d6005802300f2016c03d80350d1209a201ac0650dea002c014807900f610ec3bc802307aa016c334803100360b7c51f91630c6615842da8a07140a28241c48d27194a274474d804b21463b94070859d08fa121c18083a524860a9c01a407b8016008c1ea817500b501e600580650dea008c02d8079255a01ec03e877d011b05cc5c4407d80e6592a03dc05b00ca002c0118079255a00a437a803100f601f42b0877d166a5a6c5d986990e7222ec374407d8dea1df41a6407b806201cc5948da90d32131203cc0290016019437a802305fe016c1fe877900f2203403d89b3139a281441f95db225a18e459186892ac22d444598903011a12bc03e408d84ba0ac43e4407b80e61a24a0840799076008c17f80310c060292014c7bb18c6002c03286f500460bfc02d8029166a5a6c52b8073136604b45c485af0b6a2ddc0d28ad10d321ce475f89f913f638bc45f8a9d199a16442b1856503962184682402998c6002c03286f500460bfc02d80310ef200a40529073011a18f431d859300f226cc50286d90da62104145807a80f3008c039868900f102363bc883f0b5e28140468073130601e2052c7790dea52041a680731366281441f9561025633242c9807d8db21b4c03dc1bb1ea500a60a880228017002c6d680288017002c014807b102a2ef203dc19500fa002c5bf80650c6601ec018936b103200a203dc0031f0216bc0ad95cc801701f4014835d00061a8c032805b0dea2fec4f189e913c23294676894d136e3074851819504a23b940608123005a229c455811f12c6067c2b0946301a6176c03d800b005a22ac0698897118e22bc47688a9127a0d7435183fd03a216bc1778ea3014a16d40d18983160906964c18b62833f0d74060819e834709ec89d83d2805b00ac0168d21143d047e0328029102a047a0cfd4db1711048e00186a306ba030440a819f171101ee2b0807b0c6a048c822419f800620540b9c689252d047e40c839681832fec4f18ca51dca1bd412890a313c231d44f489b7129a33b43bc8c792bb648b441f8173146622a445388af11562584469896311da369c0f5828b14de1fd40e887ef0d3e0bac17784d110423d6203ec05b00ca065403e819f162200a440a8bbd018257340b0800281830b1c3fc8251245a09b44f189e1194a31d460e90a324025c04558407d80b600a40ca819f00ca2fec4f18ca51dca)))) (q (q (q (ReplayFast.packedGroup 6 0x3040c54061804e001c00587a700b600ec0188bb714962d1c5b882411629009e013856d000e002c3d3805b0076000c006866900c201045218b11000a0b1466c80bf0ff2170cae640418702002c3d386f52456080c63c8ca913c627a44f089ed078232944db8c751146287c020873f1829009e003800b0f4e016c01d80030062292c013898319b201e6af187f880c3001c00587a700b600ec0188b43168e2c0c04586f5287e01e40f240078062002c0038f8715fe2ef45e58b4d02fa48aa017c98f02ca050c45440078062002c017806109320e547ce8007040a002c1f68031218a31e48588f95245627a44db862507661bd407b83231a7a169a030c02f001a002c03081070ab9018601782ff0062018402780910ff258ec23d40918126013c00686692872278c65290a313da228c4f08c7513d226dc6768cd90dea026c1c08d25182a185c27980411afa024454a409b80162272049c0310016286c2318af515ce2be457587f9040631e41e189e313d2278465289b718ea45d46be809c8123285c38c8c1e80c32034006402f8062002c01783ed0932431463c81b9043100be0068031005e09dc030810715da260c40b4061806200bc57c8af515ee002c5738c7907760a52020c381077253fc3bc86f500c100be074800b03f6000c01889832bc61fe44f18cd9194a33b401783811a4a185c2f18a8307660102030c1d3133209b43f782cb0fea285c7a9404181263a42017c00b22d90036018800b07560034084854b08be145c32c84c708561de401784db0cb605141628c01017e15dc2f1858508e500be01883ab001a0bfc2aa81090016145c22f85d30141003601883ab001620bc006803b00b600bc0308a3b00823364179406180620eac005882f001a016c01781aa80b7002c018839301f900be01883ab001620bc006803b0006260c017403b801600c457a8cc518f22be2017c00b001a00c41d5882f2bc61fe44f18ced19b200b417985bd0621009e005803124362a0c5a340159f4e3e0a006c0e9008d002e0068023002a49340058015001a525c011400b8016042401884c708061ce401d8477083a0054006802305fe117c1fe802713760ccc27d84810d9e249c0398533140a437409588b2802b002c283800b005e120401d8477002a026c255403b802a17fc006402f802a00bc0068689004500be00580310043141c1264015804200ec2ec805b0042005401d92a306b1008602d800d00460054005855508be1074010802f08ed00ee006803b0045016e01085d90036003401184410029008600a805b0019005600a800b0a0d0036005850700160acc0488021001a002c20e845f021213ec0398a05014611dc319916300c21ddcb1084da81470424039891d0e1612cc26d82a51916020a048c00b026d0086018805f004208d4006c03100161074263845f012211cc00682e108ee10ac2a58109059201cc1bb8a05025643746648c5513f2244c29c82ed0d3e1a8406187268123002c00684770132002c40c80908137002c23b8091006209342638983090210ac23b841d0132120c37b87790f76026caed8427241a281c0708ff71b16498c06786d903ae037a048c41d0062131c2158779049a117c08484fb130601cc15284811366281437b84831a7204ac86e8cc905390036010800d0121026e3ab823e8123002c018841d098e10ac3bc845f021213ec15292ad09b500860108359001615540108473002a026c0058d5b06050086005809b002a4a8c22f80210bb100be08480272c4213ec3bb80a2804312cc26d841d0212015417040158016107401884c708561de42aa845f0212003427d8073054a28142e9883e801b0acc005c00b004208ac005802f001a024400a80b71db50056010800d001621a4018864b18260052048c021001a002c01788690a8a193c7ea850915a500fe5a88b230e02063a010c00b004200fc192802305520244086403f801600bc010803f097200847a1800b25460c3a01fc03100424314005800d005e160407587010ff227847c394971afe41f40dc96ba8043002c01f8021015a2e241549296815b0084011803f015a002c5769497102e0034079800a815b0084011803f0062003400582a9035202e405280ad21aa079431985b5004e2d5c58f873906ee03bcabd40ad8062002c01380a50d9e006c17f800d14660a5ca548b5116fa01cc1bb87390fbe273450289f913e643747178913125a2e040f280b3045e23ec06480bb024240440e580ac8193093c0e6920d05e2372c35a40bb91f638bc1bb843f151a1a744ed40b3879646b2052cb830b6a2d72027c031218d0086005802f007e003405b8fc3001600fc017800d016e087c005803f005e00340d480b7017202cc05d80211db6002c017800d016e00c406480a50bc648345698737009e36d2052c0a50193091c748920d0eae2b4a010c0210e0201e450f80c880432c145a88021163d03263fc807912ea2c0205dc00b005e003405b8edb016e18040098e9081731c2c018802703fe588410691f725563d84ac0844523aa00641d4819d1a5902ce005802f00620472052ce910b0610540fc81d7047611c40c8403f807e0c9401180918016003436f844a80f30b1c3fc826d13c627846528ced18ea3074851802d017500fe048800b005e00340528d5b00f2286c57f8ae90e021fe44ba8ae5007e) (ReplayFast.packedGroup 6 0x24006800b03f6013c02a801b128a281409883c110821efc8d0401b80aa0014009804f0012003400581fb00061a8c00386c7194a33b46928c1521461cfc3dc801b0bda023a00dc02d070204c41e083271bfa059c2be8998800b002c0fd8003000e006c002802700561c040288b628057009c0028013001200341c0800b03f61fe44f1802b00c2318a015c03125b600ea013c007001607ec6ad8002800b006c0098009001a002c0fd80030d46001c363802b004e1c045a78b0514560b1c1e08004807f0794589402b800e004c004800d001607ec0018709207a125c3bb86e703d200ac2c093e680570b1cac240278056006c01387ba805720ec00d80130012002c0fd8003000e00ac7848701017a16045828b1f00e6173a00dc013001607ec001800700620232009c013102a00fc00d800b03f6000c00392a3043d004e01f801b001607ec00180072546002403e89e30ff2176403586ed002607a4748929f2b023b7c906403f8036002c0fd8003000e4a8c004800d007e01543768701160a28ac16383c115ae072435f8737055d015601f8009001607ec3fc802713c63364676802d03ca017200dc055102a016c00d800b03f6000c00392a3001200341c08b6316361c0416386b680b7015400d803101fd015600d8007001607ec00192a300120034018805100772f2c52b8b6316362cd43808a7a8037002c0fd8003000e4a8c004800d0d461b1c00d87bb007600fc3808b0514560b1c1e0887715062b5c0d789130946250c132403f907600240068381001607ec00186a3000e1b1c0188a4b24362c5454182c7058a21dc4898d8f1c8e49546aa809f012500ee41d8009001a002c0fd80310ff2009c66c8a4b24362a0a00dc009001607ec00d802b0e022c1402a8b1e805700246e2800b10763c24006838103f61fe447f8cd900562a0a00dc031162a01545974009806200bc004800b0076001a004c02f000e002c0fd80032546002400d8815043d006e00d8009001607ec0018007254600bc01f85b5186e2d8a00dc00b03f6000c00392a300b5002600581fb0006001c951802f0036016c004802680b700bc01880a480b3213c7c54041ac4247dc73791f4804f00341c0800b03f61fe465489e313c227b42f98ca519da31d445190a30c2e0ee4a7f80648037006c013800b000e00c401dc1051db5006e0138007001607ec00192a300360026376962123ee14ac250956f00121762017d70d000d009e631800b03f6000c003803103ca029a00dc00b03f61eec631800d07021fe44f18cd919da01cc30b8b35150607949d8400d801607ec001800700622d1c0068701166e4a8c59c80772831003600581fb0ff2278c0398b1d1032002c5a240078062002c0038c63204600bc3d3800d0212152c28b8659098e10ac26d82c7004e006c23986a32dea17b440e85c513f227ec4ff90791a221a7c3508d8f13a2228c06182491112222c47088e7119a00ec3658887061636546ab83bf01ce16ac48f403b8d4207447c692070ef6095a013c027000e20540068007204600bc084800b0a2e00c4263842b09b60b1c63184770ac200ec20187a709f601cc1da891d133a35548cf80e3130612042d8804113f2244c45f8887155901060039023001a04240398945005e136c01884c70016196428b854b0f4e318c60a8ee50e7e0aaa01dc69922ae305a013c007102a16342b68007204600bc00684db058e042400586590a2e1e9c63184fb00e60ed448e8945080e35740b180e1192215542f48cf30f0e41e2006c007001600bc3d3803b093200c48628c63004e3e742ad800d204648ac6bf82c713c63e244b480410d4248ac4f489d1058e1bd409c8a450f7a23fc061888b110e2fdcb21403b800e00ec13f800b005e1e9c003902300762c44163800d0702318c0138b6d0bda344440e81b52dea27fc45189f91b1e244c00186a31b9249541fb404186e20162017c02f0a0e001a017c0071e4a009c0068041287200c40038c632046431c41d8fdf0702002c0fd86f52456094465489e313d227b42f685f3194a33b44db88a316ca28bc8518c15115600bca3180d312d21c641754041800e408c0068381004e002c0fd8c6300b601e45b685ed19520104ae6407980b6001c811800d0702009c631922b13c6018640a80a880b7001c811800d0702009c00581fb18c600c45b885ed1952578c020d4f72909009e0038f25000e002c81181fb00062054013803b165601cc4f187f91306573201dc0072046002c0fd88150062054a013c0070016408c0fd8003102a00c459780731306278c03c400d800e00c40059023216207ec5a38b4317f6278c039816e800f001c20e8031098e10ac3bc800b0a2e00345028df705c100360ac845e800f00c400580070f4e000c351800d1f0e2bfc5de8bcb14ae2d3458d86f524560e0416389e313d227b46548a4504da32944db88a32146305439f802f11563aa4518400d8016001c3d3800d0cd200ec02d802700c2010459c85af012101060308027000e002c3d3805b0076000c351800d0cd201045218b6d162251141638005800a0b144898d8f018609946aa809382e2250a020c38100161e9c3bc86f52456080c63c80411f0232a44f189e907820f0c2fd85fd194a33b44db8a1f115626c460a88eb0da6098460f409180161e9c0188b4316063f3c59c86f5054a)) (q (ReplayFast.packedGroup 6 0x580c2dc8b9b009e000a003c015002200ac7848009000e2ef45bb8b35169a2c6c34c86f106e60b3c40e87f913c627844f68a0119ca32944978a59183a228c12f836106c61eb4789400780060054008802b1e120024003801b14862d0c5b6803b0dda0e8cb01947d009f009401c401b802a004401580071e1200242c686f10ff2278c4f489e119ca32944db8c75183a34fc84f94fd0036015c02d803100762c0a003c0071639004600a80090b1a1264b5d8f871e9a00447ce8d7f0d321bc433482cf0ff2278c4f089690ab600c2015c0150b1a013c334802b17522ecc5948a3f161e01544f189e118ea307400d803080ab000c3fc804d81da580a018c3c7059e31d460e804d14f100ae0278669002a00240158bbd16ee295c59a8b1b0d321bc401882cf0ff2081c39c89e3179625a42ad8054805700240158059800603b45ed404da2f2333c026402b809e19a400a80090b1a1a64378843b0ff2278c4f489e119ca26dc63a8c1d1a7e53f450b80590676016c015850d078e0a02015c6690de21fe44f18ce51a7e465c19d802b00aa081a02dcb0727a20b3c26540598012014202ac0030c8221f40d4834b00ce1a42028c00301da21ea027c00300121042026d199117900560018a5b0029010663c87f913ca278c4f68a010bf609f201dc3730ff227944f189e113da28042fd8ca518ea228c84f90591bee0ee4790840480631a6437887f913c63394a2d8db50bda00aa017c13500571bc43fc89e319ca1a64652825f13c236d4412923306f634c422988a70aea0b5200ac009002a002417b800900560e8c08096028057002401592e6805b09ac2dc8274805700249988009112a1fe44f18ce51a7e51f43fc89e3194a427c4f08c7513d226dc094833b00ae194c5b485a101ca5162014c87d00061ec42e68029038a0f74324833126e6449430781d9267500a60018c0f066a1ec4a46813300d2477c8928b3d2e35009e75696cc8013000c0ef8008803f3ab4001401b81660cec58793fb078e1032009c60123d100262c680130012004624c96bb1f0e3d347c18d7f04961bc43fc89e313c231d460e884123161032004c009000e004400182e92c05004600190e513c90026009801b003e004400486ed02260e8a004c7f913c231d40048bb317364e7c58740098ff2278c6728d3f13c2307463a89e9136e00241bc837b004e2ef458d83ab174e1a6416787b702d607bc4b488ab115e29bc4e38340804f0cec5ce86291061007e001801316862d045a68a2716061bc48f482cf0bc6009c1bd8ca88023000c008960326fe007c66d40118ff2278c4f489e1136e07946728d3f26222eac63a8010804f1fe44f18ca5213e278460e8c7513d226dc02b890923322c32011c00301b647a4306801f1251006e00296cd1656288c5808b35164e2ca43db86990de21fe40b589e313d227844f58cd919ca32944a689b718ea269412f8a171dc222d42fc8ca91a3e050409d81e50c5204f45634013802612647a68f830de23e1cb5d87f913c231d418c801b03ca35bc858401b80061fe44f08c751f0e079464b83b308c9004e001800b2c061fe44f189e118ea27a44db801310d600241b795b880275b9c6728d3f03ca4c445d58011994a33945da8bc5173e097c02b400b85d2000a004c7f91952278c4f489e10bd217cc4db8c75173a28ec5d383051735001eb668b2b14462cd459487b702ed001616c80038062002c00386c70006042422f85170cb2131c002832500465c3423b800900223a0420e83b30036100c39c8c172af627cc3198c75041e2102004c00309f6000c283800308be04240398a050016001401180070a2e5c3423b8031083a0eec6fb9171041d0016001866b004e004c3518003001211dc41d8031098e002c28b845f0a96042400386c709b6196c1628a831226363c0c0919f128a250c6528c75182a34948518cc929fe0012013c0130037001c001870b19fe1ddc00d80ab09f5006e00580030a2e117c08480732a0d004e001883b0062060c02f4009800600c40c1883b0062000c263800b0a2e117c2a58109000e1b1c01784db0cb6017c16382c515061a8c4898d8f04ca25144a18ca518ea305469290a329fe333c8cc80058e7e051c61e4003800e00c40058003000a008c0828ab6800b000c811803115f2001c02680050e022ba49518aeb09ba000c003803115f20014380807715d10016001902315fe002c3fc89e118ea001c026800515da002429190268013002c001902315fe001cb10877722c61eec2704005800e000c018800b204601343858af915fe2b9c3fc89e118ea53fc4f688a313c632947ca8a1b0b1a0014662884114023e3466788430eee56ec9668db924fe057c014806511790016001902315fe001c005962100821ddc2704003800a000c7ce8009040900362dc8f82801300140018f9d004e1702001c003000a003440a8f86800700140048d7f058e002c0fd8031218a000c00392a301d61c043fc89e1183a278c4978ced21621a8c36396bb078a06641b882851a9900360038005001235fc00581fb0062431400192a301d61c043fc89e1183a31d485883c11c2621040f48777257d0026002800b03f6000c01890c5000e4a8c07587010ff2278463a810d000e002402c8f86801306e400590b1000e5aec7558df6800b004c0028009021e320a004c0050026) (ReplayFast.packedGroup 6 0xd4432803d0dda580c2a78e490c9e016c3788b2b168647ec1b989ff11461a540c68407146e372202dc0030a9e2194408820716522d048fd837313fe228c34a818d080e28dc9d2403da22e00f40038811002a32941038c63165a36d48fd837e809b278c65294a48083000c01f88650c962fbc2d083f11a4500fe00180db187e56e4139926c807b001c408803b840e000c99f91e8806b000c0038c63006a580c01d86f1173a16e406b8b6c8077000c5cd85b901ae2daa01ac2070ff236d44f185e9194a2cfc2008b268067264404294468057000c1a58390802b000c026800305860d2400388671022081c63187f91b6a278c2f185e9194a20941b79681085e05ec1f18b9f0d02193c3464007802a00ac24c8f87043203d4001802b000e34d418c402b802a001c019803500562ef452b8b35169a2f2c37a8a7b13ca2c6c2f6804f16ed00ae00180350066001c0158a4316562edc4ba803f0ff100ae00180350066005400386a3007600f41dd8c79149600fc015403d94462cbc37a8c7904a2080c1e181d280772c745138b4712ea2fea01ac003000e00f4003803500c22ed201ac01500b600cc003805f00ba00ec1b9806100821fe401a89f32e41017602e800280bf000c00a805b0066001c02f803b00c201043fc86ed006a27cc8fd8cb70e6e178c56d81dd0bdd018669a8002807700ec596405f80060054003805d9a6a2d1202dc0031cf6001a020c3bb13c627844f68041194a31d445191fb196e44b4059956123e613ccab3404f9372000a01fcc292bc500ce019908a807b34d45e2403b800634d40034033806600ec0f2803f10dd00d663a8c1d15b22d143668b2d07ee2c4a019c035000e079401986f9007a2d6a019c015000e1a8c9d88032807f000c66a8006807b2b84001402b877600aa01dc0031c3e001a019cb2d148e00ac5a24015802a12647c38033007e0e5486286f518f20a6c7c0824b1f0618cc4068f42806703e400ac00700762ef452b8b35007a00cc1d58bcb17f61bd44f18251194a2534852804f16ee17b42ad8abb002a258c455805b16360b3c7c4918f04c61a84093807b0a22456202dc5af101a2e22027c049178900ce01d8007009e2ddc973921d16ee52d40198bc480af3ab402340558006496471c403da11600ee001803b007a00fc02e805700b601543fc405b93c2016463a83c7044d015e02e8057007e00f401d800700b6017c3fc81550dea431a02fc35712ea431a02dc003066a394c2ee806900b64dac1b384390ff23e045df8633146625d202dc4710eaa016a02ec1e5000e00ec01e803f00ae01749bd8b9703ca578c100405d800e00f402b82e500062e5c55c405b8006078c3614057808e00f6001803d007e015607695e2807f000c1cd8006807b163401d87f913c231d401f80b3007a015402b8059943e25d458a405580761fe44f08c75007e00f4406805507663ddc1e393f90c522c3202ac841192e3eaa01ec03f009e00ec02a8611007900ce38d813f006500f600187f913c231d4059858d069600f402b964080ab1044001403f8ff227842c6803b00aa19a4018812d007d015e4f08c1d18ea278c1e3840d183101560018411009f006c00340499e6a000a01dc00900a1006e001834b27a900268bb8002800f001c004801b09323e1c7a686f10ff2278463a80b101f1006e003801b171251a400d800700062e242da866716c5006e001800700362df42d7865503be2daa015cc790ff227944f189ed0082329445191fb23e613cc606401b8012001c00d8a4316562d0ca118b7f0056580c98b802f8cce000a015c3730ff2279401d89e313c201041ff8ca518ea427c8fd91710e86266200dc009000e1a6437887f913c627a44f089ed19ca32944db8c75114634fc12f94fd003650ac19d8057005e04ac484801500822ce200dc00300121bc43fc89e118ea1a644f489b729fa278c6728ca504be34fc4f688a3000e00ac19d8057005e04ac484837b003501061dd8a00805f2cec5bd837307760ee4190402b8006002437887f913c231d434c89e9136e278c6728ca504be34fc0038b23163a39d448483850037439465440098012001c25c80091e9a12643788699000e3d0c7c396bb0ff2278c4f0894d18ea011c00d810d0ac218cc8b8916312d20e5416b821c8023004c02340098006001c004801117522ecc5948b0f008e0f1c63c8bad004f3ab40768eda80230014004800700222ef452b8b89166a2c6c34c86f1059e1fe44f189e119ca32944b48c1d04be158415681ed1566239c7c8813518850046013801100b1009e0018007004e03b443640278006001c00d80470de21fe44f18ce51a7e0cec0134009800e00245be94710006001c004801b008e00ac04483a28057000c5d98ba916fa16d45ab80470c660cd47298f810eee2eaca458ee910fa303c88a920d279d006e0018013000e011a004c0070012006c5de8b7f262e000c01a802b16fe290c3fc89750b6a2edc5da8b59018a011a015c6672c05006e0038011171251a4001800700222e2437887f913c6339465281f3003e2f2c39c8ccd00922092008c011001100562fe90a680231bc43fc89e319ca34fc19d919713c231d434c8ca504be27a44db8057005d002600396cd1646011c00f9464800f0054004801100563c240038ba917662d045948a3f16d631e40208bad0dda))) (q (q (ReplayFast.packedGroup 6 0x1c19b800d8002002c8628f872d76001c7a68bf513c231d460e8029011235fc1258c19010645c43bb81e924de3d0a005c001000e002c00883188017000400580eb05720004b5d800d21623e1c7a6800b01d61bfc3fc89e118ea001c0118029016241f46bf806f086100a60f280010631008e7c390591f0618a407c400d8002008c7ce85c10002008c7ce8007001a2294102402380023d347c396bb000e00f407586ff0ff2278400a80f918ea325c8b88f831e8600a483e8d7e802b0ecc8ff824a80030054000804d006100060018007002a000402680650046278c652806d00c617b401d882280db005402681e510dd01960008007002210c4032405d80ba208a032c001002a01340038705012605a476d40579c3e000a026c0031c3e000201dc7372c7900c6408886e8047000c3fc86ed1db6004e9ef81e300d90046382806509ee26542964001802a004436780008023004400a80070e22004c11c8eda8003000402640138006001c00896330e221e5400a83452da2126c37084a117dd000600a80010022004c0188c630d9e008a018c01300220054017ced5010a3b6a011c2071e0e36d2009c041002a004c367801118c6000410382911b69004e0038011000648d403840118002081c00880150d9e36d43fc8013004617b403140238022000400980150d9e1fe44f18ca513c201e45968edb0cd22f142c68031101a2c4a009c01100020054367803a8023000400a886f000210c400980110005004e00180230002081c00a800700ae00bc03591fb13e631d40098711065a16f4078970d16c61894540406b966e1bfc5a04057804601360008207009a1fe2011c023002a3b5400182c3000e1c441a48a8f00064964208887d03521534a6986968047015c003802300061c4491a83490612036c07883992b2e188202bc057000500be58f86ff16510006408802f002a1b3c3fc89e3194a079400092f50bc617b402d8063945e01aa017c01500e63b6c00081e500e6000c40887b7002a001c8d980631e1200bc4f9916d2822301c8f4402f800e1b1c63a8c1d22e200bc591407380e6001c2d2809280e7001c0008015000620443c687110b4a165c8958db92da2042ca8780870426082c17c406f80061e3436f87b10b9a3ba45bc849d068a491427c806e80b331cc9a240018002005476d88110006001c0008069002a024436787f913c2307463a81e500fa01645d990e51bbd016600a86cf0ff2278463a807300b225d41e39171146501ce00280070d8e288c5948197160101a60019235252a04a49bf87a109ae1cd40e18c3e8003001c00a80910d9e1fe44f18ca519ca1ed4034808d1022005436787f913c2307463a81e500fa00040398bb28003278460e800080d3204400a80910d9e1fe44f08c1d18ea001c3da81e500fa016c2f18ddf1b6a28fc034407d800e1b1c5e5807d165d024604880151db6000c0488056805f00bc5844091800e024404dc0031dd21e343888aa50b2e36e4b68801901a203ea048c007002a0242049c0151da9024638882c30b4a165c73e819b0aa102366d48005104620940a486cf165e2c7c5908b2922ea115c065407d805e2c52019d211000500be16780d4802b000c614800b007a001c00a8c63005e00cc48380770bda023c65392f4806700bc03e808d040e0054631800b007a00cc6da837d0bda0dfc517809080fb000c005803d011a00541f7807c81232c8453d8b70811b204400ac00b007a0054046802f011e278c6529366811b00545e28015040e00f40448f090016001c6098c570c4a0384a1e957b140e0df46c78cd91ed21fe459786fb1651005601e800b005e023404789e313c2329463a92f5002a0792047c7f9218e241c5fa9368811b001c01e80891e12002c24b8c1318ae4f7c07081870dda052c8ea8a490ff249bc4f189e103d2329460e92092b3e43e4580408980f6001a03ece55006501ae5bb806b164101ee38b8de880f34c9468f407382f22dda000c05912ea00047b4406b92ea2dc2034cda90e7225d45d94065aa4e000a005c00b000e1c3c03280690097000c2a78c29069e012caf084cd0a0a02ba034c00300ca002c21e8ee880cb002c022800680bb0dfc2f69606808b000c2a7870f069e012c01c92d9138a124402280cd1e8d011688388ef003100561bf85ed16ee2c84b488b6480170964003c00b1e4a001a005c05d008a3b6c00a806500ba578c0038c63008a1fe44f18ca5001617b4a4a400b8006002c00a804500ca01741438a5b00cf58dc59c405d800630a402e4065800e002c0228015007a017e76d81a91c0d017600a8045000e0e8c3fc89e3194a318c4088f071a3d016e8f48002808b002c020c1df000500f6076800280671fe46539322805732fc001400b80563e0c1108f8300163e9a015c003002a001c63180332bc61fe44f18ca5005606f497a80450bd22e8459f90f9173500ae019802b1da900ce0018015000e318c07682e918520e8c44a87f913c6329497a85ed007900560038811002a0c6200dc003069e21942a787290072012cb2d84cd088a578432791c52e29005600388110066511c02d803300360054003864b0082000c0f1871d00da168202dc003006606f400a403d967226045b44035a5a6000a019c0031852005200dc007102200cc001801501da006c76a40158006001c4088207002a) (ReplayFast.packedGroup 6 0x541d180070bda17c42f9837f145e2dc45838b6b149e32ec5b6832b13c627a44f08c3319ca32944e889b7183a097c28588a900b2095c4e4401b802200b400a8001006a006c18f8f7501ee200c06c83eb01025c6c2d3849f00da09d2016c04700220254016406b802a1f440004067805e019a01dca89007500b6035802d00463b52035c057005b00040088815002a00b2002c005032d000eb11800280cf5074001406581ae000a031c1330005017e51b800280bb58f40014059800a283a029d5d3000501464e78002809b28d4001404b97de000a01dc005018d00e60f18002806b0ce4001402f869e000a012c34b0005005600a8815000100560128014804f000c06d8bef272e11c417d402580060d3c01a40239852000a00dc0030672354c7ba80f701b2497200ac0010372000c005801503be008ca5b800303be001c01386ed00d6580c00d80250bda000c0ef8edb0b7616945828207051a3852013c003005e077c3db80071db6009c86180390b4a21ba01cd4930ff2278c6728bdb1a7e05da017c04b000500962198b6a8047000400a88190006077c012937a802b005476a8011800e004200dc003069e1bb4b369602802b000c00380d725ce000c00a800701ae006c0a6802f0045006e0018015000e035c3db801b005f1edc9de85b9029a152451d8b9b02ee2e7200dc003000e035c59c8a2f16d62da4583832b084205dc4f08b6d18ea01dc6748b64802b000c00380d705ed001e0018001071a588c0034013903221ba005c7bb0001001e0018001288203b41c6800707b63b54434892a800f000c076800128823a8c00385bb16b6000c00094411d4603b40058edb0b7601940f38bc68017000c000944106960e340768a8f1da90006001800b1852387c00a801b002600042dd90c306562c1200dc013145a0002005c0130002005400580310006005400581df0035009e01c804c8037000400980268017000400980150076002c63184a90036010c0ab8a490e7200bc334804100ba27e44fd89f31c5e362c66c89d1268a013403b864b149e1e942ad81ad022e01445a1832b162101460028739199a1a646cb850b1176516c22982cf05aa2c0c473896b039e14f471e402f80060004009802e8037000c0008013002a002c00d802f85d2152200ac0150006077c52d810f00150056009801505ed008e5b686f116d5004e00180ed00260024005805f1da9004e00180ed001200bc005c0150002004c011800b0099010e0ab891b0df65842005c01500160004009802300ee00c2005c0030002004c011803b1e12002c0ab808b06560a0470f8c2928ae019a011c0030026002c011970d020a07fc940927b0e7a447c37584a11db600de0018c3f2b720e7c2c14023800600dc0288c290046010a028c003006e002c13a805114b616bc1a64051806e010e00982f6806f004c00840198b5e09d2009c00300c603b476d800301da018c0df800301da018c03780190e16004a00cc00301da018ca5b8003001603b4367800700de018c1fe8001064a01443138037140e28145048e2f194a274402186410a7614840f28cad093a127c991801927ca0dbc0ea92af02060bf2021c04323da16ec39c8b56808700148528059169e2dac39c8823104a0dec2f880cb09621f0c3e58781155d00de001806301da21bc001800b00de018c313805300a2437407680710b7628ac5ab8b050e720b3c1e38c1903ca02cc01b91ed045a1a7450689f311f6049c496804280e3000c037800b00c6189c029805121ba03b436786c7145e4f445838b6b1086210466782cf0e7218940f280b3045a01fc47a807113f238bc6c782d31f2e0c4a038d09f104604442f888a880df018c03780451db60004003806300de011419290df00ab000c0f181a900aa1d5436184fd0a06119c34784c92e36090c1c5406f8006018c005827501da01b62dd806587122d8a031c041000d014e003800301da012e40681df1db501167f38002807b000c388843d008a3ba4025402980061c44b688db9019a00a40f8936480531c4401487e90fc20afc04d80ae8053104c2a840158006000419283908017002c00a8029007a0104000804d82620cac44e403d868e000a014c0010052010401cc0250063430c1959640804b000c01c8729004900a60148030807742c41958d7e8063152400040298006000406b8027877a0d7a011ca5b1db5005600180270046005451b8eda804f000c52d80148047000c0ef80158016011c001829f075a398c7c54011812e000a005c003000e009c0038001064a002c006c00303525bdc547800d03120fec92c854d26de446a006c00315de2a3a005c80d000f000c8bb84108003000479280012d76001c7c3800b218a003400a80111afe092c07587011f0e383407587010ff221043bb89e1183a020c0f492be802b000400590c5001a03ac3808f872d7604e47a687f913c627844978c75183a43740088d7f04960b3c53c80831ed2466466788ad00fe22dc46c88f51202005415185d114de06dc1b44015859e01d40db823304aa014c818401180023e1cb5d800b218a003407587010ff2278463a8029002242c4058902b20b100460008f870016431400680eb0e021fe44f08c7500520c6400387b51e8600548b8400d80023e1cb5d8007001a4a8c38480111afe092c1678223092e111c81e40118006)) (q (ReplayFast.packedGroup 5 0x24009800d08e6003c23b85ad007a1202007c0010026154c006c001002a000404c80010012004c012800f001a11dc23985ad0902153c0d491bf26de09c4990870f10fa005c3c6881925ca2b3c031400f801a00241ac400d800200140078017001211cc00585ed0ab6004c0128019114a0214332800d017e15fc4bc89f910560dbc547400d804a0e6442496f707ae003200cc001001211cc32b8012801f0014009814f001d005e00080132366026200ac517001205fa007c001001211cc2aa830300261c3c004800f06b10026000809900260a640008507008200041598001000a002403285550a2e13ec1b98015140a329408c8400802b000420e851709f60eec0858555002633f423b970d1fba00a2009c0010a0e000400980610131004e0098001000a001c00d84730032107400a851709f60eec1b9842b08061a6400e84770ab2007c39587890e4214e44f9863d0c7624c450391fb1afa0d8456c80170512258200fc00100be2bea00ec001000a006c2398019002a145c27d801106e610ac2018699101a1cac40e81e48037010400cc0150022000400284fb0a2e10742aa8a5103c9005600082b30002002c00c8473002a21f4215841d004a0b0c00e84770c6616b400d848107be188a00ec025101a003200dc001000a001c2ad84030d321cac45f89930bda13ec05a91190eee1e0c3c28121024a00744b08481002e1bcc4ec4019803e005600888190002002c2aa841d0c520054239855b0e42337c1ac40158016012c02d80330a06103a009c8190023000404c400b800204da003c0010a9500160008108800718e41e788428003000c18c88190001000e00186ed00a6006c00c80110006002c0028007002a241c02185ed1a8a023a001c0070032006c00880230b5e2ce4583842113c63294412836f0026000c5b540138016001c00c8011004616bc59c801b160e0cac6da85f3110a004c128842113c632944128383115623cc47588a7000a182c21089e3194a20941c189e1183a27a44e88ce50656280c8c7918314fe59946ec4023803600640058005000e2cec5848b65065617b46da40198e6e006402e8023002200542d790768047008c39c87370032001402e8b7c8037001400d82930001008e0168041002500660008815004600b40208005002a0062011c00500ae008c76d401b807e00b200cc0190699004e0028015218d0016000802d000a009c0118012800b01ac023801b0022001c00a80770d9e00140188db4800b002c0088015008e01dc00382870d8e006c00085ed06fe28bc5838b6b0656001475240478016004400d806b008e00541d180071b6a000440c8890808f) (ReplayFast.packedGroup 4 0x2220440048067103200040068007000a0794201841d001613ec00784730ab617b48f689f913e631d4496801509b61cac1e3801309ea480460c8a792a9e000c667822d02da23ec73f836906f208ca00ac001001211cc03d80dc801f000427d81e50806107400784db002601042aa4013801a0014a018958801f002403d87c7226207fc01a81850d0e003c39e970d094200da007c0690011002e00680050012000439b873900ba100a004c01100020014004803900160054239800f18c6156c2f6882313f225e4017804d0dc60142007c0170017000404c881100020034003800500121cdc01c86c3089a1cfc3a0842b0032120437b801508e6004c26d800f0a2e107432d87791082281c50289791b1632944a68ea91afa229c455896314aa231400585ed007615fa00cc0010132002401587371022005e00680050002003c28b842b083a1de47048224802b015c004401380020264408800d00021074215800f002a11cc3bc8012802b013c0044013800a000404c81e5103217b41c7400980120004010400f80020264408800101320024000800f090209340008025009211cc2db85ad0aaa015423b400f80120004022824c801b002400084c68013000404c80610002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  intro h44 h53 h58 h59 h64 h76 h84 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z3880,Z935,Z935⟩,Z1592,Z2356⟩,⟨⟨(R u71 Z301 71),Z3312,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),Z3962,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1752,Z2470⟩,⟨⟨(R u76 Z554 76),Z3524,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1324,Z4063,Z1324,Z1324⟩,(R u70 Z1947 70),Z2664⟩,⟨⟨(R u71 Z726 71),Z3719,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1494,(R Z4127 u53 53),Z1494,Z1494⟩,Z2161,Z2815⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z993 84),Z3910,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1623,Z2380⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3337,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),Z3978,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,(R u57 Z2503 57)⟩,⟨⟨Z590,Z3577,Z590,Z590⟩,⟨(R Z1373 u123 123),Z4079,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1993 71),(R u84 Z2688 84)⟩,⟨⟨Z775,Z3758,Z775,Z775⟩,⟨Z1523,Z4143,Z1523,Z1523⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z3926,Z1041,Z1041⟩,(R u1 Z1656 1),Z2409⟩,⟨⟨Z427,Z3412,Z427,Z427⟩,⟨Z1204,Z3998,Z1204,Z1204⟩,Z1841,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1408,Z4095,Z1408,Z1408⟩,Z2038,Z2768⟩,⟨⟨(R u65 Z821 65),Z3817,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1541,(R Z4159 u53 53),Z1541,Z1541⟩,(R u44 (R Z2246 u12 12) 44),Z2872⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3296,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1076 6),Z3942,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1721,Z2431⟩,⟨⟨Z474,Z3471,Z474,Z474⟩,⟨Z1277,Z4014,Z1277,Z1277⟩,(R Z1901 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3656,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1450 u61 61),Z4111,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2076 57),Z2792⟩,⟨⟨(R u84 Z884 84),Z3858,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1567,(R Z2324 u105 105),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3132 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z950,Z3884,Z950,Z950⟩,(R Z1611 u64 64),Z2360⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z3966,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1768,Z2477⟩,⟨⟨(R u76 Z564 76),Z3548,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1339,Z4067,Z1339,Z1339⟩,Z1958,Z2676⟩,⟨⟨(R u71 Z732 71),Z3727,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1500,Z4131,Z1500,Z1500⟩,(R (R Z2168 u105 105) u122 122),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3182 u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z1000 84),Z3914,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1629,Z2385⟩,⟨⟨(R u1 Z376 1),Z3373,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1172,Z3986,Z1172,Z1172⟩,Z1799,Z2548⟩,⟨⟨(R Z601 u5 5),Z3582,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1379,Z4083,Z1379,Z1379⟩,(R u71 Z2002 71),(R u84 Z2692 84)⟩,⟨⟨(R u76 Z784 76),Z3775,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨Z1529,Z4147,Z1529,Z1529⟩,(R (R Z2222 u105 105) u123 123),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 Z3240 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),(R Z3930 u53 53),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2413⟩,⟨⟨(R Z443 u12 12),Z3418,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1223 57),Z4002,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1849 u108 108),Z2595⟩,⟨⟨(R u6 Z653 6),Z3619,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u84 Z1412 84),Z4099,(R u84 Z1412 84),(R u84 Z1412 84)⟩,Z2048,(R Z2777 u53 53)⟩,⟨⟨Z845,Z3825,Z845,Z845⟩,⟨Z1549,Z4163,Z1549,Z1549⟩,Z2277,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3300,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1091 70),Z3950,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,Z2435⟩,⟨⟨(R Z498 u12 12),Z3489,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨Z1286,Z4051,Z1286,Z1286⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3680,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1454 u61 61),Z4115,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2083 57),Z2797⟩,⟨⟨Z898,Z3862,Z898,Z898⟩,Z1572,Z2332,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3142 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z981 84),Z3897,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1615,Z2367⟩,⟨⟨(R u71 Z313 71),Z3323,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),(R Z3970 u53 53),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,(R Z2484 u108 108)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3564,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R Z1347 u59 59),Z4071,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1973 7),(R u84 Z2680 84)⟩,⟨⟨Z755,Z3735,Z755,Z755⟩,⟨Z1510,(R Z4135 u53 53),Z1510,Z1510⟩,(R u44 Z2172 44),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 Z3187 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z3918,Z1004,Z1004⟩,Z1636,Z2392⟩,⟨⟨(R u1 Z385 1),Z3380,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1189 u20 20),Z3990,(R Z1189 u20 20),(R Z1189 u20 20)⟩,(R u44 Z1810 44),(R Z2565 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3593,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1399 u12 12) u20 20),Z4087,(R (R Z1399 u12 12) u20 20),(R (R Z1399 u12 12) u20 20)⟩,Z2011,(R u125 Z2735 125)⟩,⟨⟨(R u1 Z798 1),Z3784,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1533,Z4151,Z1533,Z1533⟩,(R u44 Z2228 44),Z2856⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3253 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1060 6),Z3934,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,Z2418⟩,⟨⟨Z453,Z3427,Z453,Z453⟩,⟨(R u57 Z1231 57),(R Z4006 u53 53),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1875 u5 5) u53 53),Z2610⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u84 Z1416 84),Z4103,(R u84 Z1416 84),(R u84 Z1416 84)⟩,Z2059,Z2783⟩,⟨⟨(R Z868 u20 20),Z3829,(R Z868 u20 20),(R Z868 u20 20)⟩,⟨Z1555,Z4167,Z1555,Z1555⟩,Z2289,Z2889⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3304,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1099 70),Z3954,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R u44 Z2440 44)⟩,⟨⟨(R u76 Z504 76),Z3500,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R Z1294 u58 58),Z4055,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),Z2649⟩,⟨⟨(R u7 Z704 7),Z3701,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1482,Z4119,Z1482,Z1482⟩,(R u44 Z2119 44),Z2803⟩,⟨⟨(R Z919 u20 20),Z3868,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1581,Z2337,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z987 84),Z3902,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1619,Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),Z3974,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨Z580,Z3570,Z580,Z580⟩,⟨Z1365,Z4075,Z1365,Z1365⟩,(R u7 Z1978 7),Z2684⟩,⟨⟨Z768,Z3746,Z768,Z768⟩,⟨Z1518,Z4139,Z1518,Z1518⟩,Z2181,Z2839⟩⟩,⟨⟨⟨Z88,(R Z3210 u122 122),Z88,Z88⟩,⟨Z1032,Z3922,Z1032,Z1032⟩,Z1640,Z2398⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u84 Z1196 84),Z3994,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1831,Z2583⟩,⟨⟨(R u6 Z638 6),Z3603,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u76 Z1404 76),Z4091,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2025,Z2764⟩,⟨⟨(R u1 Z806 1),Z3791,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1537,Z4155,Z1537,Z1537⟩,(R u44 Z2235 44),Z2860⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3292,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1069 6),Z3938,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,Z2425⟩,⟨⟨(R u76 Z460 76),Z3446,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1269,Z4010,Z1269,Z1269⟩,Z1884,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3644,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u76 Z1420 76),Z4107,(R u76 Z1420 76),(R u76 Z1420 76)⟩,(R u57 Z2067 57),Z2787⟩,⟨⟨Z876,Z3837,Z876,Z876⟩,Z1563,(R Z2301 u61 61),Z2899⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3308,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1105,Z3958,Z1105,Z1105⟩,Z1744,Z2463⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,⟨(R (R Z1319 u89 89) u122 122),Z4059,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2655⟩,⟨⟨(R u71 Z717 71),Z3710,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1490,Z4123,Z1490,Z1490⟩,Z2126,Z2811⟩,⟨⟨(R u84 Z928 84),Z3876,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1585,Z2345,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z3881,Z937,Z937⟩,Z1601,Z2357⟩,⟨⟨(R u71 Z302 71),Z3313,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z3963,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1754,Z2471⟩,⟨⟨(R u76 Z555 76),Z3545,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1328,Z4064,Z1328,Z1328⟩,(R u70 Z1949 70),(R Z2670 u20 20)⟩,⟨⟨(R u71 Z727 71),Z3721,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1496,Z4128,Z1496,Z1496⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z996 84),Z3911,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1624,Z2381⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3339,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),Z3983,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2541⟩,⟨⟨Z593,Z3578,Z593,Z593⟩,⟨(R (R Z1374 u89 89) u123 123),Z4080,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1994 71),(R u84 Z2689 84)⟩,⟨⟨(R u76 Z777 76),Z3759,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨Z1525,Z4144,Z1525,Z1525⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,Z3927,Z1043,Z1043⟩,Z1661,Z2410⟩,⟨⟨Z431,Z3413,Z431,Z431⟩,⟨(R u84 Z1207 84),Z3999,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R Z1846 u108 108),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3614,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u84 (R u76 Z1409 76) 84),Z4096,(R u84 (R u76 Z1409 76) 84),(R u84 (R u76 Z1409 76) 84)⟩,Z2042,Z2770⟩,⟨⟨(R u65 Z824 65),Z3820,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1543,(R Z4160 u53 53),Z1543,Z1543⟩,(R u44 (R Z2247 u12 12) 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3297,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1077 6),Z3947,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2432⟩,⟨⟨Z490,Z3472,Z490,Z490⟩,⟨Z1280,Z4048,Z1280,Z1280⟩,(R Z1902 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1451 u61 61),Z4112,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2078 57),Z2793⟩,⟨⟨(R u84 Z886 84),Z3859,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1569,Z2329,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z978 84),Z3886,(R u84 Z978 84),(R u84 Z978 84)⟩,(R Z1612 u64 64),Z2361⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z3967,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1769,Z2481⟩,⟨⟨(R u76 Z565 76),Z3550,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1344 u59 59),Z4068,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1965 7),(R u84 Z2677 84)⟩,⟨⟨Z735,Z3729,Z735,Z735⟩,⟨Z1502,Z4132,Z1502,Z1502⟩,(R (R Z2169 u108 108) u122 122),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z1001 84),Z3915,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1633,Z2386⟩,⟨⟨(R u1 Z377 1),Z3375,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1178,Z3987,Z1178,Z1178⟩,Z1800,Z2554⟩,⟨⟨(R Z602 u5 5),Z3585,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1382,Z4084,Z1382,Z1382⟩,(R u71 Z2003 71),(R u84 Z2693 84)⟩,⟨⟨Z789,Z3776,Z789,Z789⟩,⟨Z1530,(R Z4148 u53 53),Z1530,Z1530⟩,(R u44 Z2224 44),Z2853⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3245,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1053 u69 69),Z3931,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2414⟩,⟨⟨(R u76 Z448 76),Z3422,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1225 57),Z4003,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1850 u108 108),Z2598⟩,⟨⟨(R u70 Z661 70),Z3620,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u76 Z1413 76),Z4100,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2049,Z2780⟩,⟨⟨Z854,Z3826,Z854,Z854⟩,⟨Z1550,Z4164,Z1550,Z1550⟩,Z2280,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3301,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1093 70),Z3951,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,(R u44 Z2436 44)⟩,⟨⟨(R Z499 u12 12),Z3491,(R Z499 u12 12),(R Z499 u12 12)⟩,⟨(R Z1291 u58 58),Z4052,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3689,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u125 Z1469 125),Z4116,(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2086,Z2800⟩,⟨⟨Z911,Z3863,Z911,Z911⟩,Z1573,Z2333,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3143 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z982 84),Z3899,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1616,Z2368⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3324,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z3971,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,Z2485⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3566,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨(R Z1348 u59 59),(R Z4072 u53 53),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1974 7),Z2681⟩,⟨⟨(R Z760 u12 12),Z3737,(R Z760 u12 12),(R Z760 u12 12)⟩,⟨Z1511,Z4136,Z1511,Z1511⟩,(R u44 Z2175 44),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 Z3192 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3919,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1637,Z2394⟩,⟨⟨(R u1 Z386 1),Z3382,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u84 Z1190 84),Z3991,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1822,(R Z2566 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3595,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1400 u12 12) u20 20),Z4088,(R (R Z1400 u12 12) u20 20),(R (R Z1400 u12 12) u20 20)⟩,Z2017,(R u125 Z2740 125)⟩,⟨⟨(R u1 Z800 1),Z3786,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1534,Z4152,Z1534,Z1534⟩,(R u44 Z2229 44),Z2857⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3257,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1063 6),Z3935,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,Z2419⟩,⟨⟨Z454,Z3441,Z454,Z454⟩,⟨(R u57 Z1232 57),Z4007,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1879,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3635,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u76 Z1417 76),Z4104,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2060,Z2784⟩,⟨⟨(R u84 Z872 84),Z3830,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1558,(R Z2297 u61 61),Z2891⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3305,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1100 70),Z3955,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,(R u44 Z2442 44)⟩,⟨⟨(R u76 Z506 76),Z3501,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R Z1295 u58 58),Z4056,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨(R u7 Z706 7),Z3703,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1485,Z4120,Z1485,Z1485⟩,(R u44 Z2121 44),Z2804⟩,⟨⟨(R Z921 u20 20),Z3873,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1582,Z2339,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z989 84),Z3907,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1620,Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3331,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),Z3975,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,(R u57 Z2496 57)⟩,⟨⟨Z583,Z3572,Z583,Z583⟩,⟨(R (R Z1370 u89 89) u123 123),Z4076,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1979,Z2685⟩,⟨⟨Z769,Z3752,Z769,Z769⟩,⟨Z1519,Z4140,Z1519,Z1519⟩,Z2185,Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z3923,Z1035,Z1035⟩,(R u1 Z1644 1),Z2399⟩,⟨⟨(R u65 Z405 65),Z3388,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1198,Z3995,Z1198,Z1198⟩,Z1832,Z2586⟩,⟨⟨(R u6 Z641 6),Z3606,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1405,Z4092,Z1405,Z1405⟩,Z2028,Z2765⟩,⟨⟨(R u1 Z808 1),Z3792,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1538,Z4156,Z1538,Z1538⟩,(R u44 Z2237 44),Z2862⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3293,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1071 6),Z3939,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1715,Z2427⟩,⟨⟨(R u76 Z463 76),Z3462,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1270,Z4011,Z1270,Z1270⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3645,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u84 (R u76 Z1421 76) 84),(R Z4108 u53 53),(R u84 (R u76 Z1421 76) 84),(R u84 (R u76 Z1421 76) 84)⟩,(R u57 Z2070 57),Z2788⟩,⟨⟨Z878,Z3839,Z878,Z878⟩,Z1564,(R Z2302 u61 61),Z2900⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3309,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1110,Z3959,Z1110,Z1110⟩,Z1745,Z2464⟩,⟨⟨Z516,Z3519,Z516,Z516⟩,⟨(R (R Z1320 u89 89) u122 122),Z4060,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2658⟩,⟨⟨(R u71 Z720 71),Z3713,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1491,Z4124,Z1491,Z1491⟩,(R u44 Z2128 44),Z2812⟩,⟨⟨(R u84 Z929 84),Z3877,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1586,Z2346,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3103 u108 108) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z939,Z3882,Z939,Z939⟩,(R Z1609 u64 64),Z2358⟩,⟨⟨(R u71 Z303 71),Z3314,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),Z3964,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,Z2475⟩,⟨⟨(R u76 Z556 76),Z3546,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1330,Z4065,Z1330,Z1330⟩,(R u70 Z1950 70),Z2674⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1497,Z4129,Z1497,Z1497⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z998 84),Z3912,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1626,Z2382⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,Z3984,Z1158,Z1158⟩,Z1796,Z2542⟩,⟨⟨Z596,Z3579,Z596,Z596⟩,⟨Z1375,Z4081,Z1375,Z1375⟩,(R u71 Z1997 71),Z2690⟩,⟨⟨(R u76 Z778 76),Z3762,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨Z1526,Z4145,Z1526,Z1526⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z3928,Z1045,Z1045⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨Z440,Z3415,Z440,Z440⟩,⟨Z1213,Z4000,Z1213,Z1213⟩,(R Z1847 u108 108),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3615,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u84 Z1410 84),(R Z4097 u53 53),(R u84 Z1410 84),(R u84 Z1410 84)⟩,Z2043,Z2771⟩,⟨⟨(R u65 Z830 65),Z3823,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1544,(R Z4161 u53 53),Z1544,Z1544⟩,(R u44 (R Z2248 u12 12) 44),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3298,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1086 70),Z3948,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,Z2433⟩,⟨⟨Z493,Z3479,Z493,Z493⟩,⟨Z1281,Z4049,Z1281,Z1281⟩,Z1905,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1452 u61 61),Z4113,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2080 57),Z2794⟩,⟨⟨Z889,Z3860,Z889,Z889⟩,Z1570,Z2330,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z979 84),Z3895,(R u84 Z979 84),(R u84 Z979 84)⟩,(R Z1613 u64 64),Z2362⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z3968,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,(R Z2482 u108 108)⟩,⟨⟨(R u76 Z574 76),Z3551,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1345 u59 59),Z4069,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1967 7),Z2678⟩,⟨⟨Z739,Z3732,Z739,Z739⟩,⟨Z1508,Z4133,Z1508,Z1508⟩,Z2170,Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z1002 84),Z3916,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1634,Z2388⟩,⟨⟨(R u1 Z379 1),Z3376,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1184 u20 20),Z3988,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u44 Z1801 44),(R Z2562 u58 58)⟩,⟨⟨Z607,Z3589,Z607,Z607⟩,⟨Z1388,(R Z4085 u53 53),Z1388,Z1388⟩,(R u71 Z2004 71),Z2694⟩,⟨⟨Z792,Z3778,Z792,Z792⟩,⟨Z1531,Z4149,Z1531,Z1531⟩,(R u44 Z2225 44),Z2854⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3247,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1054 u69 69),Z3932,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,Z2415⟩,⟨⟨(R u76 Z450 76),Z3424,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1226 57),Z4004,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1851 u108 108),Z2601⟩,⟨⟨(R u70 Z664 70),Z3629,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1414,Z4101,Z1414,Z1414⟩,Z2051,Z2781⟩,⟨⟨Z863,Z3827,Z863,Z863⟩,⟨Z1552,Z4165,Z1552,Z1552⟩,Z2281,Z2887⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3302,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1095 70),Z3952,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2437⟩,⟨⟨(R u76 Z501 76),Z3495,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1292 u58 58),Z4053,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),Z2647⟩,⟨⟨(R u7 Z701 7),Z3690,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1475 u89 89),Z4117,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2117,Z2801⟩,⟨⟨Z913,Z3864,Z913,Z913⟩,Z1578,Z2335,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3144 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z984 84),Z3900,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1617,Z2369⟩,⟨⟨Z315,Z3325,Z315,Z315⟩,⟨(R u71 Z1144 71),Z3972,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,(R Z2486 u108 108)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3568,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1354,Z4073,Z1354,Z1354⟩,(R u7 Z1976 7),(R u84 Z2682 84)⟩,⟨⟨(R Z761 u12 12),Z3739,(R Z761 u12 12),(R Z761 u12 12)⟩,⟨Z1512,Z4137,Z1512,Z1512⟩,(R u44 Z2177 44),Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3194 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3920,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1638,Z2395⟩,⟨⟨Z391,Z3384,Z391,Z391⟩,⟨Z1191,Z3992,Z1191,Z1191⟩,Z1826,(R Z2567 u58 58)⟩,⟨⟨Z633,Z3596,Z633,Z633⟩,⟨Z1402,Z4089,Z1402,Z1402⟩,Z2019,(R Z2749 u113 113)⟩,⟨⟨(R u1 Z802 1),Z3787,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1535,(R Z4153 u53 53),Z1535,Z1535⟩,(R u44 Z2231 44),Z2858⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3262 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1065 6),Z3936,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,Z2420⟩,⟨⟨Z457,Z3443,Z457,Z457⟩,⟨(R u57 Z1234 57),Z4008,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1880,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3641,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u84 (R u76 Z1418 76) 84),Z4105,(R u84 (R u76 Z1418 76) 84),(R u84 (R u76 Z1418 76) 84)⟩,Z2061,Z2785⟩,⟨⟨(R u84 Z873 84),Z3833,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1561,(R Z2299 u61 61),Z2895⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3306,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1102 70),Z3956,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,(R u44 Z2448 44)⟩,⟨⟨(R u76 Z507 76),Z3505,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4057,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2652⟩,⟨⟨Z709,Z3707,Z709,Z709⟩,⟨Z1487,Z4121,Z1487,Z1487⟩,Z2122,Z2805⟩,⟨⟨(R u84 Z925 84),Z3874,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1583,Z2341,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 Z3155 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z990 84),Z3908,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1621,Z2377⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3333,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),Z3976,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,(R u57 Z2497 57)⟩,⟨⟨Z584,Z3574,Z584,Z584⟩,⟨(R (R Z1371 u89 89) u123 123),Z4077,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1988 71),(R u84 Z2686 84)⟩,⟨⟨(R u76 Z771 76),Z3756,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨Z1520,Z4141,Z1520,Z1520⟩,(R Z2196 u59 59),Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z3924,Z1037,Z1037⟩,(R u1 Z1649 1),Z2401⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3390,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u84 Z1200 84),Z3996,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1835,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3608,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u84 Z1406 84),Z4093,(R u84 Z1406 84),(R u84 Z1406 84)⟩,Z2033,Z2766⟩,⟨⟨(R u1 Z811 1),Z3794,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1539,Z4157,Z1539,Z1539⟩,(R u44 Z2240 44),Z2863⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3294,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1073 6),Z3940,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1716,Z2429⟩,⟨⟨Z466,Z3469,Z466,Z466⟩,⟨Z1271,Z4012,Z1271,Z1271⟩,Z1895,Z2626⟩,⟨⟨(R u70 Z679 70),Z3651,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1428,Z4109,Z1428,Z1428⟩,(R u57 Z2072 57),Z2790⟩,⟨⟨Z880,Z3841,Z880,Z880⟩,Z1565,(R u125 Z2305 125),Z2902⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3310,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1113 7),Z3960,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2465⟩,⟨⟨Z519,Z3521,Z519,Z519⟩,⟨(R Z1321 u122 122),Z4061,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2659⟩,⟨⟨(R u71 Z721 71),Z3716,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1492,Z4125,Z1492,Z1492⟩,(R u44 Z2130 44),Z2813⟩,⟨⟨(R u84 Z931 84),Z3878,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1587,Z2348,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3104 u108 108) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z942,Z3883,Z942,Z942⟩,(R Z1610 u64 64),Z2359⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1124 7),Z3965,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,Z2476⟩,⟨⟨(R u76 Z558 76),Z3547,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1333,Z4066,Z1333,Z1333⟩,(R u70 Z1951 70),Z2675⟩,⟨⟨(R u71 Z730 71),Z3725,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1499,Z4130,Z1499,Z1499⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3181 u58 58) u61 61) u64 64),Z35,Z35⟩,⟨(R u84 Z999 84),Z3913,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1628,Z2383⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,Z3985,Z1163,Z1163⟩,Z1798,Z2545⟩,⟨⟨Z599,Z3581,Z599,Z599⟩,⟨Z1376,Z4082,Z1376,Z1376⟩,(R u71 Z1999 71),(R u84 Z2691 84)⟩,⟨⟨Z781,Z3763,Z781,Z781⟩,⟨Z1528,Z4146,Z1528,Z1528⟩,(R (R Z2221 u108 108) u123 123),Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,(R Z3929 u53 53),Z1048,Z1048⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨(R Z442 u12 12),Z3417,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u57 Z1220 57),Z4001,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,Z2594⟩,⟨⟨(R u6 Z651 6),Z3616,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u76 Z1411 76),Z4098,(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2045,(R Z2776 u53 53)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3824,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1547,Z4162,Z1547,Z1547⟩,Z2276,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3299,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z3949,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,Z2434⟩,⟨⟨(R Z496 u12 12),Z3488,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1283,Z4050,Z1283,Z1283⟩,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1453 u61 61),Z4114,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2081 57),Z2796⟩,⟨⟨Z896,Z3861,Z896,Z896⟩,Z1571,Z2331,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z980 84),Z3896,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1614,Z2366⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),(R Z3969 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,(R Z2483 u108 108)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3563,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R Z1346 u59 59),Z4070,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1968 7),Z2679⟩,⟨⟨Z749,Z3733,Z749,Z749⟩,⟨Z1509,Z4134,Z1509,Z1509⟩,(R u44 Z2171 44),Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3186 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z1003 84),Z3917,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1635,Z2390⟩,⟨⟨(R u1 Z383 1),Z3378,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1186 u20 20),Z3989,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u44 Z1804 44),(R Z2563 u58 58)⟩,⟨⟨Z612,Z3591,Z612,Z612⟩,⟨(R Z1398 u12 12),Z4086,(R Z1398 u12 12),(R Z1398 u12 12)⟩,Z2005,(R u125 Z2728 125)⟩,⟨⟨(R u1 Z795 1),Z3780,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1532,Z4150,Z1532,Z1532⟩,(R u44 Z2226 44),Z2855⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3251 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z3933,Z1057,Z1057⟩,Z1696,Z2416⟩,⟨⟨(R u76 Z451 76),Z3425,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1229 57),(R Z4005 u53 53),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2607⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u84 (R u76 Z1415 76) 84),Z4102,(R u84 (R u76 Z1415 76) 84),(R u84 (R u76 Z1415 76) 84)⟩,Z2054,Z2782⟩,⟨⟨(R Z866 u20 20),Z3828,(R Z866 u20 20),(R Z866 u20 20)⟩,⟨Z1553,Z4166,Z1553,Z1553⟩,Z2283,Z2888⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3303,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1097 70),Z3953,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,Z2439⟩,⟨⟨(R u76 Z503 76),Z3498,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R Z1293 u58 58),Z4054,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2648⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1481,(R Z4118 u53 53),Z1481,Z1481⟩,(R u44 Z2118 44),Z2802⟩,⟨⟨Z916,Z3866,Z916,Z916⟩,Z1579,Z2336,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z986 84),Z3901,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1618,Z2371⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3327,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),Z3973,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,(R Z2487 u108 108)⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3569,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1356,Z4074,Z1356,Z1356⟩,(R u7 Z1977 7),(R u84 Z2683 84)⟩,⟨⟨Z763,Z3742,Z763,Z763⟩,⟨Z1513,Z4138,Z1513,Z1513⟩,(R u44 Z2179 44),Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3200,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1031,Z3921,Z1031,Z1031⟩,Z1639,Z2396⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u84 Z1194 84),Z3993,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1828,Z2579⟩,⟨⟨(R u6 Z635 6),Z3602,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u84 Z1403 84),Z4090,(R u84 Z1403 84),(R u84 Z1403 84)⟩,Z2023,Z2753⟩,⟨⟨(R u1 Z804 1),Z3789,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1536,Z4154,Z1536,Z1536⟩,(R u44 Z2234 44),Z2859⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3291,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1067 6),Z3937,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1707,Z2421⟩,⟨⟨(R u76 Z459 76),Z3445,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1235 57),Z4009,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1881,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3642,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u84 Z1419 84),Z4106,(R u84 Z1419 84),(R u84 Z1419 84)⟩,Z2063,Z2786⟩,⟨⟨(R u84 Z875 84),Z3835,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1562,(R Z2300 u61 61),Z2897⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3307,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1103 70),Z3957,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1743,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z510 76),Z3506,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4058 u53 53),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2653⟩,⟨⟨(R u71 Z714 71),Z3708,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1488,Z4122,Z1488,Z1488⟩,Z2124,Z2806⟩,⟨⟨(R u84 Z926 84),Z3875,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1584,Z2343,(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z992 84),Z3909,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1622,Z2379⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3335,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),Z3977,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨Z587,Z3575,Z587,Z587⟩,⟨(R (R Z1372 u89 89) u123 123),Z4078,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2687⟩,⟨⟨(R u76 Z772 76),Z3757,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨Z1522,(R Z4142 u53 53),Z1522,Z1522⟩,Z2214,Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z3925,Z1039,Z1039⟩,(R u1 Z1655 1),Z2404⟩,⟨⟨Z421,Z3408,Z421,Z421⟩,⟨(R u84 Z1202 84),Z3997,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1837,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3610,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u76 Z1407 76),Z4094,(R u76 Z1407 76),(R u76 Z1407 76)⟩,Z2034,Z2767⟩,⟨⟨Z814,Z3816,Z814,Z814⟩,⟨Z1540,(R Z4158 u53 53),Z1540,Z1540⟩,(R u44 (R Z2245 u12 12) 44),Z2866⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3295,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1074 6),Z3941,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2430⟩,⟨⟨Z472,Z3470,Z472,Z472⟩,⟨Z1274,Z4013,Z1274,Z1274⟩,(R Z1900 u69 69),Z2639⟩,⟨⟨Z686,Z3653,Z686,Z686⟩,⟨Z1440,Z4110,Z1440,Z1440⟩,(R u57 Z2074 57),Z2791⟩,⟨⟨(R u84 Z882 84),Z3854,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1566,(R u125 Z2318 125),Z2903⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3311,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),Z3961,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2469⟩,⟨⟨Z526,Z3522,Z526,Z526⟩,⟨Z1322,Z4062,Z1322,Z1322⟩,(R u70 Z1946 70),Z2661⟩,⟨⟨(R u71 Z723 71),Z3718,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1493,Z4126,Z1493,Z1493⟩,(R Z2142 u58 58),Z2814⟩,⟨⟨(R u84 Z933 84),Z3879,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1589,Z2351,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
