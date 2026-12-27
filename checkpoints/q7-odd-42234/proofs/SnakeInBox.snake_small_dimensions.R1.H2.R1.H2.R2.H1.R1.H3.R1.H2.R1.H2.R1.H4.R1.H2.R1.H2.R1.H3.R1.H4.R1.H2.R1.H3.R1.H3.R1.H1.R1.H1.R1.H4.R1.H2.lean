import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 1044953874766045320) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 15301910628) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 6376071191) (lf 141303419363537)) (node (node (lf 1270064574955225115) (lf 131951596797976) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 66524279136281) (lf 123709890977949) (lf 141304224686305)) (node (node (lf 123705863938201) (lf 136353669906516) (lf 123705863938201) (lf 123705863938201)) (lf 16980091037) (lf 129757943210180) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (lf 1342130966160048171) (lf 14027432133) (lf 139104127639757)) (node (node (lf 7822122132367603810436) (lf 15033491552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16174686377) (lf 136904298930389) (lf 3031090)) (node (node (lf 6241361947) (lf 100067638165556) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 9298167940976811278492) (lf 3178761)) (node (node (lf 95119098552483) (lf 128658162139236) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 66527500738601) (lf 3211577))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 1513262256791060496) (lf 7584211051)) (node (node (lf 819742003801809030) (lf 12483436602) (lf 819742003801809030) (lf 819742003801809030)) (lf 11363464594523139899412) (lf 190221820592219) (lf 1153058409375531192)) (node (node (lf 8117414157133615939732) (lf 123157516910646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487979) (lf 122610177917086) (lf 3195157)) (node (lf 161631296618535) (lf 12685025441) (lf 132506789388457) (lf 3342673))) (node (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 8855446076609772716176) (lf 1974385)) (node (node (lf 101715094462613) (lf 16107315312) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 51133398294557) (lf 17249050845)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 8302034753247350751392) (lf 3178789)) (node (lf 22542605918217) (lf 125908377247941) (lf 199018987487339) (lf 3539291)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 101716705222821) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 1243039678521868309) (lf 16644087928) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1450033) (lf 6510288981) (lf 132507057856689)) (node (node (lf 102814874558611) (lf 100066832859176) (lf 102814874558611) (lf 102814874558611)) (lf 66524279021593) (lf 139103053766861) (lf 17249018097)) (node (node (lf 11208532131) (lf 15436824666) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 129757741613220) (lf 3391797))) (node (node (node (lf 237585) (lf 3482023) (lf 237585) (lf 237585)) (lf 129205167022243) (lf 15906480325) (lf 132507057823917)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 136903762026649) (lf 206716307046456)) (node (node (lf 6241361941) (lf 119858847760436) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 6510338139) (lf 3195149)) (node (node (lf 125905692565667) (lf 15705358442) (lf 125905692565667) (lf 125905692565667)) (lf 12819341489) (lf 132506789404901) (lf 3440955))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 11611234469) (lf 132505178595533) (lf 132507192090855)) (node (node (lf 31337759301653) (lf 14228267092) (lf 31337759301653) (lf 31337759301653)) (lf 846777897163456660) (lf 14967087323) (lf 2072763)) (node (node (lf 4228128799) (lf 131953610063926) (lf 4228128799) (lf 4228128799)) (lf 34638576050203) (lf 53332555735073) (lf 3227927)) (node (lf 127004935774371) (lf 17248493745) (lf 136905372803273) (lf 3473749))) (node (node (node (lf 401425) (lf 1106053) (lf 401425) (lf 401425)) (lf 7449468971) (lf 1531274456747122708) (lf 62129856716849)) (node (node (lf 101715631349909) (lf 16912621692) (lf 101715631349909) (lf 101715631349909)) (lf 105015642742935) (lf 68725987057749) (lf 141304224653533)) (node (node (lf 14966841503) (lf 15302459492) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 9445746396616225063072) (lf 3211559)) (node (lf 57728185999397) (lf 1026937276964839556) (lf 16040960235) (lf 3342685)))) (node (node (node (node (lf 1351813) (lf 3506539) (lf 1351813) (lf 1351813)) (lf 128104984289417) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 99516339626131) (lf 10201653272) (lf 99516339626131) (lf 99516339626131)) (lf 11216124826914795126800) (lf 6510288921) (lf 141303419314353)) (node (node (lf 120407194820755) (lf 119858042454056) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974313) (lf 123709890928797) (lf 3219847)) (node (node (lf 1351717) (lf 138553095848026) (lf 1351717) (lf 1351717)) (lf 4228309039) (lf 130857454854310) (lf 3522869))) (node (node (node (lf 630813) (lf 3424627) (lf 630813) (lf 630813)) (lf 1053944578930204834) (lf 14966989007) (lf 139104127590573)) (node (node (lf 3691241495) (lf 10201735192) (lf 3691241495) (lf 3691241495)) (lf 33538661834789) (lf 136903761928345) (lf 141303956185305)) (node (node (lf 12684861595) (lf 128654940913716) (lf 12684861595) (lf 12684861595)) (lf 16711622825) (lf 6510338079) (lf 3326221)) (node (node (lf 125906229469349) (lf 131957099724906) (lf 125906229469349) (lf 125906229469349)) (lf 12819308705) (lf 136905372803303) (lf 3277117))) (node (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 123709085556937) (lf 132507192058031)) (node (node (lf 48929945329673) (lf 15033573472) (lf 48929945329673) (lf 48929945329673)) (lf 103366241058964) (lf 999920078253801626) (lf 138554170359994)) (node (node (lf 6375596059) (lf 116560715481146) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 12986944728738332016672) (lf 3490073)) (node (lf 100617059360931) (lf 1153025970829459632) (lf 9150666052579048063176) (lf 3408215))) (node (node (node (lf 1450129) (lf 11275378728) (lf 1450129) (lf 1450129)) (lf 91277957943850287122169894) (lf 119311307415701) (lf 13577312605488510795824)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 68725718556749) (lf 25636487230)) (node (node (lf 53328528777241) (lf 16644636792) (lf 53328528777241) (lf 53328528777241)) (lf 12685107357) (lf 1603340847951945764) (lf 3424553)) (node (lf 89464347826474012186542088) (lf 114912455598217) (lf 1941613) (lf 3440993)))) (node (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 14027432139) (lf 132507057873069)) (node (node (lf 117108525703317) (lf 12483354682) (lf 117108525703317) (lf 117108525703317)) (lf 16174686383) (lf 66526426865689) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 128654135607336) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 139103053717661) (lf 3482023)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (lf 12819325103) (lf 15973802150) (lf 3473719))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 4094009387) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 100615985504407) (lf 12080783412) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286613) (lf 1117012018828214424) (lf 140754200363224)) (node (node (lf 14832378013) (lf 102266795671606) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 778271) (lf 3260687)) (node (node (lf 8412526040113556504708) (lf 138554572243056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248542881) (lf 136904835915945) (lf 3350935))) (node (node (node (lf 1695879) (lf 3539325) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 8265082710607389065360) (lf 1080995317913796782)) (node (node (lf 84628054252200188107210760) (lf 1884305) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638307680279) (lf 68725987057755) (lf 208915598770236)) (node (node (lf 10805829787) (lf 15436562490) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 123709890961569) (lf 3277083)) (node (lf 6715398561535624495238) (lf 1153024871049330848) (lf 9150666052579047833768) (lf 3359067))) (node (node (node (lf 10403111059) (lf 1638533) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 120960776315028) (lf 132507192107217)) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 105181121517887267174711324) (lf 210014103650366)) (node (node (lf 10805829785) (lf 125358553464916) (lf 10805829785) (lf 10805829785)) (lf 12685058221) (lf 130307766132933) (lf 3162411)) (node (lf 101716168335525) (lf 1044953874766045380) (lf 68726792478821) (lf 3375461))))) (node (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 8560262142083443753096) (lf 68727060930661)) (node (node (lf 46732801155093) (lf 1884293) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 778263) (lf 141303419363505)) (node (node (lf 87421711769747) (lf 136349643374616) (lf 87421711769747) (lf 87421711769747)) (lf 31339638497305) (lf 121510733455565) (lf 17249050865)) (node (node (lf 15100813469) (lf 138552693194836) (lf 15100813469) (lf 15100813469)) (lf 139100905971885) (lf 129757943210148) (lf 3211569))) (node (node (node (lf 6198790635083801870468) (lf 3408241) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1342130966965354539) (lf 14832771277) (lf 139104127639725)) (node (node (lf 7822230218758660702340) (lf 15301927012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8855234388183685070992) (lf 123709622493337) (lf 2039929)) (node (node (lf 2214830101) (lf 102266661453876) (lf 2214830101) (lf 2214830101)) (lf 12416622761) (lf 9298154428528259072156) (lf 3211529)) (node (node (lf 99517145063587) (lf 131956697071716) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 66528037642281) (lf 3309881))) (node (node (node (lf 1679533) (lf 3473785) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 1513271052884082704) (lf 7584210991)) (node (node (lf 819742003734659206) (lf 1638417) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363464596172608667668) (lf 1558297154291458074) (lf 1153058409375531192)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (lf 33539064487963) (lf 1843297) (lf 3227925)) (node (lf 161631833538599) (lf 17248526513) (lf 136904835899593) (lf 3375445))) (node (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 1744981) (lf 62129856946281)) (node (node (lf 119307280507029) (lf 16643981329) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579116744491030) (lf 68725718605901) (lf 16980484317)) (node (node (lf 12819095707) (lf 14228717652) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 9445746397716005191840) (lf 3227941)) (node (lf 26940786663433) (lf 954875284611965060) (lf 1630363545496281130) (lf 3178845)))) (node (node (node (node (lf 89070240841860) (lf 3391851) (lf 89070240841860) (lf 89070240841860)) (lf 97318121808009) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 86321931657363) (lf 16912523388) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 8120901717) (lf 141303419347153)) (node (node (lf 120407060603027) (lf 102265856147496) (lf 120407060603027) (lf 120407060603027)) (lf 11511025036863824265240) (lf 139103053766813) (lf 17249018081)) (node (node (lf 11476967587) (lf 128657491050586) (lf 11476967587) (lf 11476967587)) (lf 4228341815) (lf 1062977070777794724) (lf 3424565))) (node (node (node (lf 368657) (lf 3539313) (lf 368657) (lf 368657)) (lf 837765199746654370) (lf 15906611405) (lf 139104396091597)) (node (node (lf 30238650343447) (lf 16644104312) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 136904298930377) (lf 206716306915384)) (node (node (lf 6241624093) (lf 123157382692916) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 6510338139) (lf 3244301)) (node (node (lf 125906229436579) (lf 16108011632) (lf 125906229436579) (lf 125906229436579)) (lf 12819341473) (lf 136904835916005) (lf 3506491))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (lf 12684992683) (lf 123709085573321) (lf 132507192090831)) (node (node (lf 18143619768329) (lf 14630469649) (lf 18143619768329) (lf 18143619768329)) (lf 103366442524836) (lf 14832853147) (lf 1925339)) (node (node (lf 6375612447) (lf 136351656640566) (lf 6375612447) (lf 6375612447)) (lf 32439015923739) (lf 12986944728738600517712) (lf 3277079)) (node (lf 100617059377319) (lf 17248493729) (lf 136905372803241) (lf 3490133))) (node (node (node (lf 663569) (lf 1089553) (lf 663569) (lf 663569)) (lf 4228243495) (lf 1531274456747122708) (lf 13577312605488510992464)) (node (node (lf 119307817394325) (lf 92369177608216) (lf 119307817394325) (lf 119307817394325)) (lf 104465954168998) (lf 53332555767837) (lf 1153060608667254972)) (node (node (lf 8191210140627843104918) (lf 1884360) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734477227884572) (lf 1876069) (lf 3227943)) (node (lf 89462576903014139050622984) (lf 8412670172896167501956) (lf 15906726059) (lf 3318163)))) (node (node (node (node (lf 1613957) (lf 3309933) (lf 1613957) (lf 1613957)) (lf 6789194545579406164104) (lf 6241787981) (lf 132507057873125)) (node (node (lf 117108525670547) (lf 11275395112) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914660876304) (lf 8120901657) (lf 132506789224625)) (node (node (lf 837756402579759250) (lf 123156577386536) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 139103322218701) (lf 3350935)) (node (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 4228309023) (lf 130857454854310) (lf 3359031))) (node (node (node (lf 630829) (lf 3473779) (lf 630829) (lf 630829)) (lf 1053944579064422562) (lf 16040730831) (lf 9298240007368016167116)) (node (node (lf 1252030385236410391) (lf 11274616849) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 33538661834773) (lf 1117015867454554312) (lf 141303956185273)) (node (node (lf 14832345243) (lf 131953475846196) (lf 14832345243) (lf 14832345243)) (lf 16711622809) (lf 778331) (lf 3162383)) (node (node (lf 125906229502117) (lf 136355146301546) (lf 125906229502117) (lf 125906229502117)) (lf 17248542905) (lf 132506789404873) (lf 3162431))) (node (node (node (lf 1695889) (lf 3441021) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 132505178579145) (lf 131407411994831)) (node (node (lf 84628054144109948558278664) (lf 15301640209) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 846777897163456660) (lf 1810525) (lf 2072701)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 12986944727638820388896) (lf 3522841)) (node (lf 127005338427555) (lf 1153025970829459616) (lf 9150666052579048063144) (lf 3424599))) (node (node (node (lf 1712273) (lf 12080685108) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 121510330671253) (lf 13577312605488242360368)) (node (node (lf 7969822186296669536392) (lf 13423018008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465886920854) (lf 68725718556701) (lf 25636356158)) (node (node (lf 10625473221738958618640) (lf 16913072252) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980091067) (lf 1603340847951945764) (lf 3457321)) (node (lf 89464347826477860678582280) (lf 128107668906181) (lf 62129722712165) (lf 3473761)))) (node (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 13758980293) (lf 139104127639781)) (node (node (lf 117110136316053) (lf 1638535) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 66526963769369) (lf 9445818464107209818288)) (node (node (lf 2214830107) (lf 131952670539816) (lf 2214830107) (lf 2214830107)) (lf 16711622839) (lf 9298167940976811344076) (lf 3514795)) (node (node (lf 1315079681447624741) (lf 136354475212896) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 12819325087) (lf 1908841) (lf 3506487))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 1071978771065200842) (lf 9298226494919463764140)) (node (node (lf 100615985488019) (lf 12214255633) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608782372) (lf 1117015867454455960) (lf 140754200363192)) (node (node (lf 12684861589) (lf 13423263798) (lf 12684861589) (lf 12684861589)) (lf 34638710399027) (lf 123710025195727) (lf 3293455)) (node (node (lf 8412526040113757855876) (lf 138555109113976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685090993) (lf 128108608430249) (lf 3547567))) (node (node (node (lf 1433759) (lf 3359103) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 8855378520966094717072) (lf 1080995317913600174)) (node (node (lf 84628054252200188107194376) (lf 15704342545) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638307581975) (lf 53332555816989) (lf 208915598639164)) (node (node (lf 10805829783) (lf 128655343566906) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 123709890896033) (lf 3178785)) (node (lf 8486285992611741450374) (lf 117111747322053) (lf 9150666052578913616040) (lf 3391835))) (node (node (node (lf 84672462880915) (lf 14228168788) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 118761551593620) (lf 132507192107185)) (node (node (lf 50031738724379) (lf 125354526933016) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 123709890978005) (lf 141304224751857)) (node (node (lf 123705863954585) (lf 15436775508) (lf 123705863954585) (lf 123705863954585)) (lf 12685058205) (lf 130307766132901) (lf 3195179)) (node (lf 92919941079177) (lf 972891882211803272) (lf 59930565189709) (lf 3391845))))) (node (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (lf 128105521160359) (lf 120410416455883) (lf 62129722662989)) (node (node (lf 46732801187861) (lf 15704563818) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 188022797303830) (lf 132507191877809)) (node (node (lf 102815008792731) (lf 138548666662936) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 139103053766869) (lf 17249050849)) (node (node (lf 15100813465) (lf 123159932829786) (lf 15100813465) (lf 15100813465)) (lf 139100905971869) (lf 1062977070777794724) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 3441009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 15906513101) (lf 139104396091621)) (node (node (lf 7822230220957683957892) (lf 1884295) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421747) (lf 136903762026697) (lf 66527500640313)) (node (node (lf 4093911069) (lf 13423247412) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 9298167940976408625308) (lf 3227913)) (node (node (lf 125905424130211) (lf 136354743648356) (lf 125905424130211) (lf 125905424130211)) (lf 860289795624386718) (lf 1621361844068098148) (lf 3359035))) (node (node (node (lf 918828892453732484) (lf 3506553) (lf 918828892453732484) (lf 918828892453732484)) (lf 97318390292645) (lf 114912858317001) (lf 7449960495)) (node (node (lf 1253401) (lf 1638545) (lf 1253401) (lf 1253401)) (lf 101716973625493) (lf 1558297154291458074) (lf 2072811)) (node (node (lf 2214846491) (lf 15436529718) (lf 2214846491) (lf 2214846491)) (lf 34638576115755) (lf 53332690051153) (lf 3277077)) (node (lf 96218610196643) (lf 17248526497) (lf 136904835899561) (lf 3391829))) (node (node (node (lf 139273) (lf 3506559) (lf 139273) (lf 139273)) (lf 3154468903) (lf 51133264076821) (lf 62129856946257)) (node (node (lf 119307817394327) (lf 16644186232) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091751) (lf 68725718605853) (lf 16980484285)) (node (node (lf 12819095703) (lf 14631370842) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 9445746397716005126304) (lf 3309861)) (node (lf 57728185999399) (lf 1026932878649892996) (lf 199018853261354) (lf 3195229)))) (node (node (node (node (lf 1122437) (lf 3441003) (lf 1122437) (lf 1122437)) (lf 128104984289445) (lf 128656686547147) (lf 68726792429645)) (node (node (lf 99516071190675) (lf 1105937) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 5973385241) (lf 141303419347121)) (node (node (lf 120409073885339) (lf 13423149096) (lf 120409073885339) (lf 120409073885339)) (lf 11511308765289750364184) (lf 123709890928845) (lf 17248952545)) (node (node (lf 11476983971) (lf 131956025983066) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 131407277777063) (lf 3473717))) (node (node (node (lf 630801) (lf 3359091) (lf 630801) (lf 630801)) (lf 1053937981860438178) (lf 8707854109071898132676) (lf 139104396091565)) (node (node (lf 2080579607) (lf 16912539772) (lf 2080579607) (lf 2080579607)) (lf 33538930286643) (lf 123709622395033) (lf 1693419987324829752)) (node (node (lf 10805813403) (lf 125356405981236) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 794719) (lf 3260685)) (node (node (lf 99517413531813) (lf 16644882552) (lf 99517413531813) (lf 99517413531813)) (lf 17248542909) (lf 128108608659657) (lf 3522875))) (node (node (node (lf 148437157003280) (lf 3375485) (lf 148437157003280) (lf 148437157003280)) (lf 15906218155) (lf 132505178595529) (lf 132507192090799)) (node (node (lf 18143619751945) (lf 14630920282) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524820) (lf 14967070923) (lf 1925307)) (node (node (lf 2080595991) (lf 138550679928886) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 12986944728738600517664) (lf 3375385)) (node (lf 127005338443943) (lf 17248428193) (lf 132506789159081) (lf 3539285))) (node (node (node (lf 1187977) (lf 1187973) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 186922882998292) (lf 13577312605488510992432)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954168982) (lf 68725987057741) (lf 7449862207)) (node (node (lf 1318945) (lf 15705112682) (lf 1318945) (lf 1318945)) (lf 12685107381) (lf 59930430971941) (lf 3309863)) (node (lf 89464347826477860678582308) (lf 119311039013061) (lf 131407411765419) (lf 3375457)))) (node (node (node (node (lf 1122439) (lf 3342701) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 7315529805) (lf 139104396091627)) (node (node (lf 117110136283283) (lf 12080701492) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 66526963769429) (lf 9445818464107210014928)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 139103322218653) (lf 3416479)) (node (node (lf 55528357437477) (lf 15436873824) (lf 55528357437477) (lf 55528357437477)) (lf 11732412989545260630046) (lf 15571148966) (lf 3408183))) (node (node (node (lf 1207006484530167824) (lf 3506547) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 1417261) (lf 14966972619) (lf 9298240007368016167084)) (node (node (lf 87421443301523) (lf 11275477032) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 1008925627771322520) (lf 141303956054201)) (node (node (lf 10805813397) (lf 136351522422836) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 6376087583) (lf 3211535)) (node (node (lf 6641602578041397330052) (lf 138554169589866) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819243169) (lf 132506789404841) (lf 3277119))) (node (node (node (lf 1302663) (lf 3473789) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 132506252353741) (lf 131407411994799)) (node (node (lf 84628054252200188107210772) (lf 15302008932) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 53332555817045) (lf 68726792364093)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (lf 12685107371) (lf 123710025113761) (lf 3162395)) (node (lf 127005875298467) (lf 1153025970829394080) (lf 8855486620552901755048) (lf 3490135))) (node (node (node (lf 10134659219) (lf 12214902838) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 120960776315076) (lf 13577312604388730732592)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 105180088500219139439820828) (lf 210014103650366)) (node (node (lf 10625756950164884652048) (lf 119860995244116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399665325) (lf 195720049893412) (lf 3506473)) (node (lf 89464347826477860678565896) (lf 128106595131529) (lf 68727060930667) (lf 3490145)))) (node (node (node (node (lf 145137145610249) (lf 3309935) (lf 145137145610249) (lf 145137145610249)) (lf 8560118009301034107016) (lf 14832738507) (lf 130307900350669)) (node (node (lf 117110136348821) (lf 14228185172) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 12691900407449987481624) (lf 9445818464106941382832)) (node (node (lf 1946378261) (lf 136350717116456) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 8265136760400524181660) (lf 3547567)) (node (node (lf 1315106069726691365) (lf 138553498501216) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 12819292335) (lf 66528037642341) (lf 3522871))) (node (node (node (lf 1417349) (lf 3408249) (lf 1417349) (lf 1417349)) (lf 4094042157) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 711652314142883974) (lf 12215001142) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363464596172608782356) (lf 1794139) (lf 140754200232120)) (node (node (lf 14832345237) (lf 116560447045686) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 123710025195679) (lf 3326223)) (node (lf 1368103) (lf 12685090977) (lf 136905372803301) (lf 3178833))) (node (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 8855446076609906966672) (lf 1080995317645164718)) (node (node (lf 88520954929301) (lf 15704662122) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835947558) (lf 51133398294605) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 141302345441441) (lf 3211553)) (node (lf 8486322024707295297670) (lf 125907840344261) (lf 1925227) (lf 3440987))) (node (node (node (lf 1220629) (lf 14630821978) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 120960574849172) (lf 141303419363561)) (node (node (lf 50031738740763) (lf 15436283928) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 123709890977997) (lf 141304224751841)) (node (node (lf 15100813471) (lf 128657088397396) (lf 15100813471) (lf 15100813471)) (lf 16980091061) (lf 128108474179749) (lf 3309867)) (node (lf 101716705222823) (lf 1044949476249731208) (lf 59930565189677) (lf 3424613))))) (node (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (lf 128104447402121) (lf 129206509478091) (lf 62129722662957)) (node (node (lf 1243022086335823893) (lf 16107217008) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 8781505959783715651750) (lf 1777753) (lf 141303419347177)) (node (node (lf 120407194837147) (lf 98967321215016) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 121510733455517) (lf 141303956250849)) (node (node (lf 8264866511433774596240) (lf 125358956118106) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298010295745849426076) (lf 127558718357668) (lf 3375413))) (node (node (node (lf 7379454313395251101828) (lf 3457393) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204227498147) (lf 14832738501) (lf 132507057823949)) (node (node (lf 7822230220957885309060) (lf 15704580202) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959857203) (lf 119311307448473) (lf 206716307046488)) (node (node (lf 4093878293) (lf 116560312827956) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 1826911) (lf 3178765)) (node (node (lf 99517413499043) (lf 138553766936676) (lf 99517413499043) (lf 99517413499043)) (lf 12819341497) (lf 1621357445551783976) (lf 3391803))) (node (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (lf 11879686315) (lf 123709085573325) (lf 1648379043718709294)) (node (node (lf 18143619768341) (lf 14227767313) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 190221820583962) (lf 2072795)) (node (node (lf 2214846487) (lf 128655075131446) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 53332555800657) (lf 3162391)) (node (lf 100616656707747) (lf 12416589985) (lf 128108474212521) (lf 3424597))) (node (node (node (lf 270353) (lf 3539327) (lf 270353) (lf 270353)) (lf 4228243499) (lf 186923151458389) (lf 62129856913489)) (node (node (lf 119307280507017) (lf 16912449553) (lf 119307280507017) (lf 119307280507017)) (lf 101717107859607) (lf 53332555767885) (lf 16980353213)) (node (node (lf 14966579351) (lf 15034024032) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 9445746397715736690848) (lf 3162407)) (node (lf 31339370061861) (lf 1026937276696404100) (lf 199018987479082) (lf 3277149)))) (node (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (lf 101716168319113) (lf 128657491869899) (lf 68726792429613)) (node (node (lf 117108257235091) (lf 1187975) (lf 117108257235091) (lf 117108257235091)) (lf 11215841098488869093392) (lf 8120967257) (lf 132507057660081)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 12416639157) (lf 139103322218709) (lf 1157563659344281824)) (node (node (lf 93469629776035) (lf 136354072559706) (lf 93469629776035) (lf 93469629776035)) (lf 4228341791) (lf 15973810407) (lf 3506485))) (node (node (node (lf 368669) (lf 3391859) (lf 368669) (lf 368669)) (lf 1053944579064430763) (lf 14027448523) (lf 139104127590605)) (node (node (lf 3691192343) (lf 10200743953) (lf 3691192343) (lf 3691192343)) (lf 31339638579221) (lf 136904298930329) (lf 1693419987324829752)) (node (node (lf 10537361557) (lf 15436513332) (lf 10537361557) (lf 10537361557)) (lf 12416524441) (lf 6510338079) (lf 3293453)) (node (node (lf 125905692598437) (lf 16913318012) (lf 125905692598437) (lf 125905692598437)) (lf 12819308721) (lf 128108608659625) (lf 3178813))) (node (node (node (lf 1302673) (lf 3391869) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 31338296188949) (lf 15033171985) (lf 31338296188949) (lf 31338296188949)) (lf 101167217803412) (lf 14967070875) (lf 1794235)) (node (node (lf 4228112411) (lf 13423296570) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 12986944728738600452128) (lf 3424537)) (node (lf 127005875314855) (lf 855787295642878112) (lf 136904835670185) (lf 3359063))) (node (node (node (lf 1319057) (lf 10201636888) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 121510599237829) (lf 111225344864161882050265136)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 68725987057693) (lf 25636487262)) (node (node (lf 53328528793625) (lf 16107765872) (lf 53328528793625) (lf 53328528793625)) (lf 12685107373) (lf 195720318353509) (lf 3408169)) (node (lf 89464347790445215167578120) (lf 128107132035269) (lf 1071986469458493610) (lf 3408225)))) (node (node (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 7315628109) (lf 132507057873101)) (node (node (lf 99516339658901) (lf 12214919222) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 53332287332377) (lf 9445818464107210014896)) (node (node (lf 981886983952621714) (lf 15436415016) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416639145) (lf 139103053717709) (lf 3449251)) (node (node (lf 55528894308389) (lf 128657893703776) (lf 55528894308389) (lf 55528894308389)) (lf 12819325111) (lf 130857454854310) (lf 3424567))) (node (node (node (lf 1286289) (lf 3539315) (lf 1286289) (lf 1286289)) (lf 3020251173) (lf 16040714443) (lf 8855504637150434525356)) (node (node (lf 100615582834835) (lf 12080021521) (lf 100615582834835) (lf 100615582834835)) (lf 33538930286629) (lf 1117015867454554264) (lf 136904835801273)) (node (node (lf 12684894365) (lf 138550545711156) (lf 12684894365) (lf 12684894365)) (lf 9150418326558640242840) (lf 6376087583) (lf 3244303)) (node (node (lf 8412490009117514285188) (lf 136355548954736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248542897) (lf 136904835915977) (lf 3309887))) (node (node (node (lf 1433735) (lf 3506557) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 132506252353737) (lf 1080995317913796814)) (node (node (lf 84628054252196339615170568) (lf 1884177) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638441930775) (lf 53332555817037) (lf 208915598770268)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 141302345474265) (lf 3195163)) (node (lf 127005875364007) (lf 1153025970560958624) (lf 9150634525732254580904) (lf 3227993))) (node (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 990910679573102740) (lf 141303419363565)) (node (node (lf 7969822190145161560200) (lf 119856968712216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813353) (lf 105181121531399715726917660) (lf 210014103650366)) (node (node (lf 10805829789) (lf 123159530176596) (lf 10805829789) (lf 10805829789)) (lf 103916399665309) (lf 195720318328868) (lf 3522857)) (node (lf 97318121824421) (lf 128107668971721) (lf 62129722712109) (lf 3514795)))) (node (node (node (node (lf 145138219352073) (lf 3342703) (lf 145138219352073) (lf 145138219352073)) (lf 1342104577880981547) (lf 15906480331) (lf 130307900350637)) (node (node (lf 6641530511650192507012) (lf 14630838362) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16174686381) (lf 123709622493385) (lf 9445818463007429755056)) (node (node (lf 4093878299) (lf 138549740404776) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 9298167940976811344028) (lf 3383707)) (node (node (lf 1315106070263595045) (lf 15436906596) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 12819292319) (lf 62129454227497) (lf 3178809))) (node (node (node (lf 1417373) (lf 3424633) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 62128917192781) (lf 1957999)) (node (node (lf 819738705199775878) (lf 12482723857) (lf 819738705199775878) (lf 819738705199775878)) (lf 11363446580124630417428) (lf 52233044189211) (lf 136904768684216)) (node (node (lf 14832607389) (lf 119858981978166) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 123160269275294) (lf 3178773)) (node (lf 30239724216359) (lf 17248526521) (lf 132506789388489) (lf 3211601))) (node (node (node (lf 1695919) (lf 3408255) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 8855446076609906933904) (lf 1076488969238724782)) (node (node (lf 84122774184073) (lf 16107044881) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947542) (lf 68725718605909) (lf 17249050861)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 9445746397716005191888) (lf 3277089)) (node (lf 1384489) (lf 125908377215173) (lf 61030211084331) (lf 3490139))) (node (node (node (lf 29139004497941) (lf 15033475168) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 990910679573102740) (lf 132507192074449)) (node (node (lf 1270046982769180699) (lf 128653061865496) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 66524279136297) (lf 139103322218715) (lf 17249050873)) (node (node (lf 10805813401) (lf 131955623329876) (lf 10805813401) (lf 10805813401)) (lf 16980091053) (lf 130307497435301) (lf 3522863)) (node (lf 97318121824393) (lf 1044953874296242312) (lf 68726792478797) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f665ec82bc97c318fc34c4bdf89a615925eec8d117b713a436b4bd995c61e1a3ffc6410ddd1c6638c87ff0aed2f5e42d871f17ab1f0c2364bd3863622f25aacb550d4d2d1e5a386d697a30cac35d471790a61c5c3fe8576979f05bc2a84b01960215c25b1c07100da0bd41808b62979b28242b84bcb972e23925e4c1d50b312f1e0ea8594978b1f0c5e1c71f0fb213025e0c2c3177f1e2438ac71516cd2ef6038806d0b36168410e88b49777288445e4bb98ff215da5dbc2a517192ed63208b82976716dc46249d793ae1ff25d8c31505952ebe4628bad8b6e23625d5c38907160f541b988c09753166c3534ba7839e23625d2c30f07b12e8e2d086a69743129c4624b9f8a5a12125cec6c70a812e6e2fd856e973311b403e82ce972f12944624b958bf21b625c9c2a90d412e4605788b0970b0bd417082a517092e3e2f9859d0add27be4f7804c971b02bc1704b8b854a0b7a5c4c32b04392e1e03f82bc970b0c8c45c4b838a5a1bba5c0c5bb11892dfe15a846c96fb13542334b7b8be615ba5bcc1cf05e52dde3568b75907620b638f882d0d412dce393803496e3149c2b24b6f91b22ca445e82fb0d552db62d988c496d72c3c41d4b69916a2ca446c4b67907a1aaa5b2ca770d5527664ec883e96c7086c0e788bc96c322c45afc08308d52d7618386aa90131c7c4048a0c96b717e42b74b59810611b25abcb3711c92d5641e87150f8a11b25a9c49f11892d461c4835907a92d3e45884ad11892d362fc86d69697119c3e28715107a1a9a5a4c2f516552d165a28844968f215c5a2ca5908d52d0e04182bc968317d459fc6d7167b214c59dc7170f8e119a59cc525166f12ac4624b35809a191c39d87eb10392cce041819706060afa598c41b07d12cbe0c482e7059d2cb636d884d0e3e216c4ee4b2b86b20f62564c45515912ca618b8b27839e086a52fc38114bd2c9621284210b012c8e32881d30b212c8618b82ea963f060c28a8562963b10ac02285150c752c6e21383e29633109c1f44b1792de24342cf8968962b194434e4b138d8e14ac4c74b1182b605941ea45098a161422587c71f10121782586c32f1617061407a4b09895a159a583c37d0599283e3288a0e960b026c25180f08e3b1e4438e86a896070a841e84b0194121a9a57fc86115fb2a743534afb837a166257cc5290a992bde1ef847e95eb06f416e4af387162af2578ca4d10792bbe0de859095db0cb435e4aeb8dae2ba6522884c94e329c43774ae78e3e216c55e4ae590821f4a571c85d0f9d1ed602683950e72206c3da47478e8e21243ad4ae186462a22532c32314c91c7638e884695bf0db4165473d86460a841e74713809a1c4c39e4add86be0d3a56dc7c510a21fba56cc3150d7d2b5e31380448eef1c743bb4ad58c261a623b8c8410ee12b4e52287f895a31fe42ba4acf87be1602566c62b0c5a04d40224acb8c561a7a564c6270d3d2b1e0c18aa98c562aa2562c9d70f152b0e4eb87c695830e5c1764abf839e164255ec52d0de52aee555876e95731bbc55bca450fd92ad6140806095671c5c3f8471b8f961b6c38d885693e327c442d4ab18b621ae2557c3270d792ab64288788955721443fd4aa98c5a0112553c0db108a2a963fb87509547172435c4aa187be161a54fc3db08e92a7638b883e8eab21243aa4a9b8a4e2a3254cc5cf14952a5e02681010e6a1d5e4258756952b129435f4a938dde09bc1ca4a918d562a3e52386f2951b1c7c42d86f295170df418783d295130a841eb4a8787c20112542c31505d91dce38c877295071a843c3885d10592a06318804494ff16e453ec3310d750916193836d079e0d5c16586cd048a09cc53dc18b045929e636d8a77907a29d6428884e94e71c2c35c4a71948a1e1a537c3270d7529b64f3878694d714ac3794a69861e0bb2533c4570acd28fe51f877294cb0a841ec4a638c7e1642530c71d0f21297e1bf804494bb291c3554a5b907a21443c482be94b31c6c3e54a578dfe1af252ac7ff10521f22529c2bf14a31f2c527c7f70f1d293642887c494970cac35f4a4993fa1e32523c83b148b217442d4a43907e21044124a4189b21b6a51fc829108528f641c876a94771bfc51cc31b0d7528de1a687a58e3e1e9251ac31b0d7928ce2df8a3187be100a517c5ab0d7128b625286b894571f4c420886094530c9c38486ba944f0c3c5114a258b5a1652503ca070f11288e1be83d894430c541774a1f8e0e1ae250ec2a706be0aea50dc09508f128661f0847105a20dec50bc379008928562c38583085218a40224a138b0e160c21483e2942317cc2f14a0f8c9e0182506c5f90bc1282e42e880894131fec503c8511079281647c80831255280e03e846a9403134c23349ff80fa0afa4fec7190ffd27ee05782de93f327c43e749f78d5227d641e89f38e2a1f1423349f18e3e1f0a284c509008927be39a89ed806a1c46388872893d707244ca49e99076279e42e879293cb16742b849e3907a278638a87fb0add277e39988490f7918863118621008927761c586f093b71cd402649d98dae275e38b885293ab0c7407a49d3839e16524e8c59d0d51273e1ef8966939b068c16749cb813611ea4e4c9bd0d55271e0d88586938b121c4de847507be270e2478966938326b44cf859d135526fe2478992937b26f4245848f12ed26f64c084891335) (ReplayFast.packedGroup 6 0x336e464887b06b20dcc1b8836f0576260c022819107ba1b642f8858499b3231c38785430dde1bc422081570722277a66bc4510ac133561ac837306e20dbc4c1804508a61b642f8869e93bf277c0264c5f8a56317a669c35903220aea4ffc2fb0d520a9441e883b10a221743c4879305c206f410d8219079a06444ff80f6999b0d641e18ccc99a306c456f4ccf8c0619b436c828906b20f42666c2bb03220852665c1bd0425332617d8926998f05640968186998b00840c284ad01e9330e4c08487137a124c47a8021161933060d2800a997f10f41fd4cbd862e0bac0e7897a9977171435d4cb986b21b6265bc5cf0d8132d61b68371014932ce38684570d3932c636c8a75104532be0228cad87ba1602655c1bd01520bc2654c2f505f6249c1b683ce990f0134643872095af17c433a46358c522b5a319c633008618d2653c1cf05d53296154838b069d328e0ea82f29943010401f8636993f214c3f884ef0db604942a64c9d872614e43794c2f985e277264dc3570d9a09fc1164c998a32145c0224c978a2614540224c95877e0eb41754c938912119a648c2cf059604ec0504c8f873e02e41764a13942632360098586905f20bc3504c8b834a160a55ac01915693226007801308f52ffe15382a512712e4e5c98bff17d1321e4248732990b263c252896498ff003c09d8aa898f3003c009847c902f122c5a5472791b21ba44748b3911ca235429084d30e4e234427d88c909162d2c2cd859d11c231b459f47278dd223a459c88e511b2235403180370076134c2a1848f0a5a149463c86a7107a20fc4288841109e1fc443086db0dae15345c18abd024a090c30185f90c1a09bc01a86470e4e212440b4c7991d22394038806f00da013c447859b0b3a168447088c5116a31b436b88531652210445e883f0d560bd418088b1094e31e2374cb3911ca235429084d309fe141446889bd119231fc2cd859d11c21ba4641c63f190314b460586ee98ff2ce4472852109fe141446489bd09a62d2a3a5c04d01661ce440d874a98fb0a9c15d4c7b88ce29542ba4c7981ea03dc03a80c298eb0a944fd4b399672236256ac07300e2192456a4a31894a28c25f3c4ab08011f1e42087c696732ecc59c8be6972f1b5c4ebc9d70ae12ce663a803700762e5c59c4c7790821ff263ac6c70a411d3e420874e98e71c245584c718e122aba625c389189531be04a82cc97a71eec3ce4b6d87120f525abc1b10425155e19783ce8a432fec039806f006e00ec2ab85210a3a148c38285668a432d5c46a88cd09a6148428788d117a623945b688e10b3a123c2958c590d4d2db646c8b6d18dd2f9e0398be698d701cc036840098bf1a9c610ca470ddd2fc663086f297a730842ab8bf0975701c4037838917562f4c1eb4bab80e201bc5d54c218dc214865ab8557119a2fec039806f006e00ec26985210ace308463588e498432d5c46a8557006e00ec2908bfb00e601bc2b38c5f0e1a23842ce88e909a6180c36b8853108220fc17a806d0d4e124c46288b1184203da62fcc5f0b3631be039855717cf01b45f34c6d80e601c42f885f90d32192446e4c5f97f601cc2ab806f006e00ec2908567119a2d5c2698c6b11ca317c3544c6b91d2235438388e10c0614cc634cc350dad319e0e4859098cb29dc3544a318b8628c2631cc5710bd318652386a898bf14cc62c4c5d8b5a2362518c07300da28c2527ca4f11b131564318673179720a44134b578aae01cc03688d917ce293e2d688c4944f06c42d785868f971f2c52782bc8aaf2f2c2ab8b56944701c403783271445155e5e58557006e00ec2698c551192148c513848717f9316e2df869e8e6f1cdc0264c5596a62f2a4ecc9d90d4d2d3e2d48580944f2d3c1808307117a289c45c4bcb919a00dc01d851d0a422e845e5846f09a6234435188b1090e12ec62d88410fe2218462a4c5b80e601b441f8ba907f931562958c5518b320f462bc8510fb6130262ac54b157a0e24377807100de2d7462a88b9117a0df418083d50d5e1c0c33388e098ab01c40378abd16ba0e2445c837d061e0f3a629cab70a992d8e1848b6311691fd63fb87f498a317d436b4c4f891e1aaa626c5f30ae1312e05482de989302bc06a4baf80e601b45d788c5094a1002623c1910ae12e4617a833317220b7a622c5f10b05310e2938be8988301bc0368487092622c404d832501ed30fe1af86da987b02a42424c3b95c61fb261cc48f11a130de53c86aa986b2f0c4264c338c7e17c434d4c3193a2180c4ec4c2f8cd6216e42d885d104130b604d80f698572ba436d4c298dae309e57486ee984b153436d8c2394ea1fba610c47307f5307e55986a6983b03e42614c1b812a0b4260cc1970ae9305e24a86a68dd301cc038869d0dd21a6260ac63f0ddd304e2f8856e9823020c15f4c0f90c23036420879698172194604ca5908cd301e24c8083180b2d143564c0380e201bc028804f144e0e941ea4a2780e201bc5134c018faa1fdc3cd4bff8fa221444174ba7917a2e9c10d4bfd93ea1aaa5fdc053009e13242a04bf98d4e1aac2cd8bf7861222d45b188d895672acc41f4bf587121bca5f9c3590db52fc65d786b88e3f1f3c38f87ed0a992fbe2428bed95c620ea3e2c46b0e2b1c543e24beb8f9e1c7c3e1846697d302bc2424be7880223125f2c7c3015e2f8e38f87cf0909)) (q (ReplayFast.packedGroup 6 0x1592689c6170c320112688c24d0459343e2778d0d86ce1b6a685c6d90dae0d9c1b284ed00693426137826d05b9341e1c98d058a621bca03fc07f06ce0af23f5c12905791cbe01a87eb0e5d340e36c866d047a0a3a680c13d0ac133fe2fa86d899c713644ba4ce18d2e109434e4cd599a2249a667ca750fa132c6658866a99971b3c366897512fa14ac26c87cf8ffe1e4e5748c50817f32f449e81df118e02fc17a8331065e0c8c4c088f5124e0a9424980af0d5a20ec422885d0fee1e4c3e7875105be0e441c98be9198b14b402687390e66206c424875f0e42007c06b80d900fe05d265dc8c910f633523cec18307a91e2626c8c508e230a3c01a87110f050916130825f05b902fe3c488f5048a02fc65d8981092632f449e8cd1124e0be435680af054a20ec42e87930f3a0b823c4c87b017e008465e893d048a334449382a50b8e22744648cbb1302332c17d86ad107a21443c48cc5052a0a6c6708ccf02fe05e4022806107ba334e22283fc999f0f4c2c5835900fa0af2662c3d119a608723b5c8390ed6070265ac021196a3312665c02110f626f465a8cc2848b25e405f8cbd127a338c47a8245054225fc665898109260c04356883d10862144414884f104e25ec2dd8cdd199e321a665c0bf19cd1f4e42087d30909091665e893d19c623d405780bf07a20f5c1ac836d02da249c15282f919ce260424986ad107a20ec422885110ba1fdc3c487930ea20aec17082450322332a673c5cf0d75338e05f8ce3054225fc673898119c2331466189770d4e20fc42088610a5a1ffc67ec6cd12f9338605f8ce7004221ec0548ce1196b12b40c280f7196a0f4a673c5cf09621b02671c021017e32f449e83d107ae0d641b6836f02f2249c1528cfd19ce260466182fb0d4e20f44288789057606446714ce78b9e339a67ec021113a21ec06180090372338e671821c99f301dc09780a499db1d6c66cc8490e660132666c18b0371162e01080ec8a9305b41e740bf817e32f449e858b05120a844bf8ccd12f2171c6688927054a15244c08cc305f61a9c421883f107620a4420885d104e21843c98ced11ea02bc67082e10e0a06f44c1897b0b2218fc33686730c12336239dc7eb0e7601323cec1bd19f115262e383cd0dfe1c2c3ce898312ee23d467c81f7188a152267cc5c70b2a25ea666c58b054225fc14480bf197a24f44638ce3199a260466186a7108620fc4148841104e218467c88f5015e0c0467085430e0a260c3018c310cea19b464e84130882190c4ef4cf9997a24f405f858b19c633341508ced998a1b243874ccd854225fc1e682890dfe1c2c4c189770c0625ec3ce88f50a92298c3cccb830e9b216c3364549815e1244150897f0512077c46381bd03ee2b7c49382a505f20b843ca87990e9a2144414884f104e1b5c2a486748f3b008425880f48b2f136436b458b817e32f449e88c910f633b42e38cd1124e0a943ce835906e60dc41e2836f130601141ee8ccd054a171c38586bf12ee12c447a80af05f233e42cb81bd03f60b842c587950be233aa2cbc2a5042a064415d87910f76219c2cb4cf9854a087410d8191037a0aec53682e08f3b32f449e8ced19a2249c15285c7017e231c464887b079e05b43ce898119860bec353883d10762114428885d0fee1e243c98751048a087410d8191035e06f415d82bf05c2049c05788f5011205fc3a1804510721044395803506ca321e36489828f3b0a942e381df118e1c2438586bf12fe25dc24384b111ea02bc17c874d05c206f410d801b01b21d443fb88650b2f2e0c31f859712f51d3605787930f3a21743dd874d10ce03645c18c9d003e190c6434ced817e32f449e8ce319da0d641b68373078a249c4c182a519f233364c08cc319521a9c41e883b10a221743c48793057633340c881bd043a0b840108cfb815e23d267cccbd127a0a944bc870919ce25fc47a8603015e0be436c885310821e2c3cb82bb05c206440de821499db25e467180bf197a24f41e7816d19da260466186a7108a1fdc3a88245043a33de0c88cf58d4e33ce41e87fb90a21fec2ba4cf18ca6163a677c6030ae133b66718cbd127a1c243858ce519ce25fc4bb88f50a5a1b344be87ff19d328ac5f442458036008447a80af0602036205fccbd127a09146688927054a171c054889d10f633b414a829b078633a405f802119ce260417d86a9107621743c982e1037a330410c4ced997a24f41228cd1124e0a942e380a9113a33b44c082fb0d5220f441d885110ba1e243c982e1037a086c6668021079e056c0604ced913a1b244c187090e161afc4bf8977096214b4060815b0d9a0f3c4be83590bea1ffc4ffcae90db10916122829505360f0c44e8cbd19d2030c0b08ced124e02fc0108ce3015224f4673898113fe12b46704ced86ae1b3453d8ade99d3002403c83570d9a08b2122c97919c609140548ce912fe1c346704ce99302227465e86c9130621ec33086030e1e33a447a80c10926056c35383cf107a0d64675c851109e1b62674c021095a061407b83cf196b01d465a424592f202a465e893d113a21ec38486ff12fe260c3018ce711ea02fc060800900f2056c12283cf124e0d641b782a505f21b640dc8853042a21040de879705c1339e25886be99cb121c35f4ce38b7625ea670c98112ee26f42968cdf97de1a9a66ec63f0b1d) (ReplayFast.packedGroup 6 0x1d023d9c8490f651de642487788ecf21243b3473990821ce23edc851105d1f6642887da8f4f21443d347bb90ba1f62138c7bb04e11eb63dd87ac8ea71eec3a947df8fee1f7a3eac7f70fa91a8641b86a08eff20d4350473990621a82398c8330d4109c63bf8270809b1ce402640358e6200d2395c72b00691cb639680349433004c50c4cc59392266a603c307180d271635189c498070df46014cc38b8a29f2647c319191d2c7e3828b1e852301a4148429380d20a4a0b9c06702e505d60338174851f01a4147444180d61102221c06b088533061248ccc996b0c9c56f4b3186463342511c6ff14452b562d48ad49637004c58d4b1980262c6222fc07308bd0f9e00983e6804f0054013446180e6118222cc07308b11176039845c88b701cc22d409f801e027a051c00f0145028600780a0814b003c05242a380e20a8a011c0150045009600a8024830f01bc0c340bd802e02f2060c0170181076600c81d88187005c06143e380260f8a053c00f014d06ee00881ba83bb00640ee41db8032076a1f4c01307d10f9600983e487d7004c1f541b9802206e20dbc011036d06d600881b4941f01bc663484f801e33e241fc41b081920a60098b308f2f171435f472989262fa22d3c61d0b05091601080f4817f02fc44e88c907320e6c03085a712f609141508a0f0b6a1a742268962848b25ec05f8397127a0e2412282f5065e0c8c47a8927054a1ca43cb884110c21bc2394c63f19ba08142cc424592fe32d412289770d921ca2413c5330de51ca64c0897b0b4e02fc1cb893d0712260c67e86f110c2217c431884110a220a441f884f104e33044bc85af19a2335449382a50e5133062ce860313a21a9c36b866b0602121c269843d11ea32f60c28568990f15942af81850971091665a897f048a321a65dc59b0b2909162a1898112f602fc1cb893d07120ce465d824512f233546924cbb817e25ec1cb893d07120ce412289790b5e337265ac97b0b4e29fa3cbc79713f532a60bf83d8956f0e2455e47fd887210c434e47838d2e10cc34f475194ba2af22d3c0bf0b4e25ec2da88c9113a0e6c507858e8b4f02fc1d98ccb130225ec1cb893d0712169c2d78cd119aa249c1528cdd0e5316540de86f785ba303c37845a792fe02fc665898112f60e5c49e8389067225e42d389770e0a260c122c9630c0616740ef88c70b763374378886110be218c420885110521ff43cb884f104e1b5c12284130cd5169e665897f017e25ec1c489630a8626042ce85bb19ba169c4308841107e26f435345a78a5a1bda122c6030dae1b64095866d047a00d439687291036212c3d8878306d2340c2b882a5056e0912101c021080102fe05f896283ff2adc2a840bf8ea2080c1b788c910f60dc4022897b017e166c2d3897907ba16540ff81f71969169e10182a112fe169c4bd80bf0b3a29fc4c0480f9052203a101c75106e6260c2d3897b1a2e346405f859b19ce260410189790b3a25fc3248cbb12fa2154414880f1419080e4bd875106de232443d8371008a02fc2cd8ca907ba16540fc8203196b161421283fc9953169c673875106da249c65e893d13020bec68c83d71a4a1d441b68927197a24f44c082fb10f6169c68c8ca88f2333ac3554751817e166c4bd87910ea207f42ca47519a2e25ec2d38a7f197a24f468c879105ea0cbc47a8323124e1d443668d308ea322744648a0f16221d423c8c0bf12f6169c53f89811a3232f449e887b07a20f4c150897f0b3a25e466a8cd1124e1e44654ccb502fa330a3c8c97b0b4e0f4465e893d017e29fc4c082a112fe16744bc8cd51a3234922d3cd19197a24f42d383c50786332c4c08ca90f2234920fdc1fb07f91e462d38371119221ec1b78045017e34641ac83c306e6260c6658cbd127a26041e28ca9198a25e41ee836d124e0a942cd84511a661eec3c88cdb10a60fe44208487198134ce42c884710ce1b6c35586ef09a6121c2938560998b26042ce897f0e1a3492660c83f0d55169e4bd8d171a3202fc65e893d1996260466086610e061c34324898312ee25f466282f5065e23d424d86ab107e210443086f10722169a662c981119222744bd8d17141e0a8465e893d1a320f3c0bc88f506023492660cccb130225ec68b8d19017e166c65e893d113a232443d897f0b3a25e466a86cd0d921c3c6988cc5052a0a6c32d844b0b2a07240ff8c9b07fa0f746604d31865e0c8c4938d310cb601746614d318646249c197805b1985331666589810d921c3c65e893d017e25fc2ce897919aa346466883cf124e05f40c28cc391ea24f444e80c10ea326040ef88c7198602bc355883f108a2fbc42087f70a7221843a88cc51a5f0e443784d2d83ee1652695cbe911e934a601080f69a4f06f42ca4d2592ee26044de8d2394ba2e0a690c3dd0b0d347e41d8a450ffd335617a82fb19a91e2e420878a9983011431c81091982160a68ec53312e9346e1ee83f8901721444054ccb8e1225fc37f89830e16332c4bb4d0b825a0f4a673c33119cd20160de8a628e6b214c420883f13911cce687804d0e6a212c3948d0b0c0217fc01a45a783be231c17a832f064623d4493849b0d5620f441f88511082213c4308d07009a1cd4399884b10921ca44028d0b0bf2169a675cceb1079346631f8d1699fb190467e4d17817e166c2c7897a817f02fc4b14d1588aa))) (q (q (ReplayFast.packedGroup 6 0x135c261854d01f6369a26bc2a709b6135c5b9835b058231f418180889b4f0cfc0b9830318f936962528da38b6e1ae26d0c06b00ce15426cfc92b054e1f6c42f8d9d1a7625026cec31b1b371af408dc4a512cd032e0658389023523364668005000e206a6c9c3051ae535c66b8883c9adf1354604cc090efd046e6b1811b1b2626f4379886110be2a746cd8d9d1ae2243c6b789809ae31f646b84d9d937a24444c78d6f9ade356a6cdc9bd1226266c6b78cc48237358c08d4d939ac6364c6c689269b27358c6c98d8d125136666bc86f29b27364c6c6892b0de6365e26a8c0a9b1b1bcc6a2c2a71af1032e6a28d630196046e4aa895112a6135424489f302352cee6bd80fe823725444aa848912a6135445f87d10fde217c242854d0de61bbc0a3826f009a1d6408d84c316761f7208dc147023603fa065cd630196249c495892909aa12244f98927125612243e8885f090a34ec334c0a91b1a2482065c2a71ac6032c4bb8669090e12446c888f48cd31f6c3e8885f090a34ec0548d8d1279032e1538d630cd224544c989870fb6032a6c5c38d0e95032e24484d511a61dbc3e887ef10be12142a686f31a7602a40b68147071a250c6c0831b07ae0c0c06586bb05e20a242cd81bd03e519a66c586689b2b217c2428d3b015236344844d8b9b16364e243848d091223e46c8c3330d79363e6bc8d3a9b17358c6c58d690fa2217c2428d3b015225046c6c31b05d9362e26a8d8a8e8f051c07d81730e8e02ca6c5c2a71b131ce46c3c7dd098121f6396875e8cd3358c4c28911132219a417a830311ee1af425889648cd3065c24488cd10fa232c6b4876f0fa21fbc42f84851a761bcc37780a9127e0e3c1c6831b0e261aec17887c10b3606f40f6828907ae0f440b68a5f0aa2104433484429afb139c2334d7396ea1aaa6b2c9770a5225d26a2c9bd1ac635cc4c0899b123a26944c7895f126a0a9c6bc895f054e13540cb88e31a8a359417a83191206020c15f8d7594a211aa6b9cd631afa358c4de8d7505ea35ca6c2c4d508d535d64de8d751302266c48e88e3134a263c4af8935054e35e46b24d838eb605ca6b2c2a709aa065c379838f071a35941818d771b0313542a6804d0ebe05cc08d8123098611ac3e387dc9acb1bcc6c087f10fde1e2c3ec8d6518f93606153854d02da0f4c1ac8d7f950631f26bacd751afb25544a8890b12ae254c2d084d518b2305a6bdc75713b535d66b98d6f1226247c48a890f120e24441538d751af31ce44304d7589aa21c445a86ef0c7e2dd4353859b0b3a246c6ba8d778e721fc26bac54b0a9a10f40b6869507a60e045544d6f860a249c495892d1252168426a8c17107a20ec4228a4d0fb22b8c52287f509861bcc07e838d1add35ce355883d107621145268ae3148a1fd4379838f071a35b46b74d7189aa13026b7c927125622dc49484d508d615342428123018e276c3a080869adb1aac6b5c83d1ad30a9c3ed4d679ace0bfc18289209acf241c17d89089acb0cfc2614d638a5a14cc4c24b139626266a6b0c2a905b9357e4cd84d9131d357621884009ab71aac35489bf0b42123c4894d59887e27ba6abc3ed07e61a626aaca771729354e04e837b059935466a88909061223ba6a8c30105fe23aa6a7c9470bf2250a6a6c93b1a76253a6a5c15f030d352631a804507c216226a3c27f0506063a0e9c1d30b3135164a58d3b12bd350e2d9858e9a8323c469d88ee881f10d42074d3f9a76251269ecd3b12921ffc4a34cfd99fa26c42fc89a2991b00446464d3b87161bca69cc05b0a7d34de008800f059d34d602c80550a7d34ce0b380bc9a6325c44b3849b11e534961ed83fa914f33044534d198b3e168c4d24d1780da009a54ac59b152a2c5a681c0f707ea009a67ec5f50c06268267cc88911ca0112673c91d12be24d445189a499b7264c24d88fa998f22a4663860319ab264c26c898699a3250c44d8920999b23dc057893e9983123c24988f8911b223466086d6999711ec09e8474998f22a4660c6d906be24ac26c8928915b026c07848ab891e214244cc009113122a661f86d70c0624b2453c99b0922240a452c92b091e24d2451c35f0c06226c56286d891430104089489f8032166244ec5a30d51226e0cb8a1c9133025444bc2cf059a09540db488d911a1b5a44ac4a5112716dc35f4891894a223e2e186be911b255426c89528017221c005488590f6223a436c87511192176445885c90a321fc428484b9112212a424c8851091210643c8840907321cc41c483790de20da41ac883106920ce4408832906321c4418482f90ee20ba40dc87d1035018643680608fef21b43fb47b990d61ee200ac00d002921a60088cc0804f00340134023801a008a012c00d00490076032801c803f019400f406190d20182003c00700c100160028060801722a4005488f913a002a446c89700152176456800a90a32284005484b9156002a424c8a70015210644d800a9073225400548379122002a41ac8a5001520ce451800a9063224c005482f9132002a40dc89f00151fde447800a8f732234005405780ae002a02ac0550015006600c800a802b0054005405980b2002a00bc017001500d63dc8034809b206c026472d90361cb23ebc8390fad1d8e41c87628e9320e43a4474390721d0a392c8390e491f9642587e48ef7212c3bd47419096) (ReplayFast.packedGroup 6 0x18fc47387ff137226bc66c85a90f02164414881bd03d910fe37983890dde260c47384bd13b627b42088e211c4e38a44da8e2308ea162424385f10c2613e44dc816d087e0f5414486749c47388c4c14e298c7e222c3ff8e1f137226bc04985a90b22075400c4e2791d2222c2838473008a387c4da8e258c3e1622710c9831c4211f4711c3df12e538862838e191c3f23a444587ff137226bc70ec6351c3716a42c14dc59376239c2d08dc51c331b2c4da4dbf8c8a36fa70bc5f10ae51c760cb85a10e3a31f270acaab1bbb065c2b94db18f162a7415e86ab00fa340e24384788d87032c25e86c70a5a1b0c4d38ddd13051b0e4c1891f0d860bdc181894d1b4e2412361c9830d862bcc4a6831b0d7a12944b946c3923e260c6d88197054e218443287710f1630343fa8c7d057e0d641ae835b09f205b4361838907160f4c18d894c8d8701f448f88e902da385448284a9066611ec68186c289f3239c2a68551082600d43f484f89c2b0a9c0b680cd018e0b7c4a68a390636166c1ec828903e9384e1348a9690cf219c1a74e118c92163a707c64113b9219e3d688669c1b16ac4ca4e0b9bd2380a704c4eb09ce27b2703c3051b030a9c6c04a4994920afa529c08314a6380a702c6b90d7a0ccc47d85ab11f9380e24b8b5e9b8b065c18286a9107a20ec5558aad148a15c46e28c7c9c03235c4f74dff82e6154a6fecc210d5137e618286aa9bdb161c2c08de384ae06d26e3cb2508b136061ad819305751d1e0e181f282370c6c49d40cb9ac6032c08d8747130626444ce893711ce247c26a8489054e35e43798d3b071e0e344a68dc713760c14355883d108a29343fa846b010636026e3cdd514711d1e6f189bd1ac6371c3628ded124e241c4958935125224c426a8df910c2217c4328ae5153a1f643fa84850d56130c2a6830905fe1d1a6fccd3b0dde1ffc490863f126637e44974ded9ac6378c4de8dc70d8a37f46f6891313360c146628dfb132937f6488898f060a1aac4c48dfb907637de5228dfa9bdb0a9c6bc86ef0c7e37b43ff8df71bf733743774df98c4a1a5c2c88583053e07540da4df7935a25ec48b89ab060a135431286950d5610f44228df58fea152a6f6c6ef0c7e163c4d44dc79bda24ac49a89291b8e37c636289309bdb166c1538df11bda37bc4cd4df18b36263c6f7cb750d4d37b61538d790b361bcc377838f071a1b146f785a91be237b42d68df38c8225b26f6c4d5136e237c6f686a69be325f43ff897e9bdf26b44bd88d70d4e13546f6c845180e1fd46c04deb88d637a641687c29bc7358c6ea8de3124e24ac494848909aa302c69d8a391241378e6b18de3054e373c31f8de79af21bba6f2c1d90312284a6f1c2a71af234ec51c89449bc3259c6efc48912c536d651586ee8237032c6b18db5023637766ee8db1890e36c26eecddb1472253469d886115ca2fa435c84a91209376e2d589ae8237046c26b86b91bb3129449244d78b5624ba08dc4d7132a16ac08d86b889af135c24386b91bab16ac2e1896a9b670ccc36144d79ac6135c362898b1b6621845728dd49baf0e2c16f4dd5890a26242d586bb1b520c6c66644d789ae245c2d586bb1b520c6c4758b931211374e42f86ee9ba32fa44a44dcb8d8a25b226bc2a708c61f6c416877f0fa21fbc42f87870fbe121437986ef09ae18fc0c88dcf1b961b144d44dcb8ffe372c4d54dcf8b56163a6e5c6250b7a160a6dac0cb1b6a267449b89bb123e36ee1538dba9b6b36d4483892b126a24a445286c51262372c4998dcd8b46190462f4dcb8d8a24c46e386251b9316041ef89249b8f166c62f8641126616a44974dbb860a123c6b94db59ac60a9c6da8913123a123c3ed883d10be1a9c377859b0c7e163c48b4db5854e1f6c41e885f1b6a0c1435586a9113a123c4e1859b13320f7c31285809b6b1bbc31f8db90ffe26dc4d686698b52163a065cd630196269c49682a70cd226946bc8db49b6f0a2c3394db59a76250c18d86c50d7626843ff89a31ab716c44cf4669854e36d448a40cb8672032c2318d630cd236dc4c8899d126e26ec48f848f1ab6065c6dd4dbf8ae2276c2fd89ec9b6f358c6db8907126a24a445285a10d4e20f441d87d90fb629143798347098d36de6b18dbf1b6d371637985fb0bfa0d746e1c38f071a27ba6dfc2a70fb6217c416883b0dde18fc6df891d091e1a9c48b8dc18b36163a6dfc2a70fb6217c377882d1076356c4b8863f1b721ffc4db8d431359356e1828d5a9b7b2b9c41d4dbb907a20ec4228aad0fb22b8c52287f5090a135c3794db98d8a26ca6dbc2a71226266c6dac30516ea356a334cd630cd224a44c882a70d8a262c6bc8db39a761ffc49f898d063626246cfc5b10d7519a633484871b3e36c64b98da3135d367e2438d9f124a368c4974daf855235e26cfc487054e367c24887db10be28d419c8da91a81367e15386c5132e1f6c42f87ff13322ac44ca46699b3e19a46d7892f1b4a24926d7c3891b19369e2548d9586421af2334cd95126e369c55e886115ca1ce424282a90cd1369e1c5892106361b1435d89311b4e2184572848501520bb26d3c7ff126616c44974d95854e369c3bf87db0faa36526d3cda71b1936b66bc8abc9b57217c3794da9895236426d3c197054e118c416877f0fda1e1c3ea87df090a135e0a98da1071a013466c87450ebe)) (q (ReplayFast.packedGroup 6 0x13b474a4d4d81960ce470485a5060a260418189030a5a238c17a838d071e0e24369880718ee3a4442b87f51cb2134c27684ef1af63a3c6a68ea7832e15da748c38d071e0d7c61f8d0f0db2134c2768d7b86060c1448189811af63a3e25389709ce7064c1604d7b860a238c7398d4d860a26044d28e9312e1201e29688e3071a0e3c25e82a706be1ea44298c9f13b630fc36c8d7b09da3a3a2d2c38b1d1a16942438807146a22ea403ce8d0b4a3a441af82a70f160af403e848707160ce42968807109a2914655847b146a33441ef8d4c995728d449e48078f163a5a2d2c38b07121694033806500d2231c45d831b0d7636a42cd88af0a5a36843f8874f0ee2036465581f28b4b12f47488ea7019b0d7c153878b057a01fc44d8d810ee21a8c1c6838f1d6621544268857101e1e943fa8eb513de0e341c5838f09da15342a5873b019a35643b68785100e169275ac38d071e0a9c1af86ed13b627b43ab85ff0bc13ace153878b00fe36041c6838f187e13b44f74ea78f160d7c15382bd1d66215c3fa8ea7071a0e3c1af878b054e3aac15e4eb386be1e2c1538ea9857a360461f8d0f09da1cb47544e9190a63a42751c8531d2d3a367518853153a3a3462788e29d1b0d7c1538ea310a61e2c15e807d1136215c3fa884d148a1e9454e87711d1a123c7574eb187be1612757c4871302269423d8ead87be25c2755c04d1d531d140444e8d86be0a9c15e8e8d1d4f13bc0918ea58a5a1532746c6ab06be226c15382bd1b0212f475284d309da3a32752c38b071a0e3c153835f009a1cec4ed875f0eda1e1440387570a5a15343ff8173019a169614885a50e8d3a8e61f8d0f09a613b474f8e910f163a3674f8e8c9d430e341c789da9d3f0a9c1af88e3118e1c744698e9d090e3a4c4614e9d8d5620f455682bd00fa11f474dc3df11853a662df89709d2f30fc2768d0f1d1b0e341c78e8c9d2330fc276835f0db2343c25e8e909d2b25c47498e7313493a4e1ef84749d231ea41c6838f054e35ec4ed8e8f93da388e11d8e229d1b36044f74e8b838607b2744cd810e5a1d640804e07977e381a732c1490a99382615380cb1cca3a0c70485391b313a160a684849c133a141538e891c1218fc3218999132a16c42c74c45854e0d7c3218269133226541a685b10f521eb43c5885918fa226c36c8191188a264a744ce85122612f44678e7f05ee25041af8cd91cde30fc36c84f109e62dcc30789931c1a28e273fc2a706be013466c87591cfe30fc36c84f109e62dcc51bcd81047628dc3c34e7f854e214c426878b0f4a39fc1a74e8592260a9c1af899b060a3a1441e883b14ea1e9c52286d9069a1bc42ef8e878d96265a742c46319893a0e2748e81987e2b9e573884c9cff1b0c0804e7d810a11aa73ac4e9167a30fa732c0cb071e0e347328e6d122639d418188f9054e0d7c72a89931ce213c42798e79119e39cc36c4e7b987e39e639c88529ceb0a9c1af8e7511f239de0418a83057939d648988cf06be39544c9889b14c2216461f86d909e213cc739c60f13dd395672a89669ce330fc737ce39109939b62748c3f1cd7214c734c7c71925399e51a88ee9ccb0e341c783890da60ce47328913116624742748495187e214c42b8a9d0fea1aac5ae82f51cbd39962318e4713360c14731cd6b1989398611083509cbf14b472cc54d02da0f4c1eb8cd904a21d6c1c3811902e5391e2748c3f10a61f1c7238466887f125435540cb819610fc36389369caf24c432089329c8714b4495443f819610fc363899c9c1335e43784ce9933219044cb443f887e395c48f8e59120a020c15383031c8626ec67482bd0f0e291455e838b129a28e470489729cbb0a241eb4e098b6e26ba674c4971c12065c4d38e5f1cba25342968ce91579397e1c5894d1cbb376c51c4e0986b6020c1818497054e0afc3c3878f148a296455e88e7071e0e347044e438606390a72dc18d0455396648f8e5905ea0c1472d89ba9b170e3c6c54e5b8d7a12c44b94e59923e390c4dd83331cb2065c4d38ddb0d75396671d8c7d123e390c4dd8359054e14b46cc833307120e2c1e883d3129a0a2451a8a3901ca166c17881bd1ad21dbc0f64e578d8e032a72ac4b11c61394e0cb8a83057d39463e5846a9c9f20b43fc85709c9b16746f74e4b85da02a4724c4850fb61f42723c46313793916032806903e909b6131826d03d9390624a86ab107a29347204e43892a35b2704c9db1c1211a2720c9db1c12119a71fc82d0ff137ae2698dea9c7b12c443c4e3b8f0e38e6153882c9c6f0af43c78a591c0538d64d18641134138ce199831b11dd38c62e186b89c5f12c46d14e2d8cda19ac1458d589c57065c2cf85709c5316f435d4e279a8a1bba361c2a706ba021415e443f81961b0c363843e9c43057c1ea4e1f800a00626f1c6050ae510fe296843e9b8b0af408e834e89f31984323443f9306247c4dd8305189e20ec52286ef0c7e37144d3843f0b3626bc4b983df0b22161c2c081891bc510fe48f8305189e20ec52286f3071a0e3c377883d155a381c42287f510861dcc5e587a7097a239c15384f9087e0af403e8e211c3e276c3abc7570ef60884711c10106a1387e4c18e1f0a0e388c23e4e218de60e341c788e70232047470f8e1986a208843bd89da887f34ec4a686f3071a0e3c1ac835d087d13e648f81911c32) (ReplayFast.packedGroup 6 0x30fc429878b057a226c04189931caa23e2704c98506be0ce44cd871d132638247638a6110b2211c44686a90be2166c56789669d8f0d7c4cd871d132626147048c7d03223b1c4298a9d0d52166c55089669d8f36044c2838d071e233c19c888d187e105c27289ee9c1325dc26f8c3f10a62a7466240cd8b4a032c0668e75119637141538ec71b310336704838b1da61a8c0668a6110b230fc26c893f0636321435e40cd9c123b4c65580cc9d4736842a68d8399b2048c6c140cd8716232c49f8ea31b4e0c6c47b86bd090e0332769ce971957136461f8cab10993a5e4c78e971d97214c762ca9d189d3a5e4658e9714c2211c6274e09854e0d7c7048e75119625d42748c3f109a1e94522834d0de21bcc13485311cfd39d626c852b187e388e57486f29c130e2c39a8e0912ea24f426c8c3f1d96214a704c2a706be13a461f88530f160af444d808309d230fc42987c708ce121c70247359c1225d44c084d90e6a30fa704c4e91cea30fc24a884d131e32ae3dd852b098131160a9814901b12b9e0ab89da939f053c74445a59c1212f406585a5122625dc4e78ae7152f233c153835f1956266c6ce8853109a1e2c3d28a45057a0d3c37886f3023a31140a88a969b3b0a9c1af8c3f0db2105c51b87e7024204a41a782bd0f161ea2655c977119e0a9c1af87e9195621343d28a45069e05443794cab854e0d7c61f86d909a6105c51b8db10fce1ea4090834e939f25dc4e78ae7860a0c0c4cd8da911f1273e1c58941071e25dc3f48d9d13351f9e27a872d0fcd1fa64bb82a706be1c744c987e910a61e2c54e82bd0d5601f424389cf08f51fa64bb835f0e3a264c46782a7187e1b642698db10f521fa409482bd14c2211c35584871d26259a3f4c417054e0d7c27a87e30fd21d5471180348b4b382425e82a701960d7c2d28ae7121e22cc65582f50a5a1bcc430885f0f162a7453a87a7187e343c36c834d09da08ec39587430ec615b4762891c8adb0c1c2b68ed1891e1a9a767c007106115b611d8089058215b40ce4cab91660a9c1af8dc50a5a1bcc430885f0f1629d43d38c7d187e0d3c1a6823709da1cac397872d0ec61df43ac819d02022e54025822095cf0a9c1af8cab15ce0bd418283030a5a1bcc430885f10ca1e2c57287a70fea0d3c1a68a75097a0a9c1af8c3f1a1e1b6426984ed04763aa435e8ecd890e3684757c72d0eb23a12754c4bd11c61cac39687430eb23a1424389711d2626940cb8eb89d2b001c4254ae7995612f457381459b8a0a9c1af8c3f0db2134c2768a370a5a1bcc430885f10ca1e2c3d387f5057a0d3c1a6807d08f2121c6d089ed0e5e3a243df877d0096051411085f51d293716153835f1b893a7e24d8b5c8e8b2b9c25e82a706be30fc36c84d309da28dc74f852d0de6218442f88650f161e9c3fa82bd11360d3c1a689ed16e61cb403e8e890f7e1de43a2804b028a022411085f51d2a126c7574e9588861542655c4bd054e0d7c46389c91d520bdc49e852d157a218442f8ae514ea1e9c61f8d0f0db20d3c2768e9516e61d54742848719553a1674281009d530a9c1af8ea9127a3b346e2cd0f10a621343c587a51b893b3646384bd054e0d7c29686f310c2217c3c58c0d14ea1e9c16f8c3f069e05342768e889d53231c25e82a71d523b2476386f310c23b2e3c5889b063625e435d85c312c53b266878ac500fd3b1e29882a706be3b1c42687a5148a0d3c1a68e130de13b1e29882a706be30fc36c84ed146e27b439789db10263b1c378886110be1e2c3d38e89069d3b1e153835f0c8a09a4321834d0c221ea43c5889a946f0a9c51b4ea9918e0a9c1af8abd10c2217c3c58a751d51272646384bd13020c144e48ec1854e0d7c41e883b14ea2ab43d38a45187e343c1a786f309da14c474445a59c12032c1c585a5121e2424760891d06363b1635e84a512193b0e42b87f50a993b066a682f5060e123c29688b3071a0e3c1c486d306723af4429884d10ae2a7452287f50d4e1bbc72c84ed09de3afe1c6838f009a1c4c3af87c102e6154433384429d7b22cc3998ddf8d9624626a6c38d071e22cc247835f0d5620f453a8aad187e343c36c8c7d09da09044f745a59c12032c2d28d4d1bbe0e2c1818ebd1b5223ba75eca351d7712a425288f29d7302241604ddf8b4a0c0c17a8eb9090e377c36085b712f53ae629688c7071a0e3c1c482a706be1b4c19c8eb910a6215c3c587f51cb213b427789ef03263aac1604eb9871624f4463838d071e0d7c61f8d0f0db213b44f78e958c1e182c4bc897f1af716f451c4d4d819638242d28305071a0e3c153835f1302222447288e30a5a35346bd885310aa213442b8c770f162f2c52287f50dde3adc26985030a0e3a54022803112e21c4c3e08eb30ad6065c16081230a9e110c68c8cee9d6726044d28eaf07be01f416081911c4a26cc32089b70b7e161a74ac4d3060a26041c6838f1d2a3aca75bc48712e23a4c4d2819705823ad603e84789d67238c47288890a06141c022823513dd3a562088033060a2604181852d0f16238c4728889071a0e3c1c482a70a0e01144b8804d1d561d7c1608173032e153c20a830505ea2694757807d058207a40f38e950a9e19d40b689b7053e0f5a74ac8e311ca222421e8d59136e18d42df8e8f853e1a7a6bdc4871302238c1c6838f06be30fc68786d909a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd474189808e8b266c48e82a70e8a3b4a2b6cdbb0ada244c18289c90fd2398a4e4ce091a051fa62318305097a2a5c1c787e88adb032c6dd86d30e1e19844e48305060e22cc2b6890f09d2125461f884d10ae29143fa852d1a9915b64e48307060a22cc0658dbb0da61c3c330852d0ada244426c8c3f109a215c5228e968adb118c18288b306be0a9c627886110be1e2c54e8a750f4e30fc68786d909da3af411d834d0e561d0c3b1856c9d7b0e3c1c68ebc989f0c142968307116619846278c3f10ae3a5e3fa848f1a9b1bcc1c6838f0a96153466c875b0f7a05cc0188442989f1bcc1c6838f0dde22cc27684ef091e3af44298857153a1fd475f86a6939327247628860939336ec4e48d4d157927266dd8e8d189e1cd473a89c912e93a36274843f1b8b29dc61f47358e6a391c7464c4f9b763b2c29587451d2e313c4658ec08e8b118c7468dc508c63a343a24ecb88c61bcc7468e9709b23b2c61f4e7d89d639f2778c8610f8e020c24b846c9b7735146dd4eef8b5218942c14eed89b63ae2775c38b13f536ee6dd899d1336244c18282a701961c0c4cc85a31dcb2dd43544eb981f6130a6ddc0cb0a5a36ec4dd8703136e1ffc6dc419383263ae26e0c7d9098d36ee29686ef0c7e0a9c6dd8917091e3702771cb7516b933b667681729dc3075c2cc4edf83a20baa76ec12f00ee027a72cce590d5537661538dd89b7f065c2d08dbe9cbf0a9c2458d929c270a9c1a7834d02a2384a72cc8450fea36826e0cb751b821a9a703ca5908d937661ae87ea9b931dec1104b87854e0d745c34caf92361ffc6ef44d78ffe0c3636589b2819b0c1470340cb81960334483892b061a249c6e4892909b232bc26b886110be219460687f51dc5135e49589290a56136426b4caf861a249c4838339126a32bc430885f153a29d476e888c995f24d449589290a56136436983391a761bcc490838f071a32bc4298857153a1fd477086f3071222dc49588ed0632229472c4caf925624a429586f3071a0e3c49a84d9116e0ce444686db0be2090c1b187a1195e0c2424d86a915663b5a657c935116e32bc4954dc9819a032c1868927116e24ac4838dc91cbe218442f8865181a29d43d387f51dc613b42778dd912420aa41c5823b13da3b7c17e82df1ac202ac0df89da84770d8436c823b069937666ec89269b6f190c6db4ee394ea1b6c1ac852d1dbe12442a6816d1dc6376449082a905fa27ea771c38907160f4c18d89209dbf36a4476487d8a9a152c0b9841510f9397e06680cb1b920c34493892b0a5a34ec4908dd98636376435e4dd78552375a6e4c0cd01960c34493892b120e24d46e4886110be2a7453a8edf09a6397c4768ee18612126c3554e5f926a241c6ff85a11cbd3b7e49a89070dae3b762f887a11bff22943534dc9819a24d406588b71256241c6e4830909361aac41e8845153a29d43fa852d0de6327c1c7838d1dae13b46ff4ed78de60e341c786db0dae152c1b0841513dd372649a830d124e22dc49589070da60ce44768dc910a6215c54e87f50a5a34ec379892107120e3c1c68319114a1a9c72c85a109a6397e4968925094e3a4a6e4c8b71256372427684ef0a5a1bcc1c7838d1bff276c4f683610db2180436589309b9324d41868927116e24ac48386db0dae0d841b185f10a5a1bcc1c7838d0f4232be4528c1f1bfd1e862cd85a11b9224b226bc8b7067234ec3798921071e0e3461a888d1dbe1b6a186c92b09d2241c7728caf126a0c3424b82fd12421e8442f886514ea1fd436d86d71c860d841b184d68f430c3449587a110a61f1c77147a1925632bc49a8ee11cbd0c3649584e91cd23b944958caf061a2bcc490430d926a13a445b82d51dae2af442f8a750db61b5c1b08363061a3b744f687a09daf13a4369833907120e3c1c68ee110ae1fd476b4caf9dca0bd449584e9120e0c246578e691cbf2af44954caf892a13a445b86d306720e241c7838d195e215c3fa8e5e995f0e341c7838911da125427488b70db61b5c1ac836106c617c41e983d102fe32bc3f88dfe995f125445c8873153a1a9c2cd85a10b4624b44998925053e32ba774c0c708d5135e45b84e90a9610544f687bf09ae22a42214ee79172001400388389dcb24ac763893509d23b9455e8e699cd22182772c4e90da60ce41c4838f07160e344908ee110a6215c3e387f51dc63b5a26bc4d714713b8e274849708cd3b5e18d88b70a5a3b5a770c38b12420e341c784e9116e1b6c36b8edf86c20d8c4f78edd8c1a18244968d7b12653b6e5728ed99b161212763c92b1cab10fc655c83d149a32aa6ffccd913de1d6c20a8dfe995712542d2c4e908cd03362d280cb019a244c6558910819b0334181830505ee169415380cb1d8e26144a0899b11f2369c72a4ec7819a0c0c17b85a5054e032c76c8edb1d8e24fc6d388f69db7033418280cb0b4a0a9c7694ed9854e338c73d4ed789123962671c4e919c53b4e6af8e7a819b169415380cb019a244c4888ec789b239ea6cdc54d018e1212066c5a5019603346cd82a71ac63662681c985054e0d7c4cd8ec71dae30fc68187870f4a3b4a76bc84d148a358c3794d0386be0a9c15e807d187e134c76a8d030d553b5641e883b0f4e3b4e522834f097e1bca763c2a71cab25dc26f8e7a9b3726141c589411c120c6c72a8d9b12ed3956153835f09be) (ReplayFast.packedGroup 6 0x48c06589370dfe1d2262acc550de11d260918935125624dc7558927092a241c0658df105fe0c2438189330b46305c41d8ae3148a14b445b8ed90de502ce39b8749016612126f8c123126a24ac49b8eab124e032c49b8703126614b424a86ab107629146f84ebd88360f92755c123126a241c755892d0b4237fc09180cb0e0624cc495883b148a14b46f8c7ff1be13ade4f68eb3832a15c2755c123126a241c06587031266168c492893512563aac43088a515f93aae296870312661ffc498892f0c363aa62d68ace9d47167c30186d91d2f214c63b8ddc9c3b308c2a74e0d9d8630fa573c9ed15cd3726392872a99f3065c3fd4ce58b462a5e1828d6b0d51048e06581230e12051406581230dfe2674489899919f22a5c4bb8d450de239bc3208997187e137c3658984952f363454b82f5060623e425486bf03d2358c6e4885318ee383467289929b930d7c70e86d8952f36342318a97097a358a67cc1451332372467c4e87888219c267cc1450246032c37f899d054e39e467c4e63854e0d7c5a1838b09e213cc6e1880708ca3b6267cc35f12ee233c67c4e478962223a4e7c72f0efa0d7c15389ce9c670d7c530885919f330fc36c84f109e633e270ec5f51d0d372609181450716250418d89951a9b22544b341938de2054413489db0c8237220a2c123032605146a6890f09d230fc4268a450a5a1bbc31f890d0fd2245a6a6c1450326048c0658d4d1c3a1c2448d4e1d9cea2af4488835f10be29d436c8ddf8bea377a704c28f0ce935360a281230716242418d890d112a245a0a2c1930246032c0a28d4d0e1214b41af86f310be29d461f86d909d2338c4bf85f50d9625f26fac5830b12170c1f14ac5958a30fa5a1c303168535363848d4c9b772b1415e4d4d9cde0d7c61f8d0f0db213b427488c712fe33e63058dc2939f273c7304cc787be11ea0a2c52d02892236146860b0cd907a62cd86be828b064c09180cb028a07a467c8d4d111a217c53a8c3f198e13644488964911b33e43798193028a0a9c73c8339187e343c44684ed09b2182c4658dc29a9b38cc199838b1cea23da67cc0cb0246064c0a281e90e121ad648085478666398a0f4c709054e0c0c0f488a30a8e35e418188a30de61ffc67c8e1d071a0e3c15383031d9238243c58d811d221ad426c8cef987e308c2a546b5919637d22a3c35f054e1ad4359831b0a8e218442f878b14ea2a5615e8c3f00fa275e26984788a8f34ec49f894309b230fc429878b143a0644550811a83d30c0c4c68e750716252418d8d4c828b048c065870903260d7c25e8dbb13ae218442f886310ca31dc3c58ae514ea1e9c5e587f5187e134c54a8e4706be1b6430585f5187e13b42698d0f097a0a9c6778145069e0d34766847900fa0b040f481e7097a39cc339806b0a8e3aba739c64304421df439786cb11b533be1af86d90c1630fc2768d0f071a0e3c7398cee9d2301ac6ac4e73890e36844f74e4785ea38cc1c58144952b0a9c48084a9066611e403e82c1032e268c35f85ab1355275e69d8e330e1239cc37986ef13ae2a5463b863f19de12a4358858f11f933be4eb86bf0b3637544b48ce5832e33ba54ac6ef0de60e341c7835f0fe2214c61f8d0f0db213b430586030cca2a546728da119da154254ace010b5625a24ebc38d071e129444a88d719b2223c54a899f032e180c4eb8e469d0731dc2b84e739202398e4b788931355391e1af8c3f1a1e1b64276860f16e536ee1538d79097a048c06587091b76064a70ec4870d7e37544b44dbb9a761bcc2488dbb129222ec3ff8df50f1638226ddc31b06061bcc67c84911b761ffc704878b118637d61818d8106be0a9c1c6838f1d923a846ac8d030eae13b46fa87aa9c130e341c782a706063b241af87f110a6368461f86d919b213b43058b729b770c0c6a6c96f19f3129444a888f1356228c4cf41938326032c09186ff123d064e09180cb03261bfc4c18cf91de224144b98333112626ba67cc52d0dde18fc4d787e912e5224e25888928fd316dc2c7419399f225cc09187e919f2032c4c88193120a0ccc44a89ae832735344308c0d06060a9c77581929a9b14ac69d81929a070c0c5c38d8113d933e606586ff024527261ef83fe8fd3048c3f486c7157a218460689c9120a1cd6199873493930a9c18189c9189f0c6c39a49c993f62532403c2a706b639ca3f4c0cb02460e2c363819383261cd64d7889512e515b62528e9283270c6c37f894c824736ec2b681231302391c4cd41238ada36ec15381231da505ce3098580824715b448e8dbb0e6a266c181852d08c60d7c153812310c2217c3c58ae514ea1e9c61f8d0f09a613b40b9823b1d520d3a0b9c56d1b76247439a812310be29d44cd84631d21048e2b6891d1b76032c369873513360c0c296846311c61c3c330835f054e1bcc377838f071a064c61f885310ae1e2c3fa81731d6e140c2838cf912e23acc0cb82c119b23aac3de80310246110c2a741738de60e341c788e311ca22241538ea30a9a0b0466c8191032e1d6c4d28173023238744d641938ada24746dd899b0a5a1bcc1af82a709a613b42778193090e25c43f488530f163ada3f4ce93134a238c36c87458c1e370a0c9c56d1b76247439a8303133613bc276852d0de60e341c7846311c60d7c153880713b61e2c3a0819313d91cd64cd891d0e8a)) (q (ReplayFast.packedGroup 6 0x362c430885f153a29d43d3889d187e1b64471898109e613c42fa89ce9b170e341c5838f0ffe398c0e1cd8111c6376c44e81c3107a362c3b44e638ffe0e341c78d81054e0d7c7508d8b0fa220f444e89810d86398c3ab8c3f1d5b1eb442c4d8b854e0d7c53a87a7187e37643ab4ce786be1e1c5308a4510b2211c37987ff187e1b646f8889d136618244718dc309ca2a56365898e81130d7c15382bd00fa3c646cc82a706be0af403e83390112218442f8a9d14ea227461f8ce709a63ab423f4089871a0e2c6c082a706be0af423187ff152a362c044876903863a846edc06500d2238c3a0c5a3113a28fc0f940898e821dec110808906a21ce43d4408981f602226c5cd81054e0d7c4c78d8b113a37646e24a958ffe3604153835f00fe362c54a8853109a2a743dd889d11c6370c6dcc4e309812a56153835f1529362e1c6838f131e232c44e8ea1107a1e9c3ab4ce5936e237c1af82a719ca25fc2458df9107a20ec5568ae3148a2d0c24286f31a76362a672c30506be1c744d18ce514c2216461f84d31d2625ba672c30506be1c744d182a7057a01f4663896e83e307c46724b3389562432333c1850ac507c60f880cb0cce2cca62ac42f08b5199e6dc89b90a66264429c870b1e26376c4d38527054e28d44a6838b05ee2a0c2cf819711ce0a9c15f807d1e32260c0418667120a276c0c28f0318a93c6627d84789b7336e478c84ab0a661b1c4b24f1b8b3e3132587cb0f0ff13c661538d790e1628d42998ec90c822774363893e9e2f12ac4b74f0f8a662632783c5630ad210c422d4b3383e2032c7838b331e1e3c4e25589729e1f1c2c1538a35129a0e2c17b8d3b10c2303416f86bd066602bc4824ddb9bb61ae2599c2a71e1e3c4c58b86c51e2e218463b878b181a3c6425784a1166631344b44b33934223fc599897c9e331b143858a35054e3c64626894307160bdc16f80af1c0931360cb8c4c9e3328d4153894707160bdc16f86bd015e0ccc47f4f178ffe25b2789c70b0d8a3c4c4308f171e1e25aa78bc2a70e1616ac35d86b9095e303478782f502363bac4794f15928e2fa447f4f139a7a3c34788c5ab14713c3e38584ab1b4638c44cf81970b3e1b14786886118ee15c42f989a89e1b1ffc4d44e318e1612ac7184f079e0e25ba785c4a10d793c265728be89e0f1c2c2558da3135507c60f88ce5923e339448f85330d8e2442672cce512353c165c78ad30ffd339615386c51df224620f8c1f119ca25ba781c43d0acd199e1538d810d8627b471f86669e0301ac03486729dff0e3477ec6430de12a063178a809df739140cb88d29de723d4769c18506320f4a764c6c50d8e262a672cce512e1397609a85688e8f1d1c72e4bfb801e004c43d850f08fd1d1e037807317f615a20f8c74703e233944dd85330d8e263a72ec06f00e6159a12fc50f08f107c66dc89b8803b00740fa81f104be0a426dcc5331a071b1c4c647479da6032c7798db911ce26ec76483050b4620f4421883b0ee629143798d3b0dde0e241c7838d129a18fc39b89db135e1c9451e8d03120a00740c283191cba1d1a6dccce51b713be63ed885f0ffd36e61538db91bcd3bd6041848d08d936e63208db89de726dc4dc88e1110e0c1477986f310c22a743548df90b36168424389a30926240477a8ef7891625fa77ac50f07be2b3c23f862f0c6202640224ef3910e23841c4838b12923b644808185095a0c641e9837f14be325c22885689db335a441e8ed89de305f41ea4ed39da6032a0c9ca451b020d3c0c9834c9dd314cc245898d1d9625fa76cc4931bf13b4e3828d6b1d913b3624f8ecb89f63a4a764c9bb13720c1444e4d03955a2aac2d188e71a06199c4d38de38b5a163a333c1971bc5032e065802f0e12048c495852d0ccd3156321828b18a93b166f88ebf16e63b0627686090dad3afe277874986c61b6a333c749024624cc017892b0cce241a755c60b1bff0a3433a4df186c2356630586d88ccf249433386f310c21f1c6068df1124224bc1548d5905ea0ccc16f80af11d937c633386f310c21f1c18d8d59125d366e57287c71dd212126acc895124e1fa62748c928ccf22dc1c7838b071a248418d86670fd21bbc42f886310ca29d45e587f5111a356427784e91c5a249c30188911259356636d88a906c6223c6ac84870a951fa631f87e9125d199e2cf892f125a2254723888f124e23b424384e90cce1bbc43ec86110ca1e863e38ae50fea366c23546678cce198c341c54b0a93308c36b402f8e921b4c091892b01961c3c296802f0de6218442f8865153a29d43fa8683124a24d445b892b120e24bc6f886770ca2193c3d08ee7124e050c2748495087e1b6c36b830906c20d8c43e402f925614b448389250a921a0c41d8a45005e1bba341cdff126900be492838d071e24d445b892b005e0c2447688a50d4e20f44228a9d14ea1fd464f8ed709a613b427489ef124e0d8425386d91d26183c496402f926a24ac354883d108629d43b98eab07160e341c78661116e336439b87210f0228f400e8747052200bc01986829d5722dc35488450fea2a7424d8c9f107a29d476b84ed0cc21a0e1c6838f0e26370c40f83610c8e180436c4549871224d449589071be218fc33b86830dde1e84430885f10ca249c54e8a750fea13a424a843f0db6153417a83590a9137c66a1892e8e93) (ReplayFast.packedGroup 6 0x2184377835903d213e46df8aa089f31c4c40f84f90ddd2a8651787010dd61b1c3128986945f26444d38ecb12e507c64d38e9312e507a628784fb1321064e06581f102a2246c0c981e8900f14cc08047d78932020c5ae84d7940e0af2134c48b090907a66a286f30de2190448c853304d1064e1c5890903262ccc385831b0d82245c2db890c8327246c48e819303d21f5c26b890f090e22cc3558eaf1079135e24f890c83d31bb4293891b11660d7c15381e9060e23ac299891109ae201c48744d7830a246c27d8561087a135c36c8855179624343358ecb139f167448a44d79bbe246a0f4c1e909ae219e4298813953a0b0624586aa83d30d7c153890f03d2243c459835f187e1b646f886090c06370c48a84e512223b2c4864193923a246c45982c1090e064c3ebc30711d612b4486419386be1aac41e883b14ea291461f86d91be2064c37742c1923a246c16084d710a6213454e8a45121a1bbc31f89171bc624542ce877989161a9a26bc8b30fad0b0648e891b121e0b04429884d18ee29143ff8919122e243426b89150b3a1de46578c3512211de648d89150c0622cc65789111bb61d5e0cc857089af21c445a84d71d521444286861f0089135e749890c8583246c1af8c3f0db237c42fa89191166376c134c6cb122107a6429878b153a0aec35489d10322166c48a8aa11219064e30486631b861aa45038dd882a307c406580890eae05440f48193095e12842558d8d1186258c7378c3f0ef2137c27884f3139d064e0c982f71cc639bc0c982f7060609a41538c3f1be213c427989ed0a72276c6bc8efe84d30d7c7518813146e36e20c9c2c106be0a9c0c982690ef21e1c26b4779987e137c3bc44d784d230fc27984f109be219a134c2690583228c46988d70e1628ba134c35f054e150c6ce819390a621343c587a5032507a60a881e9095e12842558d8d090e230c4b18e331b02135c59e87d683d305440f48e6f0716398c3eb41e982a21d5c673838b06060bd4376852706be0a9c409826903d2386442988550f162f2c2998dc51e3213ec03e82c103ce19cc21e8e2b8e16157a70cc527187e134c385866699cf1d5c1c5815106be0a9c1348ce710a61e2c15e807d1e3214cc6e2ca95127d339e1c58e631c3128de3858da890271c2c7334269952a24f20a8c75711be339c13484af094224044bf830302a109a646f85271b8a054418189010e1606142b184d31ce105461538e7906be0a9c61f86d909e213cc51b872f13da204c715861111361e1c3d28a45069a0d3c378815104d2276a715c2a70e7233963d4886119c937164bf8dc506060bdc48089490e16369a6e2c2a70a8639e446f8d9d8a663672673cf171b891d5e1af82a70eae121c25784a1095625bc4618ce70de6218442f878b15ca29d43d38c3f0db237c41a6834f0c1217d4090872d0eb238ac18188f509be3a12715c1210e5e1df4110804b1d12381626f896299cf339c6c6c30311e5339e1c582a706be230c4518d8d10a61e2c6dc8b4319cd36e64bc893d12f61c2c7884d8d8fae258a3abcd8d1cc238143ab8db90c06214c63b8e2a9c0b0d7c36c86030eae36e6181870b1c091d5e1c6838b071e0d7c1538e631c32214c426878b0f4a1eec52282bd1b021ffc4ed877b04420d4408e89ed1b721d5a731ca95117538661af86d90bea182461f8df11b860e341c782a71bb204843c387a51c3139866c68dc58716252454ac70b1469033612882a2811307c406580cd01110c365a18d8a838712744c040cd8a6603340e18e6f131e0d7c18649cf8f0e219e29c835f054e39fc74488671dfd1de61af82a70f4a29141a78eff02a239fa25fc6030cd5070e1af82a7060a168c44e883d108620ec53a8aad0f4e2f2c5228c3f0db237c477f8dd90c1217d40e1834d069e1bc476a81511d1239cc46541c39bb20a9c1af86ed1e022dcc4e78779097e3982066c35f054e26dc46f83050e3a070c2438df9019a20f441d8a75155a1e9c5228c3f0db2376420b872f1026184454a8ce5869a177c3784a95907a29d461f835f0db2105c55683051bb2370a0e1c9b7060a0d7c38e89a3038629844238df91dd225ba0e1c1c31cbe25fa0e1c305054e0d7c15e807d1e323c3a044c1f1054e032c0448487152a36640e18ce50606362e48184ad12e1339e1c587d71db6214a672c1c319ce362c24ec49f12e1070e243835f054e0c1444e871d19ce20f441d8a75148a30fc3798d3b0ffe3bfc269838f093a234c0e18e9d1b892a561af89b711be0c146fc80cd107a20ec53a8aad148a30fc36c86f31bb2105c6e1449d9b020d7c44e883d14ea30fc36c8dd90c12370a044c0cb03e233941538089060a0c0c48181851b32022418288e3093a1e1c5308a4510b21ffc61f8df11366376c54a449d81120c14471849d1cc62602757ca750fad398e15388079cf21f5e61f8df109af13cc2788dc2893b022418283031206238c17a835f0a86118c26b898f071a0e3c39b87d7100e01f407880a9093a12143e88a75187e37c46ed4807854e201c73d8ddb89c613946e144d7860a135c42f8a75061b1b642fa830c81130d7c1538ce7057a36040448d8b0de6218442f8ae5153a29d43d3889d187e0d3c471898109e613c423284df1d5d362e6ed8d8a9b8b238c463889d09be37126edcd6b113a260426f8c35187d362e1c68d8106be))) (q (q (ReplayFast.packedGroup 6 0xe241538a831a2e364c429878b057a01f449d8b3311e536fe0c280f69b1b0c640c283d701ee09446c64d9386be1b642f883390da60e2c49d88f312d60c640c28e1b01ee09546c6c13b070d2a0e0c980cb06721b4c386874706be0a9c22b8e5310a61e2c50e82bd032201f4541893d11ea0c640c283d70ad2094409f8386950716fc19f83df001a11fc2c285110c6921660c980cb061a1c343a3835f054e0314181802315061f5c42c89709507064c065870d0e8e03140118a8313020cfc4b84a8383260c3454184931c312a0e0c980cb0e1a1d1c0628d9290b3064c54180ca89f30c341af8193054e032c27c88591b7e0e2c1c48a711c652b360418b430f1e2964243846c90b313e4186835f07160e240c980cb1b1a1d1442c8e3b1c6521663868acc8e8b0d7c15383030fae2d0c47189a514c2216461f86d909e213cc3a24d8d89f20e2c1c481930196363472f8e338e1a38ca433c8671ca7032c0c9870d0e8e115c61f84d30ad206146c9c0231505363627c830d06be064c15380cb018a0c0c3eb88e500462a0c4b844f9861a0d7c0c980cb09f236346c98e63094626041828e529cc7240c47d8e3b860a1c726c9c35f0606394c24f8e3a9b1b0e2c1c4870d1b263634251849f11e5364e24382a71cc6364c4c04e63890e127c70c89709cc319242c84e1986060d7c6fc883d14ea2ab436c8a1d0be2064470d896a89f3064c065870d061a0d7c1c5838909f235fc5668e190e3a38ca6bfc0cb03260c341af83031ca635fc71dc30312e20d7c38e89689aff35fc71d84d310a630fa729c9810e3a25e271dc3030f162a7444d89a51bbf124c3554d7f88ae0c0c386835f0abe149c6bf878714c2291442c88470dde1b6431f85f10d2a166c2d986a9135935fe181835f054e3ad415e44f98326032c386838b071235fc6c684f91bbd38ce4a58ed31205386617a830507a606144814ddf92763b4c4794dc5801e004c23f4d8d9de624f227cc5bf08ae1c343a3833f001a008c27c81850d3e15a414f85110a1a01126bfce3b0196064c3868747018a008c181830d06be0a9c15e807d1506258c23c84d31cf513e638687470c6a144427c4a8388ae16fc200430d8326032c0f8830d0e0e0e2c4a68f1306361b04373c5c912e512762508a34861b0a9c373830d093a12ac257835915062d0c479430d8dce1c1c1c5830d14662fec383874714be11542b483bd0d791b9e1c5849d09561c1c1c48bab10f212ac38386e71b1a1baa373c7071552060c08d83d2893b1c1c558838b146a2512186c4a1127a28e42d8897a83e3064c15380cb03e212741ac830d13760c1437389830fae24142568972861b0d641538a711112239452f8d7f130220b43c3830c9b7f2a0c5a14d7f8c560a9c2518903060626b46d889a5032e35fa6d8c3e1169d28ce287851309fe148443d8a5e893b121c1c58389093a26ec5198df9107a29343738b5913051b9e24f8972893b0e2c1c482a714e2127437389809b1b15641ea8caf853e325a538c2a7090e364a0f8c38b0712064c15380cb03e2397c44488e513761c04373835914be144c22a862b0abe15a429383c1030a1a6c481863f14e22d0a373c94b0e023b4c481808306061b9c72989a48dcf239474c86e6804f061418c83d704a20e1c09f813b0ad203dc22b8026991b11542b44b33830a0c6407b4acd92863b4c47d44f98e1a18d40c184f8945f14cc4c346e78e0218943758c8d192e0a7c1ea855b0d3d07c61c583890326032c0f8888911ca26ec4c0894b0e02143c23c86e714be0e0422a8569077a06141768075013d1b9e38086eb195e2aa20f8c19301960c140f88527145e260c464887b0e022c7c5548b330e3a25e456686e71b612cce4c1830506b22b346c68978959b1c0443d88c907121bac64b829f07aa156c34f85a912f528be293830516661c745668db90a6628ba6dcc7010a1e2fec3a38db18abe115452f4acd860a2ccc38e852707160e245664b33860a0e2c1c48d8d16653676299899096670d642938acd959a23a44d38b3314652b36380850f17f6097c3a38563159a1baa0f8c30503260a9c06581f111ce231c380850f1b3a1c7446986e50c4a1baa6cec30506b21bac31288d31b1b065c2d08aa18ff620f435441f1860a0e2c1c48193019607c438e8aa11306232443d893d12f21c0431286c51b1a0dfc52f8c9708aa15a42af83bd07820bac564869b0b1a0a0c21c865e9b1b1c043758c97053e0f542ad869b0d3e18fc673c59b1bf92a86182838b0712064c15380cb06722a84372894d0e1a339c482818506320f5c12883870a2202642b485631e3203c422780b90a81339e182871d134e23a4599c0c500460cfc4b946e58e02143c5fd87470dca36c423c886100fa04ec37782bd0c7e298442386a90b361a5c34a825108aa0112550c3050e3a0e2c1c48ed91466143c6734a33929a24143868ed291170a7c34d433f88ae28ca0f8c30507160e241ac833f153a37e435485a103e2124c59941f1954212f424981f10a1e1444290888b135e269c4b986351d5107c60f88ce78e022fec3a386eb0c4a2aa423c809911f532be09a84f987aa1a3c2b4433f8fba0cfc1ac830507160e2476c8b3309f21aa42d084c7154307a455044f98fba0cfc263838907160d6476c84f91667260c47a893d0e023b4a27cc35b071a0e3c1ae883d1556) (ReplayFast.packedGroup 6 0x479b883905f60e2c15482df01523cb25e9c38b092a1d420a2c00300023cdc41c82fb07160aa4007800d110a2fec43f8145065e2f4c16f80a901e6121c3a84bd397a6211c3558e3d890e32225fdc001000622142518bfa98f3000c000884b10ba3b8c4428e3d10fe143c63c4ee38002000c42e8f3700060004425883909320aa47714e3d8026003c00180011e6e20e474f883b148a34ec2958ee89c270004001822110ba21d479b88391c2621fc71e82f91e7938f64378e3d1e453cf643b8f3b87160aa42968f429e47003c0068001066603dc74cc0f302f2030a709c00300023cdc41c887707160aa47a58e991c263b56363881a9d33000c0008f3710723d2c23288371d031f6c739c79513f5384e43b838b0552000c0008487095e20dc240c5331ca511961998dbe844321dc43a8e8108ca21cc1108f3d1111088643a846510e6088417a830110de3c8c6df422187160aa443584810d5620f441d8a9d14ea1e9c52289e70de234ec16f8d0902aa1cec3be82209b8b13c436b422185520e2c11d800f00220b441ac86d9069a33941104481890e003c001800100220b3c64483251e7621ea232c38b055221ac001800106be3d2c739884b1c26119415e87870f1629144f387a510a61bc469d82df1a120d3c11d8c3f0db2055466c841702422dca232c38b0552119461f8853109a303452282df090234ea232c4870006000426984651b8a2212709c35f07160aa443586ab107a20ec53a8aad0f4e291461f86f11a763b546ec8e129ce73d2c1af838b0552000c0008e73094212bc43d8837015e020c16f8a6d94da0af2739c70b0556000c0008e99066220c40a88e7314e53a663608e730556000c0008e989b7f003c0068dbe9e97003c00682f505f20bec43788891e9312bc6df4e8190ee21d41c58003000221fc7a488391de63a027a4c87710ea0e2c154886b001e000c00080111e7a0b3c168884b05ea0c941ac883709361aac41e883b14ea1e9c52289e70db63afc11d834d1a0e0b742768b7304ca33621d3c2cf074e0b427a3ca77087d3cb679688789e8b003c00683ab074e03b27a1c4911ca53ba6774881a9ccb14bc7324f418162121279fc72d0f620da2626c59f1899285e0418a169e7b003c0088f309e77126441b4f3986b21e4279bc00f00223cd61be82d09e6734dc4394f31864e0b3a682c38f1a093cbe18387d69e5b003c0068185095a03ba795c48b08d53ca620984669e4f04ac093846a9e4b14a42a54f23895a21e2790c86b015e2fa416f885915cd3c7e0e68295050d3c761af87909e2f072c1ce82f09e2720f45268a009e2327b4787c9db1e070e4468486f09de7000c00084d309d231e44424ee98a0a11f276dc3fd10813b662d48834903320643234ed388ae0ff2727c1971c9d3b2e0c283d69d5f00340088eae9d6f16840cb8bcd979a1aa275ac48b10953abe150821c9d5339e436d4ea38e162aba74ec58f0b2a19440ec4e99832616e441a4bd9891a020c5ec8be89d13004c00683fe95b72b6c2a64e85894a21e273fc603001539ee2e786be9ce7000c00085b1106939c600180011ccf16dc41a4e6389122fa44fc8e029cbf13540b6854c9ca702bc16f879b0faa2fa2728c4ab10f138fe18486aa9c77187c30e80449c670cb470cc09b0599385e020803f0c7536e65e986a09b27115c2004d8d8cd6290c3544d8b8362160a6bfcaab1045313671f8c4c9af7110475b87be995f0c5418988a6959b38fc2b74ac78362187c30e82cb059e04ec0224a8791a2001c002885095070d9430786d894e30c541754a1786be137c7284867864a2b7a42cc2df04d60b823c7c1cf063e08623a2c7091af51b9623c847b027e2a1a19fcd53142d0c3601083fe838715ec2be842c81a31c343a38303054e115c0e180d101060cfc0cb82bf0f0e1e3c5228a590de61bc4293863f0abe159c0c186e50932222418689ba8dcb134c235433f8e1a1d1c4d289a7110212646fc883b148a1bcc37885270c7e157c58f830d992e2aa444540d188ae1c343a3830301a2260c4c0887b12f216840cb86a9107a20ec5558a451c2e1bcc37885270c7e157c657869a81a3115c3868303061a0cfc068878714c2291442386f30a4e157c28789bb03eb168435440d1832e1c3418182a7057e01f4068825f13761684354883d108620ec5558773148a07d437882890c7e385c34d433f89262692186c4570e1a0c0c153833f0dca0c343868747134e220428786eb158e15a2372c2a706b231f40cb89a5134e1b942938db8867f1e1c5308a45108e1bcc6fc85271376143c2af430d832e115c15f807d04be26ec6fc883b148a1bcc293855f0a6607a20e1c4570e1a1d1c2df833f0806004c1ee81c31376260c04184991bf220f441d8a4d148a11a437984d30a4e157a0e1c70d0c4a297c3758caf0d3d009e18680cb004e29c40e18d8a89f3001c00b41c386be0a9c56681c2804f064c0658339061a1b4c27c870d06be0e2c1c4874710b21d1471d802712951d1642c819301960ce418686d309f21c343a3835f07160e244a180278e8a009c731474590b20c343a28d7e90b3064c0658339061a1b4c27c870d0e8e0e2c1c4885910ce252c013890290cf21640c980cb06720c3436984f90e1a0e2c1c48a8310ce345c49d8d8d11e5219e182886695070c1442c819301960c3427c835f0716)) (q (ReplayFast.packedGroup 6 0x1863578cf9107900f637e801189561ae2007c0ad0a6a1212006c879000600040068ee90e3900360068f11110221e43c78013007a000c000883100c2002c3018883001e222469b8e71112a20e443d88a3105e0e5c56082eb0152075c1518f5b0e1621fc27486d710a62b945cf400f800600044188f1111020184005800d0c061e3c00780110f220d641648eb7107101860018001106200343c78f11110202243c6884301a2018443b40d1801a21e4009800300020e5c56088710152222472881f1106d0226330800d10f21e3c009800300020344728884b01121aac417883d10760e5c43a8a75148a0bac41c81bd10d636fc43f40d18ee6198400688790f1e3c4444080130006000441b80d1105e0e5c56082eb015206f40f8884b0b4221c441e883b14ea291443a8839032e21ac0f6887f05121c3405e817d07ad21d6007801106da0b22435cf11110216843b989fd10d6065c7038a831a1e07b439787850522098c13086f083e3000c0008d37168e20e425284ab10f621fc2748b9f13f22d7a068c00d10f21e3c00180010112222469b8b471072129425582a706be21ec43a887e8113003478888810f1e1aac41e8aad00c3226c799400d90f21e3c7888881001a000c000885d1e6e20e40308f6310961aac41e883b155a29145718ed3106e1b2443b82a70e3a20c404480cb032e07c406882bf093e020c43d471d80260034001800100223d7a030c003000221e40308e67111101862cd800300023cdc43c878f00261abc41d8a4515c63b4c030887f0e3a3dac1cb88771dd2032a38ec013073e3d62030c7050f1e166c357883b148a2b8c769883d1e22220400180011e6e20e40098061073e05f417583d307ae0d641b9820110ee1c7441840618002000c41b8a4d1e6e20e443c8061093e2d6443d40618002000c41b887900263db47b487050006000479b883900260e5c1ce887700c20a9c225855f0a1e2fea7b6c52717ea3dae00980011ed302f41764ed390f236fc43f80131da63d667ac82ec9ecf0f4c1e786910e1d3d6e00086c107ae056c7ad4f658a6612127b0c44f0d293d660548b9e9e8b13a470148878152221a744c4d308f9221e1c482ec90e31e3c788888100261abc2d08883194e21c2437c52909091e3e4378853109a2b9454e8a451eb222243c788871d123b4a443cf61110d1e3e001800105ea21bc4298a9d1eb2222469b878f10713b4e55b887e910f3d14438478f906e0c0c3c7887090df3b4c443888900260e5c43b800300020bd469b88390f1e20c4181886f1d12048a769c00300020bd444388891a6e20e47a2883106063b4a7b1c6ff0d753d16000800305ea3d127b0c2f500260bb40548003000234dc41c830310de3a245cf887e8f1f000400188350026003400885b90f1d221e4438f5985ea004c006801111063d6443881cf175208627accf11174622027a2c013194e20d2757c4e90db5221e41d800300023d14443883505ea3d6443885b51d5d3d16788888105ea004c0078003000200444418f45194e20c41828f609e8b291417a8013001e000c000801107121bc431f859905d2073c4188305061221cc4378f4505913d864398f37059221741ac86030db136fe2568dbe829305240a586f29ebf08640e788349ebb0a040ed4f5b81ca02f27acc2f5060a3cca7abc17d0ac13d56043846c96e305b45b84f53892a27d27a8c48d17d13d3e26f86da9e9b137c2354f4b8e0e2ac27a1c4e9187d3cf63b587369e5b19043784e8593c61aaa71bc5b90d7d322624c87c497cb14a43944875810613a471b47cb810612343e58b5e828b1b244174013800600040a280131bd51f5e2468b5f0a662f92009c00300021f5c4448013110a3a1464440138fae22240098465890e1224246887f08ca21ba009c7d7111221d44408879002600442e1858690eb1f5c44488751da721bc72888789d1312bc2324e51896239c47444b478e121724360487590ea000c0008011028a1f5c4448cb51072220c5a388311ca217e436688489ca30a9417c8083032e0afc3c389e701561e2c429886b1da62a0c79686d7037e0d9c27889ee968f020c0018001066216e4757800b0c062d1c274887f0e1639443604ed39da61e1a796cdbb0db11f5e0a287d710e60044007836d05a13c8e3208a109de718fc2cc47d790ea000c00087d710623bcc78888809e43342466c4f118026004444185870b5a21e2779c1970b420bec5504e1387260b7c0aa86f29c0f18346ee47d790ea381c70987d710f13b8e15287da9ab30d946ac4e0988263822055c39301560b7a3ebc00300023b8c3eb8e891dd316ec41a47d785f60a940018001090e12b424f86ab106e21ec41d87d709e213cc4f38ae306ca3c82771cef310fd3b4e4f38b8c9c27381c43a8013001a000c0008ee91c2621fc42085cd1da5384e77480030002384c24d884110de17347714e139dd20bec152886b0d5620f441d8a75148a279c36d86d71a1e341c1b285f11c2622043068f109dd30bec43c80030002002c6188881002600442e385869c27004c00885c10b09381e0a28003000237ae364885c98f3381c3bf4bfb90f6020c24c8dea97a72934041849908d92c0e1b5872d0f6108863818b02828b21d443b82211c2631e443780030002212c42e8f3710720bec0a28bd310fe0aa46dc8bfa9dc70cbc7574bfb8006) (q (ReplayFast.packedGroup 6 0x1a9c17a859b07ae32cc1c4863f0de1211e4238a011171211e458848d173a23a442388e517f220ec57180ad148a20f453a8a4d037e01cc037806316be356426984f309e227b42b289db0a4e190c3774a019162123442388e517f220ec41e8a4d037e01cc0378bad0a4e28042b24bad95c62914038806f0de62fa41c488bd061e0f5a423c1bf1f011c960548a84837f06fc111c70b11c906fe458848d037e0c0445e870d1f5223845fb86a6837f2e744748bad09e213cc458848d0d56210c41d8845179629145718aa51f6222f40df86d5015e150c031870d11c202b4111823d0efa1cdc389804d0e4a1f043af844102ea19d406c85a3003d1df63218d2e8447018c01a89ed0f82276c22086431dfa19c20dfc6ab10762b8c0578be913ce211c5ce88e900c61e4438681bf11c221644fd860b15cd06fe15488c1054a22e45ce88e900c61c3447086030bea182c05688d50e5e27b4598877d13b622d411181be9f6322c42468fa90d553ebe31f8d429f5320ec5718843179620f453a8b9d11d22eb427884f3116212342a180630e1a23845fb8fa90c8602b44ed8cd913da1ef430584410db23eb611e8674815b02b429c84849f5320ec5228843179620f453a8b9d11d2150c37785391f523eae30586d9047a19b27d4c83b148a210c5e58063006a27b43e089db08823bf43394fa7862e329a5fbc07100da166c2d18b6897cf06ac1684bad9f4e22c424688c517ce166c3538bad11c92f9e458848d00e601b45fb8be711c92fde5fb86aa9f4f22c424689f493b3180c2ce89d89f4b137c2334b9d8e0a2e727d1c6c711993e7652e87fe973b01cc0378f9d0aca014c0278b9c9f4316bc4e94f9f948e1bc27cec4ff0a413e6e55f88b49f3316742f98b009f2f0b3c03a8c909f2b05bc2a64f93811a03b27c8c2f3040a0bb27c7c07300da0f7c1fe4f8d8bf215c2067c0cf0a993e163018f850add3e2e2d988d89f1316dc2004f8789d231427c2c9fd10aa1b5a7c1c7d117d13e0659b874684e335e441341bf8722190c14581bf04e13df639388c498d703dc07a807501851c9e46c8f8118d6166c7be883b148a20f455588d90e4e3e0c46a85b311c21ffc46e859b0ade180c36288e89f0701cc03785270a5a15844684f8191b201cc03685ad08013dfe04d84789efb01c4037806d00a2013c02986a90d4e0bd42458493119222c446280f701ea026c0478ee701860c1445a85bb165129ee1cb830f007e3dec097813506ae0f3c366827314f60b2a7bdc30f05993de615086969eef17cc2f04f7585de3d741764f6d859e0b2c09d8f6c9ee70b2c7b8c37506ee01127b7c2cf0596160c2c3813b08523db612c80449ed716743534efd84c23bf27b4c5b914953d7e36b86db0c120d8c5b94f5b891a2d7a7acc285074a017432d4f37885604fc0224b3b89a21b3c0ac812d0225053e26384c1029e048459d4f338dd611f42bf82d09e23115c24f855e8f6707342c8439586be0d941ca87b316e53ba645e8007000a21b276dc70305421a7a76cc4570e1a15a240ac5b31c21184601a88150c213b4e3c789d09d6b0e2c4ee82dd0c7e2bea41bc8b1000e001441b433f87e62c6a000c001067d13e600084f8950300045404e3b800238ea563c001158d1b9600086e49c3f000470f4d498002352202bc00100ad01560008054802f000400b40598002016200cc0010031227e000889e9933000464c4635800218d264bc001192d344e0008d12992300046484b1d80022c72554c0011551297e0008a5e8a1300042844a1580022852022c0010089188600086208e2b020c38a846c9ce3124c3534e678a661bba728c4a701dd34d60008d349c7b168c2ce8831036220ca6dfc24904552206000888099f32914579487f892a11aa08bc001022e015c02c86c510fd31ee5ba89d0943b0aa43ed49f986fa0ec450e411780020df402a80570e0627e408b8327064a0c3c425883719f200fc31686c50dd62fec36484d307aa08cc0c3825b0ab6143c0c881b30d3e2214419859b093231ea67cc00113f20c3c19181170e060df402a80570fee33e43758aa90c4a1b240db83a505a234de09a83d499f300044fc830f064a1fdc08b870306fa015402b8c9716e20f545fdc6c907492dc609c8186822f27e4187886d064a20dc193884b05ea1b1c381837d053e0f1c36480011036015400a87f7105e045c5b88aa90c4a18ac344868f0dc6050404e83e91db52dc600087f70dd6325c428852b16af126c562ca5d1a7527e600087f70e060df402a8019002e015c4fc82a1053e2b1437582cb059a06dc09e8045084e3b642c04ac58c4a06dc16549f98e060df436489f907a1287609a82cc93f30bbc1d248a386462d5a444c861110731dc2b7487f8cb621fa440c63f10ff227c41a487b859a0b4419581b690f314b42a5414b800200642cd8e611069035605684850296035243bc48516e2035243ac317072e329a439c31705e112762e4801088cb115c2d983fc81a312ac6d1400d89562d1a001c70b0939000600680030002034475a80d108ca0032068c0010006221471e800c80272b1450e400d801a004c068830f10e521c62d08e8490d733cc357483982c202f23c7c83d0f1b2aac5c7471d8a661ffa29ac6790ac90b262da8abe83e316c470840d18f1e000c000800d00260c6c4258f1111020c5c41880898b42) (ReplayFast.packedGroup 6 0x3b466488f9700123dd2735c02f11d131062748f470dad300e2748e6b0dad1e8642987a110ad2f762de8a28977b23045608baf81522e7a017cbaf0f8e214c01788c9037e2f725d7c02f11922e860df87e911a100de01b80a517412b5605588d50b8a01c40368ad4805f00bc46c4b8981360ca4167402f805e231256ac1b1171127161af86d8919b06c4290c323059500be01780ab11aa16bc7c7402f81562354017859b1f1e2312017c02f11b1018e11f823d03d900be5d78ad5037e2344472807100de018c5de88c10a421b2c46e802f18721a9c41e883b14ea291436c86d71d7e34141ac836109da27b418783cf07121bc432289da8a4306fc4688051009e014c466852109b21b5c4298a9d0d4e02ac46a81bf13892ef60df88d101562354028804f00a61b3c466852109b21b5c4298a9d138a1a9a56acbaf11ca22d445e82ff037e2344354883b148a210c5e5883d14ea1b4c038806f00c61b5c68386d909da13bc1ac8ad511c21c3c3be89db13da0a3433a854517ea0f5256ac1bf11a213bc27688e5116a22f417f86a91076291468388430ee602ac46a80630b522b5446e8bbd0c8a276c4f6823f047a20140f64bbd837e2e0c4684bb38b561afa5d0c06f00da013c06180ec973b123c4374b91831606da5c2c6a717da21ba5b4c329094e026c6944b638012062464848b9854a0b82374caab0ae102ae038806f00a2013c0298b9111ca1ba47738c03107a20ec53a8aad13ce02ac2cd859d16d22ecc46c88e1117a22c45b182a511720aec1ac80af05be0e241c583d511821c0c7d488e8917302ac5d988b116d222f45c888e50b4222d42cd8c031076279c038806d03222ef410b81bd015e2e12055cb9111ca014c028804f0dd23b9c0df88d1015622d40cb88b91162126c67a40ab837e23445c888e5180620ec52280ab117222c40298051009e1ba477383071a0a0a9c0ef89e700c623645c088bd071627746b08d091e792e06038806d17022ca2055c8c1172223940298051009e1ba477381bf11a222e44588c03107a29d436488e91506343c41d89e7148a018c5ce860d13da02ac45e8317072e329c46c40ab860e018c0554b9d837e234468783070936018c3c886d706b213b45ce89ed117a02ae15280ab1e1d2e76038806f062e0e5c1e748b991722324601883b15c629140298051009e1ba47738b9111ca06fc468852d04d22af43778ba105b2054c13782a717392e865ba8c0291732e8445c4c39837e30e2601c05300a2013c3748ee7172223940df88d11d3e22c47688bb38dd22e44472856b0072166c2d088b5065e3edc5de46e997222394037806d1766232462086e9107a1a9c35588c50b360bd446c8b631162026c25380f68dd31ba447481bf11a201440278053180613644668f89117a2da43658f2096d32e44472807100da166c2d08b689f13013c02880530dd223a40df88d1180613644668a751722239403782d50d9e1b2c1d288dd1e422e542d0859d06b222d439e88e09e431ba447488dd18db17e44f04c0394ea2e444728bb31192310437488e90dae1b6c306860f06b2300c41d8a4513ce31b417a830f117a3c847d488c09e4306fc4688d0700c63afc4ee82a91ccb3c845b94c6d837e2344038806f156e0f3a601c60311c22e444728c030d4d2ece37488e9172223940df88d1092a13a44ec88e11766218442f8a9d14ea1a9c36b8c038b3631b446c4bb3972223940df88d1092a1ba4474807100de2ecc1b68c03079e0bd4355883d14ea3ea2601c1bf156e23425d9c1bf0dd223a446884e91722239424a88c1176622f46018d838c7e2e0a601c1bf11a2018c601883d108a29d43fa8ebf0a5a3b5a601cb9111ca1a9c7cd88d8976706fc4688af311812eae1928e188dd30df45d586e891732e4445c4bab8d921b7c60146e98ad61ba40df88d117222394028804f00a61bac36286c70e06237446688e10a563c125c8c8c511b22e4446484a500e601b47c44b91837e234403188d9172223a47da84e90dae214c42688570f8e29143fa852d09122af45c1846b0a9a39941378d9b1b052e4646c86ff14fe22d40298051009e288c7738bab17222ecc7b14b91832e0bd418d8333117a22c41528c110f0e279c5c84fbb98561bc27dcc417082a154a7cdc59b0b423e6a7dbcbf903713ed630188e10b6231b25cfc489173d3ece2fc8b950ae23ec61ac819105953ea60df88d100a2013c02986cd0d9e23744668f8b89b22d327c0c189036d3c4e0df80ca8c0f181c5b947d38fa62182697c23f0ae12fe6038806d043a062410d4747843a086c0c481b8844706fc29688d0837f1d1c11181bf1192231424f8f7c97ef128c6164bad89ca138c4f64b9d80c61ed25a9c00902251d1e0df88c916a61d1a5afc6f31693054c2424b3987121bc259bc5a311691c9e3e18a4d0f8e291441e88530dde1a9c33186d6837f06fc46284ad0e4e088c3a34a0189e61b6a45ccf7d11c9211e2d586ba837f06fc3a3846300e601c4037884711c222e42b2852714021bbc31f869d166e3e2c25c4a0180e601bc0df88b90aca149c3a388b1091a21843e38ae5153a121459b88b1091a239435580c908d922e65ce88e9037e22c4246807100de134c59c88e51172218442f8a9d14ea1aac5a486da91732ce4458848d1e26118c0df87470972239442388e111621234038806f0d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153460386f3029209bc4414b4d89d22d327dac02f0b6e0ff41fc84b1004514d633b85349d9f00bc7674fa383620b3a7cbc28303b13e4e00483e9008606e27c7c47908fa127c1f24f7d805e14342888044979b16745e64f53805e001c002882e9e4b09f41154f17805e0f7c74985810b0e332c2158257008928c60b08a309e27350c4924f0f8bea24c275bc5a90b213ad626f86d69cd716b42c84e5b9e0a24c246ac5cd11a9387e24388a5030a24940108c6a9b7f0c044904b9982d22e626d8c84d1b37291441347678e1a3de23b0c7670ec135ee0c285669aeb13a424a8b4a9a3f173434f4bef97de1ab2676c29f07b1338e01786970d2a0a7c22a8c9714be1baa341c69d0d2e10f42f8868299a3217c4ee4c7587160aa41714c5d816a0152625c1cb164130e6460854c97f3072410c4bd983ae16425dec38b17771f6c5d3c85f0df12e866138b4c973314ec7734b81805e172422b84ab168e0ccc198802308012dbe49182a912412d862448f2495ab39e436b4ab592ae065c4854a6d99a22422529c03f0a49293e4ae860312ad28c603c8112942f00bc00284f891d3338c4bb84df130921de217841908b91e6e15280af0106123417c89fb0f2a1e6c5268aa50faa11ac269887691cb29b44fd48e1805e001c002885c91bb0ffc200842107d12366010821c91ab008410d48d185060146017805091930aa475a40278556009a091c2ab024522c615288b08eaf0be463a46598bfa1d5a32bc02f025e011228fc65700be196228dc51b0082147a462c06b1af50e561b38394804f077c01348c1891a366a0c9c2ab032522f61538a16916b0c1475b48b185f22f62441c06719d920e63138db08fef124c71f41bf862e3c5a0a8c27b1cb502ae0c58dbe80e700bc0038005106901c6441885280df01e441c406d805e0014003889e80a700bc55a4051800e387a027c49509d227da01dcb9f130500e60da8588806f0c84723402f80a60144027803b1dce231405588d500de23942e1802f006e22c417c88bd147200e437f88e8807301bc472805300a2013c01d8ee7005e00dc45882f9117a02ac46a88c505ea28c446485c3037e23442748ba10f861f1c5718853187e2ef201bc02f05ea02ac46a88c500de391c472402f80a60144027803b1dce02ac46a88c500de239451888c90b8606fc468803706360ccc45e88b1054a125c041803911d200bc27485f10b0606446ba8c10807301b436488c100763c4a01bc06d01562354462806f11ca170c03880371ec623a201bc05300a2013c01d8ee7117a0a9405588d5118a28c446485c3007200bc5d085f10f9a160c5308191036a30440048037116101c603788e50156235446288b500a60144027803b1dce170c3a28a3911c21bfc0a888e911823e5c36688dc80db1fdc05588d5118a01bc4728a3111920cc403885c300da08740c8805300a2013c01d8ee7037e234445e8b81054a29fc37f8e4711d222c42748a5280df231405588d500e622d42e3806f1f1e2322037c0ab11aa231403988b50b8e014c028804f00763b9c038806d149e06fc4688073116a2dbc474805300a2013c7d188d9037e234405588d5118a171c24a805300a2013c01d8ee700e201b4355883d107629344f3806f032208741978b6080df2ab40298051009e00ec77382a5118a01c40378ad5057e0aec458807d06b20cbc2c58c4b079d2e0605588d5118a171c038806d00a2086c5fc81dc96df06fc46884e91ea606fc46884950156235446285c700a60144027803b1dce01c40368b6e949f0bd417d8ba691b322f43fbcb8111b101ce52780730fee23a256aca4d00a60144027803b1dce06fc70188d08fef06fc468802f0be21fdc464849515aa20f45268ba095ab014c028804f007637e477347f7918a02ac56788d480e7293c03987f711c1288e41e8aad18f901ce03980711e1e1c0c34f47f7837e23440298051009e00ec77383050b461aa441d8a450d8a3ed2111c3df08f900ee05588d5044606ac527803a84471fdc11188e515aa288c45a830911620bfc45e82f500de01b405b8f9280772b5417a80ab11aa00e401d82cb0b060df47878e6b0c71288e56a82f5118a02ac46a807100da06c42e3821c844702ac46a88c50b86288c4748ba10f862b8c11188d9015623544628a3111922b5417a8c39037e234444988b117d222f451188e9090a13a40548c0b166f1bcc578c38914d12b5605588d5118a06fc4688af11446170c4748ba10f86291456a8d830b1d2b5605588d5118a2bc451188e90b862e843e18ae31872088c24280a9005e17c42c181ab15aa01cc036805103b6100425888b117d22eea578c0ab11aa231462e88e51872231405588d5037e3df459b83df11923f0425b87f7064a1aac0d58af117312cde0df88d10a5a30e405588d50b022cdc7878e6b0d5e238468f88dc9f8323944648c39037e2344037806d1efa1aac25b883b064a02345718baf01d93efe1c58d609f7b0d647dbc07d05992cde05588d50b02161c78781b1166e23827d1c4d51f45293e0558a4f11a92e8601785f1118a02ac46a858117420f7c4644c39918a02ac46a81bf11a230e44728a31091223227dacbb511b93ea600481ab19213e6e2e08d8a9f2f17d40174f898a5613642a54f4783121652735c0ab11aa17c430d8e6a9e43002404f4f0f815623542f886251cd5) (ReplayFast.packedGroup 6 0x43d486383890b36435c2e587090d361af41d4847121ef0b340658923156a437a87ac59b0bae071c4d6818f138643860c88cf5133d37d64d38df513713f061538adc9beb2e3c4da440b8712166c870857d1f821014205842f086a37d41f183f30b5a16fc36390eba16643a62af83b90ac1439603e897b135a122c5aa4fc1a1c215f4367805f00ba0e948748fc10b7a37d418d804321d6149c29d86cb045e063c17486c70b86171468b90e5059643ce065894ea1cb0e2483890e52016121c03e86f310c21f1c876c46d12f53f0636790e100ba017c1d290e90712166c7e090ed0a761b2c36390b2a1e33fd4877c30f0595439e1f18fe921cd43b687490eb80ba002436584d10a3e044c02083e307de10ea874c57d00be1b2c2d681d507c6439e0c78043045d3f0636790e10afa166c2df85c10b520f8c210805d0012010408980431a2e017c36383a50d961344117853b0872063c25990d705d243941658fc0a1cb41c41d580f51f514386367805f00ba00241c4859b07d220a41f3804107e6044c1d290e121c7172436586c7146a13443858527217633f4379886110be31dc53a856f0dae424e8498978a1c31b3c02f805d105200241f4804102260e941c4859b21c23f3426850e189a2149c29d89bd214226b286fd0df21a731dc86950df90c21bca86ecc77133e15d45ad8931032e246286dcd670d5143664d989a516b626ea86bc3b3075e1a6a86ac5f91169434e2ba899ea1a3267c67a89aca19f1a9c4d64fc19f8226ba866c19719e9432e4d98b5b13493f064ca89ad12f63f0449750c98b36431e86289729bb70cac6ed50c599fa26ac85b8f0ca1870cac16550c18a5a267285fc52d132942f62968998a17726e44da89a7133a17cc2b790b995a62ed285bc861216b31dc2b7899e96832d044db50b3935e26f44d58b4121631a9c857c83b215b2914855cabd13292d064d989811682266a854c52d1335429e41d90a5948a3c32851c9bf1349428657f86f2a13f268c84ec8890de5426e2b98968a1331fe44fe8a4510861a9c79689b2a12f13a44ca50958a5a264a849c4e91325424616582d106520282847c9b9137626d478289a6a11b25e44be897f1e0a2602845c993132e3b4c4cd5089a10e23d42488976a10f122424688f8968313a45a0508588420f8a841c63f210301b4039507f847a1f9a83ec6d70cd641ee20987e6a0f3183412189eea0ef058403c80c2a0eb116c2b0840d167541ce4d784df131141c60208043070d41be07b87971a2d35ee3868d7aa0db16fc567506b83620c8c16950698932119a646c70d1919419e21084270ad141963018b00a0c70a54830c39d07ad417e15085b504352efe23e847500fa121c5df82bca0bb192c3268a169ff301147fa8ff8a0b7068c5fc4b0988ae2c2282cc49311dd415e2e08fc8a0ab008425680f6a0a7127c8225051839240d2827c1ad05a541362d78590a097214c5a6504985020762823c82907f941162d68f169d5b244c2d189988eab0ba42cc434f86be2714756834e81ff1d5407f504389aa380a820c35f19fd40fe0128212a07b0a54109503b81720bc281cc49911e540de4688594a06b16bc2ca50338b32193c3288006a063180c36b502f862e3fda816c1cf0b6a1652815c2770d3540a60ea8bc70b3210e48148ca302ce285c8108d470356176a814c43902d20a140035027853608ba812c39f00a60c3c1ce8a1705dd408e32a8653142d40863278651142d1d8e3b1872aa03f0c44653501d86b20b3280dc3111fed40662d18916a02f29d45205015827a0282809c04507c211d2808cb9512d9324664880a1007e06da807c24f054540362518f7d08f1402e0d582ce83870b3c166889703863fd2804cd1701e9401e0d98f6d0b11157668b80f301da1574259426592a224f44bd8875121d0676132823703394016197818501e1400e55c854e9163398c60888b109d213ac27381991605400613a82a29fff191466c4ffd86322b027fdc5b51db53fe604b82cc9fef073c17746918d221a1c12d4ff586f60de40224761813201120cec1c10ec206727f9c1c700313fc6125822e9fdf168c6c64fed8b6e3d8a7f5c1a50b0d376e0d182ca8683218442f880b0e720d042f14bad907a20ec53a8a451dfe2eb41c78df11bb633647af4bad9076291477f883d14ea37c4379853719b2276c5d68f5e9fd307540e385d89fcf0dc41b780449fcb0e5c1754b35966a1bc27f1c7a719493f8617a82cf1acd3f7e4cf85a1122d3f764d385a1123d3cde4cd84d5131d00be0178f369edb00bc7b64f73805e3dca7b7c02f1edd0006017800089f300bc27c4a81805e2a0271dc02f1c752b1e0178ac68dcb00bc3724d49805e3522003c02f000d00160178004993300bc64c4635805e18d264bc02f192d344e0178d1298ff00bc63f4b1d805e2c72554c02f1551297e0178a5e8a1300bc2844a19805e286250ac02f1429008e0178022804b00bc0124045805e0112310c02f0c413f6e1218f3e96eb2dd41604fd98b66193c2c94fd7904e26427eac0510b253f4e01785070a0601127e8c1371c313f3e12a81b89d2b00bc74a4fcd88722f227e5c02f193218e27e4c02f0362362c2c384291ed93f1e413849314b93dc60178f709f8b096412b82d29f87025c19282cc9f83305c42287f51076291441e8a750a5a123c2748b831a1e)) (q (ReplayFast.packedGroup 6 0x42ac4308c77153a44b43538cfd0ade26fa230c39d081642742db8ebd09a23d7489d80510b1a10ec2108460a13b3c1484e84d11eba0fcc2ed902f142e01e402c509d907e3af402c85bb213a22640654f0592b6255c4af895512ba14b4782509d85ea0c3c06591309ebb4274268467f88163d74386867f074a0a1413b869b07de442a84ed0e108f119fe7ae840b01be0e242cd839d0cfe149c29d800511c220cc42485f9213919fe2678f5d00060e74386840b0712166c7888ebd09a2438478c84870946009433f85d705420c5c4d686a71076291437890d10c7e064434d8213089e014233fc70d0cfe159459d83b5000a193c886467f8cfe113c03650f7861e225a7aec40b1eba0e9402f853f22393d76267840b01be0e242cd8f5d0a4e44fc24384710a7e10e421890d7226a172c2d887090d360ea487b513f8a4e44fc8a091438e1228d28a0c59b135a1bcc4308a9d0d4e270c45385cd1efe409c452513f8a4e166c2d885b3220244d637990d990c231dc54e86a721b13d7620591350b92172c2d887091d7a3d7451a913b09a144d620583890b3644d44d6913f08f2121c858513fa1c2134441f8ebd00b2025489351358816166c2d985b522023af426890e108f212ec18c88970196255c4af8923156a33d2899c479012a015a205c05d08154476267838900be016c142828104ee20fc26890e108f20fcc899911d094244d288ec83f09a2438423c83f30b3644fc25486b10d6e283c1ec83e520e216641678191223a42aa89fc3f3226944f619182cd059e0d640c88cfd2252214c63b8a9d0ae61a9c4d2513b89521adc89cc2ef226f01e405e51358b321742899c4cf00b6438423c83f304ee0a1402f913322164432899c4870712166c857869b21ae1ac41d682cd226616d485889aca267032c4ad895712c2257c48590d5124544c64ad895712be3b4c4ae50e386520b32857c3ef08421162715c00500152a360028e95109220cc782800a914316dc03944cf8d9e133a33eca8d0de6218454e86a921b1133e3638e2b224a20a406f90e302c6133c1f383f307ea228421d867d0b9216dc28f467d899e058c1d290e10b3619f428f858d0b7644c41778079167642ba898c2f521ea0c3c85d8b41019633f44a88c4112a9228600288a107d119f61d285b30b9a3d7488a843b0cfa157c893830f0385445650b865f21ae0bba871ce2b1052037c1c4859b09a205a41d2911507ce0fcc871511582d20e9429391250712166c898800500a6285c81283e7110a0bbc1f990f5222a449e2d99126a263149c29d89bd0de6218442f8a9d14ea1a9c4c089a5136626ec5a6899aa25f1c0c34d51158de6218463b8a9d0ef22694889c9b316f626da87ac3b32225438603b90f4968326f45a089baa15f01e405e90f501ed38ae140828507121b1c2cc90af21c238aa889c3b10ad138ae2cd9115224a166c1f383f3222638ac85f512d934e26d45bd89b8a25333f436c510980b6441e02f853ea1c342bc2e483e6a15f0a04142859904ee44941c4859b21c217442e983f307ea26b4883819104260bd41d983b10d5215a48575107871244244d6910719ea43a44de50e185020a142cc8277224a43848869128a257260c60b899ca2530f9c893c5cd21f944961f7842107d5438614082850b3243842e683e6a1c3166c4d6912304ee0a142eb83ef221a435c4de90e10595448e13b82851fea0eb4210869aa2432cec2b0511f8ef2260a06fc6cf01bd446e0d3825aa21710841f250df953a1aa20ddc861153a436a06fc0df0816001c13e8053037615f40c7440b82d2058c88584d083771b2c13e828100b606ec06f80090b3620fc88d840b07e6447c0c781910a4e0e2486f511f89a243d423c440ba236037c41f805b00120f94020811309a2102c0c885270712166c86f511da1a6218288dc28503a5444667e9111134d4466546909aa22f33f42b986d912ae0d7c49641bb8d9e06ea88ac5272227267c379886118ee15bc67e9111936a17cc4dc510f90c22a743bc41bb81be06ec2be840b22171b2c41f50fb8196436c4af41bb81be43ec1f983e910521d84020840b0086002408984d1000e0a141c4910b0b9e06ec557870b0a7d442e00381d30322442a884d109220d4436386869aa213149c884510b8a4e166c8839109951a15d2883c97921a2122c4d64a8d951a1fe287dc3e707c615f420d840b88161d860b4816309a1102e003805304fa063a06fc6cf0816037c1f983f507be0f6c365805d00be1d841d2502782462584485895721aa256a3b0c05f00ba002423c90f521f6440c813853b0ec243f2813c47922061d84813800321f9409e88385d28ec300240e3831705de409c0d087610179441e2e690fd0e1a3c42881d0f1013a069c02250fb97923f3421b84d0a1eb04bc08940df80ba1b3c02f83a5081643d42be83e121e243ec881853b0d96037c882c5c521e5037e06f85c121f9440e365805d00be0e9487d80092206037c7f4c5c5000643ca06fc5d91fd243fc18b82ef004a037c0738478a207170487e844f0e1a159459d83b5086e1a6a880c9c312e143fe2ec8fe9062e409e0c79027042543f60658958a1f7017c02e80090d9607540c78fcd045e00fc08984d121f310dc5e450f580ba1b3c02f83a5081600242cd83e50082010c20d84210226134436586c70a4e14ec21c8fcd045e) (ReplayFast.packedGroup 6 0x3fd489383a500ba197c86b82cca24f109c8935149914a1a42893d1271fea3dea89fc0df21b3109c1f250af8c7e436437846918196256c4ab896112be44dc2fc8b0088df037c87a84fb00be42bc213846f1fa6141426983e507ea1a442e785b7227e2abc87e513f84ee09f41d683b304b643f40d3889900ad1a4613e828500b60e742cd89bf0b66222c86b89ad133e0eb41dc8c6b0d22229c67b513b80be0e924dfd1112246210441e86a7137e15bc4fe88550dae44e6247899c908344444205123934a26ec7c289b6a1eb2c6406f50e98dfe28d285bc29f225d42d64bc8b4b13493fa640089fd14b2210c353846713013f0636b90b510a521065558a750dae44b206fc6cb01bd1d862d680728eab3dc41684461800a2102205c943060223ea0ddc6a719ea20ec4ab8943148a34ea06fc6cf0d8e1184205857d01be1d841ef83e1037616f43aa83a500be015c41f845b18363f0429f84a10e1643d435e4fc19eba1284882475580023fa20ddc40b0ec20f841ef84610afa037c1c4859b03761d541d2828104ee015c60d8fc10a4e2a3c66486f310be29d482086a70d52121c17a84790426023c012504192be26cc4dd89b7208224d27e0c40b0afa1d841f080df08c206ec3aa83a500ae306c1ef805f107e0e242cd8f5d09a2121c07c8fc10b5e45044b9475587c20f7c230857d0712166c1ce80010eaa42dc4b890b10a7601ca85bc39d0712166c2d791450a762e623aac57d07c200041ef83890b361d544b890b1216e121c4d786a7107a2a7453a892f143626a2858d10121611d562be83e100020e741ef84610712166c2d7914500b22e6485b848708e23f0407c84d100f610dc3aa4b99a20e440406586a715bb256c4ae86411f3d06ee205876107c20f7c230857d01be0e242cd85c10b522e641d2805715ba149c0dd8c1b9fea306a56ec461074a017c41f83891eba134423880f9074e2b725ccc40b0b821d841f083df08c215f406f83890b360e74874852700021bcc4308a9d12e21a9c35491010a762e640028305106100061878001059543a620585a90b821d841ef84610afa0e242cd913321fa42dc2438d9592e21a9c41e8a9d14ea24bc4b689af14372564153835f19ca27123b0c40b0afa36543b085bd0b5617142e190e91ea6149c1c4832705960eb45578487074e01f450d8962a22b1b6c274897d21d733fc4bf50e988c20e9402f883f09a24384842c3a71ea724bc0c98958869f0a9c1a74cc9a1b6441a3b0cd9508c20e94140828508160e242cd8f530a4e1d842cc81bb0b8e25c43798861153a1aa449d87791991228e17d893a837726b40dd86f28ec3037c2058d951ea611841d2805f05020a142be85990ec2228c1f983ef07ba3fd429f90f50595228e13b82810afa1764451802500ae02341d3476188c236541d2840b0afa0e242cd85bf22460b2c17a87609ea711841d2805f107e15f41c4859b09a203e487083a7227e45248744add92e2436c41e87a7125e2ffc4ac8add135d36561ce8461081615f406f90850b7a16ac2e285c303b6106c8758d951ea644126cac31b14420b2c76882cf075a038c6ca50eb8b5617140ed831b0b8615f426890e1059e44143858a35095e44e2842c39d08c2102c2be80df0712166c87585272276421488a914b0b8e25c485089bd0a7600142458884a2970e248598f538a762e640c98f52a22b166c2d79107228a14ec4de91150d4d451632d806ca22b20ec7cf8a450c7e451429d806ca10b166c205857d21d6037c89d839d0b7e17042d481db08c20e7487e853b210a445289dc5270712409418782cb0a7610e421883a9075a26f434d90a1168143ae230840b0afa0e242cd9133227e452c87584d101f243a687485c712e625c489d914d8ef2258a874c3890b36176485983f307de43a2875c3890b3620fc217841b07e643aa8a5d13f229316fc2e090fd0e1a4214643513f8b3616a42d685af0836134407c8fc117e244fc88ec48b12c53f065f8913f223a1a9c41e87a71cae3f048a3c95b0c8225728a2c0cb157a255220dc41b07c5450689d86a7227f257c4d989b7126a0a9c2fa834ea27720f43d3892f1f822562899d0f1061e106c16790e109a144767cf86a7220f257c868c1931269432652286f0a18f3fd41684bf192c2064c49b4a8d8bea25b250dcbd70de51d862938bf112e119fe4ad85f512b9133e39488f088c3017441f876088171b3c36384cf0816037c1c4867f08c20e947ac8281223a2a3450d84a10e16166435e833121ea0fbc2ea4a1b8a4e44442cd909f218e0fcc02b8a1b1cb5431e2cd85272222423c84f85db1cb644cc24384712279396e84786f310be29d44308c770cfa445c89482b7126a396c4964a8d8816118488383a488c3102c1ce84610a4e431c001853b1519431e23085270712166c864848707e611c489a831b21a216e486350d1a2221bcc4308c7721360644167913aa1931184293838922160c6c23c8a35075a44fc86485cf21a234d289fd1110712166c2db85b90de6218463b909b03220b2c89dc0cb226f2ad4491510b8b3644d484e9101114e3c142dd8f7f019511862058461000642dc1f984a30bb63af42689137205e174285bc40b1eba20fc21790e888c3102c1c4859b08c2427418d910b07e625cc67e90b72155442e7ae8479107e3af402c85cf21a301d47ba509d935a))) (q (q (ReplayFast.packedGroup 6 0x59c0af80f516820bd433e404f90520fd41f9859b09a22cec51880f5137a2d0485d82f51fd219f402790931da642f25ebc07d21c2134429389bd211a3c145eb8d3ca2db174c2cd9179001245b28bcc5d30b36225c19290f722df26f48c28b40a2db1664888889f03120b3c16889bd168242ec17a8f38a2c7134c8b389be83771b2c0dd51358a5a2502825c17d1db12ffe04e80951fea011488d805496df2ffc5b741d185da0bac00b81d1142d1a4619280f483771b1c0dd4231871624f20ddc0df0b3606ec29386910a7a08c41f983f507de16cc2e69135135a19f482582f5030a31aa89ac9ad22ce14f429d85270e1a3b6489a869b0c7e234437782eb10c2437e17a90dea26b0f1c14c8e1f942e0bb2118c1bb0d2214f48b3852701be166c1f283e7008608c48b185b5135a44d433e86a705ea121c49d82fb060223cc7bf8e1ea2c7149c2cd8d34a1f7194414c910c9a6b3b8433e8d3509463542770c95f134a26cc4dd894b0bf2222469d4d358cfa35447bf8d668cfb19f43548f6709f320f4143caab1d3108c629d853d09f2175c293859b1f22285c14b81cb05d60bd418e8d33135a0024354823110760a1c5228c1489f334d400284f900a20bca69ac6511dc11a460dd852701be166c2648d3507e616cc2e68691209626b489a90fb0d4e3dfc4de51598716251a825c9ad226a3544354469189921a448be8f7f062626f417682eb016e00644bd8b2f00fa3b465aa89ac8d23132476883db08f2229c8bd86909da345f44538ed1134a26cc4dd899b1302458c8254ed1914e267c67a8191061e3b42865c99b1206125c4c04d358b3634d42da90caa26b20f441d8aab148a26bc74c86f2a19744048b689709a6b166c1f384c90a4e175c69a90cb21e63dfc24391351ece3a644fe88430d4e257c1c5894aa19734c4857895f123a252c481838b05fa19f2857c6a71aa220f433e8aab1d323d9e4b0838b12993a66732838b230134d61f38d35090e11c425d8691062644fc1758189112d34d6264847922021a447bf80951a66328c69a4b5b81ee226474c41bb8b362d6c2138b1908e6459c1f291590b6645f47fa90c717560b340c888a7061e26b467a909503752d6e06f8f670e1a409c75e83e507ce45c42688411084203e48ba84870946166c86585b5054226b488686a7215e20f4555899f135e2d6c732838b12b5432e8a490cb0ff227f452289e70f4a210c42a88c30d4e257c48e894b12060bf411d514992c226ec4a6890505520e2c3538d5113d227ea865d0cb0d4e354441e883b14ea1e9c52289e71186460a813c3f307de157a7b3c59b22f245fc7b383f30b6617344d6902722923dfc45386a7107a2aac4ac89af143a39927b3d17f22f2166c75e83e509a2010451891890b6a26b47b384870d4e20f441d8aab148a26bc732899f16b6256c57989969ecf166c4d684d101f2010c23c8f5d00ee016c0ac805522021a9c117883d155629d43d3899f19ea06440c782051ece0d64838916f12c232944a6516f9cca3ecc8b751899d7a166c68b9189090e11c434884bb064a226459d80eca307399411d9181a306255a732d181128508ee154838b194a2774709823b06c639928c4c5d70b3644043488f7f230f46144af899b129614b41c59134a30b1a9c6a8883d10762aac52289e7230e46144b088c91299461e4ab88c9128546168c088c923072d6c4ad51819a9e15ba8bfd1790b3645c41f985cd07b611e48bd917da292032c813895ea2f729a48818095002d45e62cd83e70b6626f44d6916d8d4e20f455589af22da26a28bbc957226e15d28bac4d10ac205647ae5173922e2564013892ea2e33af41f284d10082108451882f305da08142eb8ca30b1a075c00c843b022200128b7cca512b545b65ad899ea2d7065c49b5169800a044a8b3c4fb1631459602e883ea2c731dc54e8b5b0d4e26ca027c9b312fa013c4cb5161935619044d4515f864e0b32889c53b087542d62de85c907c909f613e827704b53fa67f490b512f226044bf8b8f12f942d67f490b5102e444a8aecc77153a15d4354915b92860bec49651598b8217341f2508b8a5a422a8abc937129a1d5c48240df8d9e037a8aac81712f544ee0b28a16a20b251c2fa894881bf1b2c06f50c994f21a9a19fc5010089037e19f84c901bd42c68a88779220d41ae4998c5112612b764a781931249149619282ca88df432442643a78ef225ea19fc46f0afa037c19f84fb07be11cc2928add074e441256ec4fb07be0e242cd8add20d5421602e913aa0d742c44b84b9986220b3a56ec4fb08e615f41c4859b0b5e2e641d380cb15ba43ea5ccc5af09f60f7c2be84270712166c0008b988a4b037c19f847308de13ec2be85c10b520e9c87e43b3815e23c21d8cff520d50cfe237857d01be2c6c19f83ef0b5a171c2df86c7084e421409e852507623d4c7fa82ca87630ec41d98566a2a7122c8a8c9510326249a8a7c9bd135a2d2c4bd514b8926122c47a513f86260b3a237c6cb08dd449e2968c28a1eb212c419885d001622ac4ec502b9fea0b327e0c285205511be06f90f51fa6141423984fb084e134c2cd846f227e173c2db8fc1064e3fd444c90d785a6069c41a4fc18196256c4ab89610bf23f02237c0df21ea141427d84d30b3626fc87a913f07de037c213859b0a0a13ec23784730b6617344d690272292) (ReplayFast.packedGroup 6 0xf541eb89bd168241c43538325107629145718d3d099d15762cd870f00b6010c15184d102b20f541eb9071064a34c45a086a7107a20ec53a87a7148a279c46189bd0e1e016c02182a3082203e40ac83d507ae0d6483882f504770c948a49115047511be2cd853d1eae445c268848701f2058425c855d12be26cc4dd89b7220e252c320832507160b2c237835919fd1576353883d10761e9c522855d221f443c72b8193228d1576192855d059601f41ac8b5512a2329449e51178a7a445c26851418b360fcc1f785ad1eae44f64de8b410d4e439e41d9161148a2e0c4ca4c4180b615f462085c721ce015405d8f909883016c2be8c4107c6439c0208055191e044405d807b14d2029a620c57d07e60fbc1ee8f5721e245445f891070196248c4ad890b12aa257418285f5188144963ff895ca24743c4879512197062552887c94f0326443a88bc1590ac9443e4ee8920a217026423c50f581324032857c017003221ca853c52d12a9427e18882caa13b34ec4a4423b92aa08ec4a04dd99bb21f9a81fc317000a072c0df8295016e40fa7abc53d1ead42665f488fca11f25dc4958b5911f142368a58981091a240a685c1311a15422e0898041025a0f8c1f983ef0ac13fce52689af12f616944ca47638ec6254269bc13b1a6d3c166d088ce8ec70d7c493404f8d8e013a0cdc76303353b865aa81291695227e154894a83a701b40e9889e89af135c35444cf899e24e272dc075002d37d615489449aeb2e3c4cb404f8d96013a69fc2fb060e23ba69cc95713ba250a69acd3f12b12f5e0d0821295a7260c49b8b59120926fe0d0818e9083016c32e44f992ba30fc49944c982220152143c6031389092e504889c83774444125404f8376037c2cd804f22c6132423191110b3612f4143854309f20fcc2dd8479099626fc293908f22c21bbc430885f10c631dc53a8841179615bc36c88d312ae268c095836120f926fe2dd83db07de0fd41f991110b3645d48138561107e060c1e583c5079a061402f80450cfa027c8b089ad00120774109819122ba203443085e10de245644ad467d835a0b2a27cc54308c644442cd84bd07ca108433e848708e226fc27c895f134a26dc4a5856f0716426227cc4112222166c353883d155629d44618df509f21b5c36c9117025608fc3f349bf9f4e174233ec5d11d7a44442cd91750a4e14f429d908f228a07342cc863f1f4e3b84377867d10c2217c63b8a751d32399436c909f06020d6472d8bab11e50a1e264828707e616ec23c859b213a3c141c5894509973e4459080751fe50a1e26485d10996149c4df8487050e329c18e84ba850f423c2cd8ee1050e1a9a4dfc527211e166c2e88f0522163e9c69e8ad31d310a1e41e8287151d132e2cd85d11d7a13248b884cb090e11c425d8f05137e34d43538bd69a6b444441e883b14ea291469e852d133a33de4e2892a937f166c19484f9059e269c67b89ba89f3166c89e44cb89a211e47ae807700ba016c02a865b03921662264c3e70b760fa402088292222166c26484cb0a4e42348b086ef10c231dc54e856f0ef22692265c5bb0a3e0fcc41491252222166c813856108761344890817d07960f148b480f9146201dc0df82cd16de26b42658acd134d132e26584cd891625ea265c6a709f24502264c59b0992149c4de8b411356429c35344c98b36134484e90bb16823c14518838b1f2224f46ba8940849726f45a089bf0d4e20f4555912d0ade424a027c1bb01be013c2ed83ef07e6174c2cd824b0992459c78c84cd0b32132c8ba85271a6a0bcc175807501c234ca266c5d30bb6166c26685270a7a14ec8a281d71a6913361f783f322ea409c2b0883f03060f2c02f8185013e002403a82ed03b11326857824b8bb6013c1ed83ef07e6174c12591671e32027404a80450992163426591750a76196c13f8057034e063a265c437107d13261f783f3113e45bc0d384cd204e15841e583c50595092e02785db07e6174c2cd824b099211e47bf80951a722f242c6843905e60bac32d8017058a351a125c04f0bb60fcc2e9859b221e134c2398fd30996448c87a863f0b1a092c44b82f5211637f2125c1a7031e092c16850f5a246166487a889900f60bd41739164a1eb448c87a8bc9034e3f848b2c67d2117422c85e510f8b3611e47bf809d012a34e45e4858d05e628c405e916509a12f265e4889e9a73229c8c34bd7a1523b82027c3e900822c642cd8bd70c7e013c857910722a245ec293910f0ddd013e5eb863f10522c642ed91110b36013c69c8527211e4234377886110be2a7453a91290ef2257c1a089b29a730fbc1f9902709a2158489083cb001201dc0e1404f8ba62f5c2c683e91632013c21c8d390cb5013e02088290bb6174c2cd84d1146226f45a082f3230a013c004807722f12f5e1f480411632174c2cd859917ae42bc8bd85270a7a14ec03681d7220e359c33e517b9052176c1f783f30ba6166c81384d10ac228c41e5818505da441c8a8848b230942be0658f0497af0fa402185d30bb616647c0882916320fbc1f9859b17ae45b48b78077011a1344293853d0a7642348a281d71dc2122c857516f913e074c890853d0a76001a8b6c2cf05a20efc1de856897af176c2e9859b22da2f5c03a808d14d245ba5ebc59907d201044148b1907ea0fcc2cd889f014207545eb804f0a4e)) (q (ReplayFast.packedGroup 6 0x396c7ba452187ce000428fc4a11d450f9e28f800107ea0f9c2db85cf0b923d4a28fc00107ea0f9c2db85cf0b920fa458c80df0b36147c20880430a421b2c88889af22c2169489486d70402424c09583610ade1fe452289dd0de222ec6e145a590a6213463b8a451cca27744ac4521864e20a45428a71040e3e0489982cb0a4e0d6436590bb135644a4852884c8a3f00041fa83e707e63a8a282c193125d11be22d805d08623d72234c207017911862578ea287eb375400043cb809e25ea088c9b909d22662027d097135d000602780010222141458d85ad0b3626b428284d322a904460278111000216b458d84fb08e616bc213857d079504460008427009e15f408885bf0b822c6c23984fb0797431c8794111935a000421384d3009e166c1e58b1b0bb211cc27d91010d4e20f41d88a75135e044436d43cb884e134c2be859b07be171c1e58ff5218e01f41fa852522950fd6353883d149a11a44bd43cb902e4542088c92506be253a04fc0b9142d0006363804f0b361b2c00085bf0b52170404f8111079644044b888c90d4d0f2e4b883cb045e436c41e8a9d14ea25644d789a9128a24bc1c58a1a879708ec6a886a71076279c4ac894511fa08460578dd68223013c00085bf0b52166c108804f000216a44d6859b009e00042df85c1013e0f8c210811101be1c3464385270a76070c14c910d0c7e37f417a8ecb1aa1027e02780010b8216fc365857d01be027c1f091230b7e25c42cd85bf0b5217042be83e121e21c341e5848704760c640c285690d260f5a1e5d1731b29038617580e105e508ee24988f2845f128c7bf409f809e00042d485bf0b36027c108d101219e3fcc41e4205936a265c2d2897c813f013c00085bf07c6108420d81110afa037c2cd809f20e21c3464385270a7625c438681c3053244341e8863f1dbd070e0038460813f027c87084d10a760c3c70f8299221a23446a38e5b05e1027e89f84b922d9000608886cb009e037c000809e825b17d4336409f825a15f42cd81c307c208142d7916112e224ec2378487220211e4108809f0a4e37f417d892e813f08441fa8f5d107e10bc02f8561030606141e583cd013e0094109800903b908467fa8520840b04b42cd85d9040a0f841174205825a17641f0857d0b3608444af89b3137626dc4a581930c8217d449a8c2f1836081421e884b0a76001c41f8a191a8e45ba108c54307c2118c25e82111fea081429384cb10c2437c165421199922fc47ab9029107a210c3208a7517963c047f1420587c2306c50c8ff51eba0fd483a842f0ac20f2c16541c3825a166c1f18421038616bc102897108de121c4b6914b065e061463585610422149c1e784cb06b2218442f8a9d14ea25cc3bc90ea838704b41f18411083615f42cd89710386440456e86a7107a20ec53a87a7148a279c46184cb0a4e134407c90e105a20b3c7f083590475070e2a1812d0b3612f40e185270996218442f8863153a29d45e5877912da231c4c18fe312fd132e69e912512b5070e2be812d07c6108420d84d121c2422c0048add22da070c19284b887eb157c62a8f5c825b16b42e389ad07ba15f47a98ff5025a1494060412d87be16b42e3859b227a3d4c1fa83f3025a0614348412da2c2166c84686a7107629144ac89dd1289039e2938c2080030444365804f0afa037c2cd812d179216bc28f83e1062e00047c884cb08f2376438784bb01ca02dc073906321fe42ba6ecc487097a26b4353883d14ea25cc4978959138a0d7c6ec860b0c0226c27c8c0df1f222f226ecc48708c6150c25186a7107a29d455688c312e624bc36d86d9082e25646ec8307120217d447f4edf85ea37f228fd1610a3e166c20d83e3008210847c88a3109a2149c3778861153a3b7c88991010d4e2d0276fc317207e285c76f90ae9793013c06f857d022204b45e4502992ba064c4994fe38bea33fc62886410cda19ac095841320fd3d5e4ad819312613c3e03c801698833c3c4994bc98bb22b741878a6922660b3c8148e5a825b0444365804f0afa166c1ef85ad0b8e0f7428f90f122a22fc488390b11076205c52284e922c21bbc293812d086b032c4aa412d87de0fcc06f8435204e13442b0843b211604b41e583c5079a001403c804505e209ec12d443587de0fcc41f805f086a409c2b08183030a0f2c1e283cd008a096c1198009031a02f417848c9907629142aed0bf1a69044602781110b52133e2df896a840325844aa84e912a10446365805d107e081c02780df0b3608041f083df08b604442d78f9112e2133c7ab910108dd133e1ef848708df458449d86a7107629144ee894e840f059c26741118d96037c027820107be0f842be811107be17641f0857d0b36081c117d10112e21a9c41d8a4513ce253c0658d3d1fea2eac6a888c92269081e02e83df07c2116c7ab8a19199220ec522910e822300042ec805d00b6196c41f859b220e2f2408880bb09a20bb4293853d05ea37f406591468403017441f805b0afa166c620846f0b5e171c1f18043084208bc1008205a2c242cc4de8b410d4e24ec41d838b148a4482100c59b0a7a05f47ab84d1090e03e4088816100aa063c25c82050402081c07683cf00fa0d644b886a712762d5441e8fe312a1133e0b084d088df310402e883f00b615f42cd914107c6010c21082a308de1c3c2ae852702be) (ReplayFast.packedGroup 6 0x41f23f1c6cb22c113d64d5883b148a1b2c78643a7899e09ac2e889ad0b3613d435383a7092613ec8c388fc89eb133c13585d3064617444d689af1356180c1f7859b107a20ec53a8a4515c61b5c36c86ef0de60d64095864309ea23f43f18f9100020f6c33e863c8fc7124c4bd914704d2054c8bc8e0089eb0c8c8528185095a00844bd8c5501e90fbe4d789ab0a86077c2cd84bd0a4e13d435383a7090e124c27d88fd030a15841f78f9089eb14e430188d7107a210c41d8a751796291436b86d9025640f43218cd90f021f8c862846309ea00cc70450c591ae14e43018843179620ec522883d14ea1b5c36c903d0c8633643de8a4d12f6451c8628fad88823eb281ec12b0cda19ac378823d1dfa104c57341c5838a40f25c5c2fb171508a6114818ea31f13b436b518d9356267c4d7897b132a013c8c5c49513b104de09a81370599462638186eb07b205fc5545187894e3dfa8c2cfc5000138860b48e20a30718b41bf86eaa3030024050517f864606b4109517b87120e2c8bd894aa2fb2554153892a8aa701ac0338552a2f7297c18b8220a2f3183c580823f0db145668b89158a2ef0a84191870d1fea0f428b9c4ed0c1a1b5a1bac3750cf945c630783610db145be36b89c5040145b63868a64a2d7255461f892aa2d30cbc0c283d8a2cf2214274885084d709ac2e6896aa2cb06b412d426b84d626b25e7c03513da1f044ed8443179d446e1cc839b1d29089e113911aa2c7001c4194ecf800a3b3a8aec4530859456675f8dc2a2ab33642a891498f7a110a2ebcf05118e1254467426b8d96175a0f6c26d0de2098413581eca28f25ec2789154882f105c2b7514189fa10b2500c367140144f622181490aa13e4624f8f90972309245c845d78bae26a2862c5390916276c4f68c6d89e63c9c36d45d7a18a133c2eb859b122e267c636859b107a1aa418488fd074e2eac89e90dc98db31b436389aea27b3fd42148000a2671c34892c1851611448e1b986eaa18b1b1c86250d58e021baa862c9af099e4312869c4fb1e2143164d48917125e43544cf508b832e3e3281cc80b14193f860548a68899f133c4d6434190be0d047f044cfa1a6133a766d03912c5133e36386cf099e1b2c7a9859b211617648628ecd0d4d43168b0883b148a41fc59d815712b20e344d590c5135d4486386830f08aa1a4c2278ff5204a0f4288cd02505d9445e18488fea00f010c803511388aa0112887c09508f944064ae89dd129143fe83a885ea1d7203c43150df89e613c45b950dd894e272a869c5c712d52b1e0d88ac70b113b3676690d2a1af02dc00b4ecd9d9a0e9a869c487137a272c45350c5a18a17d44d450c5907a29d44218bcb1e021b5c33584130a8a277c22050bb8af618747b650b587162512451c8a3124942ce49382fb1279387e02a8057061e387a7f9c09d1fe542c6182830911d9429627d822ea13724ec17f890ca12f242c17f8938a11715e4000507fa2c21bc283ac80b0bc140fe4b184e912cd0e861d183a1000d404657586f09fe73f4c23e4fe3925e0c1448b4fe194ea33fa7d8c3251ff13a560028e94867f13f419f4d478732351a7c8c4fb08e93b7e23a847d013612ea529c04314a53b2e2b789689d33156c1ea43eb8b5616dc1f54e1592c612544b34dd9864e0b2a6cac94109d224f206fc0df132d351e14c83d4999312344794cb985fe24f25c6c93d171a23d2643c927032e243a62ac0a904d130be21884390d35306e499899912fe04444a48e6312012ffe4cf8bc98bf226a259dd1610ddd2b7600b801905ea0bec178886c94db17e44b44a1b8872166244cc225031d1e9615289491e36242235bd161184d1a468b5891e8a43385441e4469854a31321fac2a510590fce32089b887cf1c3464343e58a5a259a088c11112fd0006367800082270db45d540df89d225f2000c6c707ea000406f859b07ce14841f985b70b6216e475e83e50082010c213811320e211a435884a90d6e0f441e982a300b6061a234c4790d9611a444c8333011e444406586910f4a258244cd1111dba1344293869088d30c6c17682eb03aa396a089c5b71d7a0f940208427008616c42dc859b08d211c435886b7059e22640c88f8114e21b2c88881130a4e44642658a1b1ecd044e2688b3b02260f5c02d82a29437218442f8c7714ea426c0c88cb9059511a623c86cb222202547bf832708d22a144b987a50996218442f8c7714ea44a47d8909a8f4b149c85e84d11eba2cec07c805b05460f3c1ac86d910a6213463b8a450f4a399474c86f1194a19044ad43f38a4200041f383f507e6172c87e85c90b361c2419386bd08e20b34167835903221b2c4d790d310a640444cf43f38a420fd41f9859b0d9625cc85f90c487e7148400085cf21fa0f9c1ed80010b9e0fd41938ff511320fcc23990d71fa50fce1f383db1fea000419383f30a42037c23c8f7f013a01141658249049e0f3c5ff81868a4300041f383f50b36459c25085210b6e16c42dc8ebd07ca108436591752222149c28f80030d23132c4308c7722ee15bc0c9892c83af075c175452180020f9c25083f522ce166c29085c90b9642d438384210abe15a429386cb0d7a0bd41938003078e443431f897321ba218437c8e99100629844ac838b14d9148600083e709420fd429085d50e160cc435e45218002173c2908f528b4b)))) (q (q (q (ReplayFast.packedGroup 6 0x48be4b3896f176a25b2916c92d054a250a81bc5950b1e0a0c32d41d3a06e074a915c64112f948a618f8ca6a44f1654468858ea44b10dc2c7522380321652910cfe707a5417682e8d130bdd487e4308ae51ea148763ce863493ff27fc379521b854a249290cc13507b1485e90a8581083e011290ac58704ae1602909c1b305a122a619a879689f322a427c46b78d6e1b5a908c8db13dd483e46989eea41b10ac31c520b85f230422e5c3310e12172c35d429783ba086a0e5c2970396086a904c5f91261481e36d86d9198217e484952058106036a901c40107fe108422e4ff39fe626ba900c31f1cf5029e09e80a6a3ff250c4a385f3129136ee6dd86da879725ec4ca8489133e26ac4d783cb0c0611ac5618bda91630a947a887d1155a22c24f8c4e90a5a1bcc4f8846a9c8f0ccc72351fd8c4e32b28fdc041007e18e28fcc03f036628528dcd1e910bd17162e291b89ee73dc47b982cd0366025c02251e7a3ce1b6a8fbc2a50e7147d6275817182e215328f9c4b12357173c8d547258d461b3c39289ac9b1f0aa46c751f1949a1fa28f7c5c71f911c96392852712b21b1c4d791ef23e226ac36589a9167645841a051f18e12465451c51ef92b225146d78d34a3db0fb42c051eb90c22b945cf51e9949a29d45f991a6a3cf214c8f2c7c70fd132de1988cb6a3c726a45da89aa968f0ccc2588b46a3c32ba469d51df884a11728eec29b035e23628edc80f0e614766256817b0ac5475e1ee8044a3ab12b422b82029597114c56547338c8a1cca1a0c5f506813d7e6f88f5e91cb0a9447251d38a86048a7e1c37b1f8529ee1bb8a7aa36f173c25891b69daf368476b4bcf9b422f3a458c2f9116138b67808e2ca11f422484741d1861e07424fbc48b13ed45d627d9174a0df391c8374e1f80b2387a832c59d20c92d8626a8b6099c71c34671517f853645fa85bc62d216d418e18b90629f9710ac7e551838e06460a625c39d189547461878b06a39f11cc58d402f84b200ba46cc32f11b1473604284eb1e5537468448901217a374284cd0991289472e0d78582a3931a7c3c184588e4b1b1c3924c81a38a06c410e8219052a0772392c46f0e4a32048e0c70b14dd32064d7846f0e4a4704193897b0d9645844ca86bf090e13a464051c78362427a695d0891a5547160d58f6e987314b461c51c188de28a43924e77884e1602392c9af0e4a39dc8e091c3806e25aa8e0c92f12b211bc73b8a390e1625ec1e588fd187e46f65618f5a9cef46f44d7895908de36cc5b7897b125e251473b88fc91cb020c17c88e4a37b2dbc8de8958a37f27744a051bd932a25148ddcd7915e546e60d8832b1edd2d6624687c716b146de19a86c090571ddc41551b38356284a6c1c3351c8d1c963928d83236625aa6d9c70b095e36ca8dac2a91cef0d7c17c8e76a3671c2c23784ab0d8246c619383311ea546be18a86ba9b071c945c0896a8e4b26546c18959135626bc4bd899f1fe6180c429884d15ca2914392892f054e4632392c7250ab946b612a80449b0746b46c1833121f9360e4ca846f0e121b0424391ad12b226bc1e5892f21fa42fc15382a10fb61a0c42f8d82a35b11bc514412f80ee04bc05051ab866a1afa8d3ca030599468621584230d3d465e42780ec88df1b1c237503996320fea75ec97d173e265a237c46f1baa098a237d1972356098c2379039132911be27d84a12342469c75e8001085211bc8ba5039935e267c8cb89ab0d9626a48b0903910be2ed28d5d1ab125e465c4ac8263235a267c2e28192a35b26bc4ac919704c6166c8d489ab0c0627144298c771bba245a8d5c2631baa098c8d48263232e26ac36589a9235646742ea51ab935e17d44bd899517b621345228bb4a353173c4b54725932a42ac5cf83890e49469e7c880010d9618ca36ec84d0db90a0614081dc9083017442051a5948a34e28d1c42b0c79468627d84a108e938ae0038e2aa33f396c44b519d89563a8a8b1c00522c51e4e4d189a11326424c3c98bb496b7026c19684a916b5466e0c4801883a340940e84fb3955629d47d9519990a61b62118c23112a1465e13191958b9225aa8c9c24f04aa0f52602c48b1809464622a8ff485ef0bdc49a518d89d22b528c2c631035216228bcc2a91275451e0d88b98a1bb06b484f45ed8bda063a563c323158d431645f8f3ea0fb05740b280f49cff00140038e7f106540f619181a305a540ae191902a9fe726ac4cf83cb20613f1614d83ce9e1b0aa44164e098916260a660c0df136931565b787da8fc7060c2b245d3865e0f5a2e8c03f1fe513d603e8f2a899f126c24c897684c71b1c13143a7a17e3c32135cfc51fa5098e267899f074e09ac4d6859b1356098c27a86a70a8b123c4ca44f5907a20ec4d78a75148a2b8c3018995125e42fc37786f30dae343c541848f0c8613b45a48e0084c70e9c13584cf135a17442e9859b0646098c35389bd1982461c04d90dd230a3f4a131c4cf04d6166c2e889ad074e26ac41e883b14ea29144d784f504c61b2c59d44f58c06463436b84d3230d0fbe4ce849b1209098e4d7899511fa180c298849b0d4e276441e88430a8a13b42778a75179619d433586d904c608f470043a7899e267c2a1826b099e26b42e885d30b3612f446b89ab135e180c1f783a7125e13d43bc87e30dde217c4318a7517961b5c36c8a830256) (ReplayFast.packedGroup 6 0x5fc69440dda2fe011203cc0e503ba173c2cd80e321ca037407180e503ba173c13185cd0b8e166c03c80a9065e34a48e8816d030a1c7e38f8983137a25e44c08c8112fd038e03c80e281bb01e406e80e3813611ec8c384272055037607281dd0b9e098c2e685c70b3601e4054832f0042038c635816d030a03744de8b071aae1c7c4c08b8512e91c7e4de8d571da2263c79b85290e3e21ba768c6a710762b8c41e8a4d10de1fa44c843fb97da09a2071c1dd01ca01e4197802102f234a404b807d02ca038c0b385cf0b8e0fec7684ff3a5de11aa768c59b12f626f47684d57933626644ce8993190323a44ec43fb88a20fec58c856096d3068c1be909083bb039403c832f0042077405c817919022da446e41dd80f24bac1978021011a4ba2072c079065e00842dd905b1cb64baa071cff51f8a011203cc32f004207742dd905b18ba008419781dd0b7620a407180e5094e12b42588a1700f23fd46ab8d2d05a5355e7fa85bb1052285c1d88b0707d20f641fe844d0e1d01e60ee85bb004201e46694829839a0a5410d407981c607741d885bb065e008482d80e5094e12b42588429084e005c05a80b700f22c1c16688290b76121c1ac836d1fe6086c0e683a507ae1c3c8108d569fe702a415082951fe6285c92284d087630ec41ee8a269fe73fcc86789a713723dac4dd50cf91d23abc4298ae5219e4bcc4ec898f10de266a979c98d10de2662867c98710de264a21dc40708753fce41e883b14ea2b8c757899d10de2642757c8e90db50ba67f990ce83bb008419780e325e2129c25684b10152077417482d306b20df475752f1a28e171c6404eaf938225ec4ca89ad0ef220f441d8a7515c63abc01d42e9815212c425684a703ba06c497841dd81ca0cbc01082a10b9a235446c818905d23fd40d180170362129c07184ad096202a41978021016e4bc42e6845303b94bc64e0897b132a26b43bc883b15c62e7a0eec1a303620ff42148b0725e20a8434c821b05060772978c9c1037725ec4ca89ad0376205c36592ef91d213544c842e9a5da086c1e782e903b94bb602f805b052a086c02983cea5d70cbc0108d2908020ffc0bf8421209f3fd48278044a5d3005c06181a3038e086205ac0b502f2162a973caab1f1a29d45ca82b185621f6a972c5ad0b014b8e21984390acd4b861938d529fa3027419684a91fa203da96fc5810f061a7c1f68dc6a5bb254c4e28928a5b724e44e28920a5b31c0478852d79f3a25b296ac3010d554b4e16c882ca5a30ca48f752cf8b5e49ba409c81310c14b369229036911317cc44487fea5970aa474052c984a609641ea52c78366160a962c83d05814b0e2d78d8aa583208c33a4849800a001c4244dc58c12371295fc4f108cd4af6245897ca5773b8c41e45d382f2174a950d2a10d59133e26788f5092a23e2956c95d12ae258410089d8a1bf37c486f8f5ea50706340ec4f8791b206240ee4f4192f626ac4de89af132a4aec7a089a9137a25ac7c38853153a1aac4a282f505fe0c0448b92ad11f93d0694186611e814aee274866113823fa295cc94905f624ca95ac2fb25694ade124822ca56b0a945ba52b3868a179a52acd7d14aa2e6a2fbc1cf20990a362fb828d0cd906760ce834ca51b168c4864d19939e26dc94689a2939f34644e7891ca55f25bc9578970a563254424a8954a55f16744b452ad804232027f9c83d14ea3fca7a0c83d14ea26544d589af1f0e26a2297c52f1e81411e43b9046a55716dc4a752a989d220f441d8845153a293457187f5193e11ac134854d028e031c44152a780fa2d52952c48912a92bee57d82dca5470aa45ba52a18b36164a94fc997132624ac78d8912a53b11ac4bb529b853e1a5a074c3d501d20f4294ccb7107a94a5e7ef86a8a52b11342005293889a1a62186c4a706194a4631a906c83970c7401081caa51f22dc77d88b2a51b168448d528b923e180c48d4feb920a24dc4a68307176d36fe2e38fea9a7f34fc6df88eca51316b490a4245865e0912943c1ab0b114a162d689aea5071aac940c92f05f6251293fc16f1d211ece2dd87b2a4fb24cc2ce892ca4f7008c1fe5279877e0f146354e258366389293bc4d31dbd3b1666c8ec48ccf128c333429d853a06b410e4be1887a2f8293acd1701d906a60d48582a4e7026c1695271853a087412b8698a4273fd4909526f86523f22936c9a7126e22d448f483fa44a20fc2c091fb242d49ae4dc859d134d096e14d83cf03f2096a934c9b9136a3e644d34cf799ee25522abc1790aad499e4d989a50bf226ea932c5a11219498e0e6904ca4c312941ff525f80de0bca454c4a91151497600280149f0b167c7c2525b876624e24e5c08f08f509ae2548f7f01360cb413584a9065a272c00086be945b25ac2e18a2ca4b312944b552578caa1eca1f1ca131bda06d402183e2a4ab1bf435c43eb8e4a0fac0004c919922225a929c95112723d4447852518be21604888524f865a224a926c7091471492e4798083124949265918006985730ac3775247a44e491621c858e87d710a41f5427584f209d42c8524384f609fc2c8522ba45625fa920cf8d12d948fe2b78e349be737cc4b7523d9e8e160a91dc9830912267291cca45245d48de1998892a46b19042f050eb850a196a2f0c5e121d61bc2919c6531b9d48c637f8a7ea24f265c4da8cc1224d)) (q (ReplayFast.packedGroup 6 0x1ca741c0730b3639d600281d29c7b1aac0e8c6a700e6166c17a8007000a005450b805103a220c482f8219001638f477382fb1fee21b20e8c007000a37e417f8ee703a221b2715c007000a00540e188ab08ae16cc2004ddb893e143c7494d5785b21f6a0a5c007000a16740a58e2a969b150c00280070f724974028888522ce12544ec8e2b169a1bcc68383911aae10fc17a82ff00e6417c4184d57907a2a7453a8c9f17b641e436d4b4d892a001c002886110be2a7453a86a7169a052c42443fb87f60b026a7c421084e159266bc50d19ad34e61938a7114d2075458c4cb79b9e32b67cb859499231c2c2558cb694f329e43544c818b421ab45048f8c86eb0c8c1ba4ba79d0646625d0c60711f52e163678d6296d314b45d04b419fee059481085929633225c03a8c90962b29c45428adb83aa467a551cd951299272e367829691d3353c4a64851930e26442fc898a909716c4514427584ea2c521bbc37706ad1e6626c84c08e3f262429589948d0319f40224607815e124443746058952272a241c6050c0d11fe2509254881b06cc02243cd8c4a41b21dcc19105850ba63848aa282e3136c0b8429791d226444ce84d5130507762dc86ba837f0f6c23f41b98b72274a0b1ce351a7102d6912840c814b47748eb40198042100424384a7095a0294010832f105201e405a80e500a205e400c829b11b209541ec401980f202d40dc88d907520084197882901ca01441cd816502f203b405291b70376006403e816302d20e24022858f0c7e411c1fe842916321bac2688d571ac62e9c52681dd1fe64ab449389751cea260a072c21b04320a6c0dc40b5a3ba00841978829037e3f5402a80b501c906fe8ee8fa1004202948db81bb065e20a487581bf0d8a0e6c05f911b11c22a1c71584e90fd214b4393401980a202d400c41bf80420cbc41483a502f205940768055011603960728044814b06ec010832f105201e41db83b904362364028907d02ca12c425684a701da1c3c05281b9037e096e0228a811959029601f81af014a3e4c1fe41dd93023cdc23541bb80420cbc41480790542417c46c805102f206ec01f8257049209540d7825b07b241f40b284a701da02947c983fd0d02350a0ddc02100f20a84197905f11b207240dd8045037f466c05ac32f011602d20ddc04308a606e4072c3dd07f901e6197802100f22b6c0dd85bb1052416c0ee804501ca0a8482f81bf00a205e4076808d052d06fe2298cd30c9e10a434c40e5837616ec2c783cd06da0d6401081bb0b760cbc41482e9011a02d4002848303220ec407284ad096206fc25380792036121c31f865322222d04893926922521e4c4268f99148a44021e6c32f05d2023416642e9837e2b6c0ee804503760cbc01085bb20b620a407284ad09620f342dd83dd00b20ba21e6c1bf15b6077402281bb065e00842dd905b1052039425684b1144e334c174c85100aa006442e884b1066002c7ea821b1cfe167431f82890f3107760dd85bb079906ee0dd81bf95b6039425381bf011a07720dfc32f160d06ee07284b1094e12b42438079065e00840df807d25e2162c0b6871f03760a8446a82e9059906ee010832f037e01f497880e50962270425684a703751c7e2cd85cd04c6355c38f86a7108a1fd45b48af99306264426a8af896d323a42a6852913111c7e6ab89b71302263c4dd89a50c063cdc2948ec30b2d0ba60df807d090607dc03c832f0b162b6c827802125e2039425384b1095a121c1d583c514d207141418ce113820ba2241c079065e162c16983c111b106fe03c832f004206fc0b680ed011a120c0d885c7238a006410c448380f2008419781bf02da03b404680e5094e12b41e5832f0542173464088d4853b3fcc4bd41bfa5a203945b480eb011a2b6c38f81bf00be129c25684b1090e0cbc0108483053a086c0e288d903120b1c14b870f17492da656d871f037e017c07284a7095a12c42438079065e0084978858b09060a740e28a6907560b3256dc079065e025c0bf858a8e3f0cbc8f7807900420cbc0bc80ed00b6039425384ad0962121c241829d11b20714163839f0aad0a7615083ca838b0cbc0108f87043506fe07284a7095a12c42438079065e00840e2808d000a4bc48278295037e0a74241c5cd04c6120a14ec21b11a20a74229869908520ff214ec483135a1b2c7a041c580420cbc0e28834852f0cbc150801911a9039603c832f004203cc58680e5048a01f404d816d16d20a5c56d871f0e4a098c14e4adb80f2008419780f3013616ec96788dc8e3f1c7c14ec40107fe480c210829d00891c7e2e385cd0b9e1c7a14bcb8500420cbc03c80f3013601f40728b0d052e1c9413189bd15b6376c14d8045088a100c1ee89ad13822d544bd4ddb970a01e4010832f01e6026c3928263011a086c640d19b11b12e1607280210b7610042228045079b06b414d88d8852f017c03c824502f20cbc0108b850b9e48048db9279079a376c14b4b8596d201e4122816d00420cbc079809b00fa2c345c28adb24de1c7a56dc02125291c7e4de84839aae270456d84830e3d2e164de859b0b8e173438f8d5715b6120e353848317092b6e4de8981131e3cdc7f9852915b52e1641e8845149a1fd47f9854d11d2260a0e2c1a3038a001a5b4c07900420cbc079808d013603940eecb69022d0396197809701c7) (ReplayFast.packedGroup 6 0x24e0498054a44b1c944bd89890fae1b24839520b854a482a762c5311d890a763e38de1053a2652900c315238a06c490080bd1ee9488e75a8ac31e99480618a8f7500b605940ed8a70a3c304dc0c34c3589b230d42cb4dbf928234ec4aa47e38e1a1f8a4dfc3df1b7d0fa60d083e9137d475e2498900847708ec4b8517fa2fe423424391b7a08a25c2809cf7d202546660ad8560a2ff423424390450475459e2c1858103660f840225163813a144423c51458c8223fa865c901093225fa267c4cf2195449e2d69246a237095c0db510f8b5e3f22766cecd12e140868108986a20314ac8f050e582ce31aa32ac6530caa0012696c20d1a59434e1cd8004a19f4abc3534f59808a14740fbc29b22d1015e19181f706fa2c1c165808d00ad07de1be85eb064617c436f90d3160e0b2c04880750c422aa481786c9219e07dc7ac8d2d07a13d660ae9085244d07de1ec83d303ee3d642c850d386fa434c81e8054a1a71b7c1be85eb014204d436290d314ca16bc65050d386fa0c8c36282cd1f920284650813714c9433e7e981b10322166c2dd89711d9a433c41d8a451602058a867cecd0d4d42be77986eea12324fc26a89409faf3f5c3558f6b21072524840c301120141e647d8f51128540ae5718dd09faf336c7eb50218b3a26327f9cf6b1faf102c3554fd5960225a27e9c5b91f3d17ae1918059085210ac88785eb06fa015c1654f9f8dfe29ba7cbc641136d3e4e4c3898b1f3226322f5c059085210ac8878a27064601540e481a3031e3e1c2f586329f0f16d415082149e83409480f4f37859a1a06165809500af068c02ac05500ad01661918d531fea1a0202bc05900ae0012773c903131e252c4af8ed58a662e4a768c6d70a664782767c23b0d4d394641e883b14ea291436b8fd68833192402186170d3210647284ec3907a3a7626f89f29d2b16d47084e518d9a39442f74e838c2e115434a4e7f93d21ab273acfe707360f52728c1511cc138f60c284ad04892c2e0e78b0a9c57260426f898e9c3f194432780049bd715942b18457097136d63828a5f07a5368e4c9859f1225366e4c3859f1221364e4bc859d12fd355e12382a29a4b11d423c83db17cb02740224b4d909a2c0e522871c9513127c749414b895a00840a54a8783120762515c09b0946097a50bc6a713bf366c41d48ab904e28ac7b248819fa6461a436c6ef04de1bca42ec32506fa0f4a424c32f151120d6247854c9067171c567482f864e1b0638586c08ec30c9c52b41d3885211d208bc315059901ce5c882ca80db180c2cb400792d217cc4b6400591563a543b0811711c238f441e8aab002a3b3c003806d1092196c8b18073000a074c2d491448cb7168484542bf8c020d9436c41d189e2070e2ff86d680db1b340e8400791563a543b08e3d1076291403980070de218fc0364007a1020e240e886cd000a3b9c0038e1f00e6005432d81c31d39074645580151d9e001c002882f03a20e24013838b1dce387c4364145857e0aec09382431605045e84180151d9e22ac74a8761000a001c08b8ee71bf220ec52286f1004e05120e1c5b30385206e24f8d928f7314cc0a741d1800e001444081d087d3091c10b41d191563a543b08f9f1c79005600a8a870a5a001c00281d10f7220bc598883306da0fa400a8a8711563a543b0811711c238f441d8a45106a3ba419186f3169a0e246a9818707a61cf438747b991563a5400a8a870ec238f441d8a45106a2bcc77443e983a201e40e141d191563a543b08007000a3b9c1f481d105f620ec4368a4510690fa67738015150e22ac74a87610d5620ec52288351dd2001400383e910361b3c3dc838b105d20d600a8a87000e001455b90ae8f7322ac74a87610ea10fa600a8a8711563a543b086ab1076279c5228007000a14ac53586ef071209bc8578ee9054a384c69d882f07d237ac29588450fea20f453a84d91a1e1196441854c87d322ac74a87610d5620ec5718be48297115c2e6840080a30a842e68cb2802b001c002801510ba285c76a40158386150c4558e950ec2001c002801500a238f441d8a451a4a20d450b85bb0b26206c31f86ef0a4e14e40a5865b05421c3422b846521a61a7c21483e88297001c002883311563a543b08e3d107629144218bcb0f7201440a58b0b001639fc4ec866b0cda104c2208efd13bd349603981c30b8e39d2585c5b51cc1285e4558e950ec2001c0028e3d107a20ec5228ae3104e3d941c490af1aae3ba246ecf650a6636d2455c1c3000e001403985b7244522862938d3a910b137c6054837894a0ba20c0c4ab03011d860e18761000e001441b88850d66488c03948858ec2121c6d18072906f1d8441b889500e520de2438007000a005450b888509121234543883716161d840e188a10ec2001c0028885091a20dc1908335002a121c0e188dd196e01ca0c0c5c91b2503be04c818101dd20c62288d248ec33a544188007000a38ac0058e83090e005450b81c31156122c2498885106e3cdc77386a91da2061441e8ecf01ea39445558aad063201f47748ec3054a0ffc15f81970ec2458a79bc007000a461c04d84d30a1e11ec47083df186220ca761c3df183220ca418c007000a3b0c4188ed1890e001c0028015142e22ac2498b0d106d3b0e17a8487000e001400a8a17061220dc07a8185115538ae74a84871c56))) (q (q (ReplayFast.packedGroup 6 0x24cc5d282d307a601e498ac277201d4c465228ae30de621b45cf815301654b3e2a389b705fe0bec48d807912654aa6247883b255229144364b3795822cdc8144d8b8b5e015c6c551ad824a04ac41a4fd18bd64b0a5adc1530e95181604d832d1a2e3f443028b5b07c238648d682ce8c0b4b3c19684a9185a056c30280c2a59b026c89f524789b2491a91ac6c912b946a60258646a31b14b43e18a4d0f8e29143f78c9f193a21b42324e4f854a393a861c97f131a26e44cc84d913e5416e1bd83cea02b05a49134a5194a23d6a7b4cbb723520cc43b18bb724b21afa637c09500a92ede3b186c70b7227345b484a5094200945db884b0656416c8888c6f06b225cc36c9239109931be6378054976f16e42ca81cf0ec62da42dc89cd0b2a06f42e584a5124a2edc252893b05f223ca5dbc4a1094a24ec4798bb7181a21849174bd19c3e164a5b4c3311c6d273625483351c6d1d8e3928763246e1d8c2e587250b7236cc39286c70d9e06e44b99111262224ec4b1918d19d225544cc899710f70d044ee47638b962734385887b0e4a1b3c36381b921121d8c4b08905263a25324e6ca7f0e491d8e8448b6f262a44443b189cd06be463449549cd91e2255449182011c1521ee39285b910964b3443d8bd116d2134480a89cc97a31c942dc80b5008202844e64b6990f604bc4e6487b8e4a16e45e8870b0e4a430c004931710f601d480d884b0d9e1b1c91a8f6912b625544ae895712c208045b452358e4a212c363894d154625244a3894112862da63208b689ed31c948618009262e21ec03a901b00fa3da424386c71096444436793190f8e2b946e8931b246a241498ed0c1172548d642f8a750716444436b923501bd4c6e1c589dd1e5a48ac660846aa633214c43084cb13ba43049158bdb19d14c5e3638725109616e45e88f69090e1b3c1ac83ad203e4c5688893150996218442f8ae514ea494c89489051726253298ad0c10db2213452293138a5a46fe67491bf12a9430e02181ad1fea430a5b8c3d907a205745b8531192760aa44a7530f863e38da4e6c05506562732047c08f00a94c36922853e9493167c524856e95872b0c70150f3a1e6265a8cac993132e17cc4cc50f392fa23fc4c5904312613bae47e8989132a410c4974ed58e9e03626dcc2a70efd34ce17682eb1a6600240ed4c7f8a26297a53ecc7f07b11bee021803f0a3a460a08dc11b0b62465208dc6fb14fa1bec35d832702351b0e60088f282371bec35c811b0942129436490f282371bec35d83330d8623cc36186c70df61aec35c84870d92046c4a74d819b723baa08dc9651daa046a361c6fb0d760c9c37d849d0d72121c35d86c50d921b1c53e8d6305ea0c6c5b7877f0faa494c5b7877f105a1e1c3ed885f0faa29649868485199a4c3c47688f511de23ac45788f91b021b0c297838b1afa2dcc7ff86f8a61f2e4c4908941208624f2986c94712b6246460088fea617017402d865e98fb242c153890681771e1c63e407b80f6015200bc0bb002d489691288fca6131dfc3ea9098a4eb49d425a53078a662622981c1850e1a0f628fec5bf23f909461768a8b02b6478205bc251016e032c4854add94ea1f6436d84c306b203e41ab40b79ace0e5c17a8907060e23ac05b891715ba0baa6d8c69907861a526a2c9190bf2245256ec1d515b902de05b82ec84a3241c17a8d67060e09443868193121636c44758ffd05d602dc02a81d5122d091e1e79303007e091c1ab86cf191e3ff405b811484a323ac0c289071a8a36c41eb83d31b620944981d00105d536c61cb819312153516475818520c235146d884a31efa0a7c1ec83d7005e0e7c002844f185e159a6d8c8eb030a3514676891f09a641844879303000a113c6d880a926120a7c1ec83d706b200bc1c4930711154c262458ced123e0cfc488900907a60d647a7885315ca3d92804c389115533b66768c969b6323ac0c28d4509a6241c48f900907a60f641c48397053e242c19f8c3f1b622442804c91f11d606148309303000a113c6a284d306b200bc804838907524434983c63f1f75402609f88eb030a40241eb5303991e23aa804c251260d35160c29061120e35149818005073e02e41e983d704a240242568d1701da04ec983cffd070d40260c28ed9201135160c29061191e001422785690aca121c21c8d4507a636d41b9862b1216338c153859b1bdd35162938389072e1bcc6a2890a99db0dfc67653058dd60ea4617506185324182981c44f25fe2432980c1850e060c941be83d91f860a7c5548c9725f94bfe0c284ad0ad1435628790d4995b32b42c7527f8a9a49fc2a548118fbe2042084c10900a94bf61be92df8e0a1baa90cc7bf0881300605782fd17d230046eb51eba3d62ed2046c08d00a9466e1938fec9a5b0df4554868924320b321f6c5bd1c364b9455880d107da4b7c34a85951a5a093c8cd81b4a5f7025c18982cca5e7023497952f98122015297bc631258d4bd6543859487c716540ea83e2a5e706ac02a52f187a60f6413b82a2a5df170c12d52eb8fbe1eaa5a0c1cf0b6a2d04653503b863a40ea8cdc009233616342c1464d8c9619340024d61855236e46b052e982d20012968c31715814b3e254832d013603ca52bc33314ad49e602e9202a4df16e44b5525d8fe21fbc3e38a7508da3ef47a75229871248a2923c52b1851) (ReplayFast.packedGroup 6 0x19042fa8339061e081c5348389204a0e7c2c786f1202210e442f84d309a229d4870901d19fd081e1878f6f036626cc4db80a923d6266c19f82070b1e40dc893843309a202540374c75a1a245ea586c9ad0b3645ec2c78fa10c7e0fc64a58daf13b902d605a897084bf097c04c8a81202606a404740b5816a26cc365859b22f60ce41f88f17090e129c77389ad159e17a471d8f17093e17dc7358bd90196075403a809d002e015403d43f1816a26cc365898f0a661b144dd859b22f60ce44db89a51382273c30189d312963284768805909a6357c1ed849f08e902d62cd917b067226dc2ee8c750a4e42a4299849f131e3c5c78c8f9109f627044e783db016a45d47ae84d100b20fc41038b0d1db931d64db86410b361ffc42f8c75129646dc83a8acea38706ac63750758be241d28dbc59b136e495c4e04c75936e1ffc42f880b14ea218460686410bba166c8bd8339236e263c36389bb20824a942cd8f1707be129c2c38903036202bc108891d03ca31d28dbc2d50ffe217c4058339097a3ddc4d28f17090e129c7734f778c823dda8bdc9b712be1b2436686cf137626cc4c7864122f61c7442f880b236e166c4b891c31e2e4a9650689a4a3eb128c8dec08f08f146de4af86cd136626dc367898f0e3a217c8bd86c9137647d44d6895f0d9a26cc4db86cf131e14cc8bd91b72379495e4e989cea3eb25c48e1ca750bea263c24f8597133546f644489a4a2f7257c367898f0d9a26cc36489bb136e38ac5a6cb4d18a1433e95892aca1771a8c867506f8d46009a82dc11b22f5043e24b91f48207143c96c405582060152051c10f00a9022e045805480ef01dc02a40098012028a08ac009022902f600480bc818700240614f499222137c4874eeb834a084c10a85c7004938c6191905a95ef02642888af693ab00844ea4cf18a6630a2575d1c31587214c3e38eea8caf24a40c989528123195c561809100061b3487e4ac38c3626bc048892f0cae1b2c30d85f112d600dc4bd898920e623f48de8eb48caf25ac85d85f10d96186c32b896b135e38c457540118e16004235cca751d6a25ea358c94912fe4c5c4c646578c26186c36580912636195c366823119e226ba32bc6130d72345c1c480910c3e38ec30e817f06662b0c32b86b107a604ec7a490fc8d631c2c87e465786663f9c1e792f1054609cc35883570cae41ba561c6b92636186c3658db3052e358c6f086cd24ad1ae698d80910d96186c30985f10b861b3411886b91b66032c5f892a526211ae6366931b0d96186c2f886b909562b0a35cd31b01221ae2678c50519e2248c49c8953262f137c3eb4ac3a1124c5a35cc5c30c36184c2f886b90e16032c3668ac312a94c6e4b590bb8b8612941ef8e4721754c660c18f06a403170c25283df2177008c1ff4f6d92561244476418f8356063a048c6cd1c764b8430d86cb0c3e38ec30e85f1064e42ec35f8f6d0d76121c7fa8fb10e160b340489201262f4c444d75073a0e625ea98ac961129a247c6008904a6230a5c6b18aeb24af34d46058230a46b0f6498a83d295d742ac14b8aea95872fc4065915119e208044918ac317b53f5e91b91069ddb495c03a474d932a3a7c47e428b9dfe0a2c3a6410b82160152681d1c525f20b32678c8ed032623c2650c9bb126a257c4a5838b06be27fa59bc149110502862458bfc812b0614256856080eb33c4002400b936e32844998b0706fa0b2c0c88b3700161c1436292fd262e17c412b8949014201d44d18637085211d4243849f255e2c02005cca112662c1c03e89b71332002c4bf8095107a293443f84d51a0502564cc89b7001625fc24a8ca112660df41658c170d56166c04a81b30362246c18482ff120225bc4a492fb04b502562cd89b713464abc4e085a1123601e44e98fd680172664650893306fa0b2c58389b717560254480849b1dda1aac184891b0346002a776cd031076291441e87d9133214ac53584c7068e48d259bcca112662c1c4db86c912ba0aa44a48eed166e145c04a910300153bb6583807d0e0a4c6259bc97f194224cc58384d300fa26dc4cc849510fe1f143e18a4d148a1eec3f7883d182e32844998b0706fa0b2c364895d0552252409e89b71a0a2adc98881b303621424022891b131a1044184852b1dda21b459b5311936e268c4e085a1194e246a5adc48510da2d6c3794ca1854e48d2050c37d0c5e2a040d881831b6a0f641ce900e80eb0b2c12b8ca10c6e109403a80a125fe25ba03ac00900ea4c4488d531986fa0b2c269850f192e25fc12781ad03660f6448d89a3030a1684480830918094c5e1549234a59f00fc54081af0b8e160a8aac42b07a60f4409c8253008934262a190bc974b16845bb4873a59e20ec4398949148a2e942a190bd1a7648d259bc8df1106455237ac3911a121bd2439c96f094e25fc967883b15c62e7c0548a45166e2adc43981cf13552cde18c896f094e25fc967883b15c62e7c0548a450a8642f459b52cf974a25bc253897f0a8e26dc2478c170d56166c17a92cf12924c5c03c837d12364bec16585a1134606cc12d5317926625bc2a389b7091e37e448d84a70d564b3c4a4897f182e166c4e989aaa6233fdc4d54ba58a8625bc2538111137225fc2a389b7091e031446f90bd0e1e4aa435582f5259e252498887c3109a1fb423586db106a01f415c835902da)) (q (ReplayFast.packedGroup 6 0xbb41c48ddf107629147d786f0a67b4cec1ce831905d94cee67e85b3178e005c67e8e1f1a854ce667e83170f67073c7ec8ca71fee05940028e1f0f654cde67e82a10be21a642e68a6ca66b1a5c3c1865ea667474c2e58cfc981f303c57953318da633f447480af0dce16c451491af0b2a06f42c788b90c7e30344308b82a65f18fc46e53238da623a45369323212636f467e85b1145246bc9048b47254a14b4731532d8e4a212c36787632657032c01b416f8d562a7490488450fea20ec52289a10bfe18044698cfd0cc2327c01a8b730f82110c46989a10aa205bc7ff8b82a65317c467e8f6102fa1c34992869f0ad24c9e14f8f7ca64b33f4990c45714d93d863868e1f1ec24c82991ccfd170229b2672cd450da61b9c4d085ff0c02234c1af82a716861f2c3c584f313da3a8467253219c3e001414c8696a623068c7c352ab88461162949ce1f0d3148269908992a04b2ffc4d0860f24212ffe30085f9241d238629693228dcf0bd437388e11a8a4c44955926705fe23a45ff9025241229a2812d11117fe1b9c4708d452556499c17f88e92622323c70f85f1204a4a4c7c88a6ca6474c8484a529391c23514955926705fe23a49888bff204a44443738c8f1c3e17c41db8a6d0b664a4a990c5f9132d2ffe5ff88e0a63f12b476c4b5f8a722d7a955c8e10dce4aac888531b991e125a988c8e10dce44446a291af060a499c955cb4714d936f64be85f912f129b6536896c9ab71c246cf48e18dce444448f88e1126e0c146ad48e1923e1b9c88888e111d20bfc6adcd5b24cd238637382f52222356c9338fdd11c21c344ce92ab07120eb470c8dbd22554aae4d782ed24130bac66fc1d521ad238688882f50dce356c9338fdd2412446405480b911c241840c28cde873b0e741cf8004a41325cc888920900ba387c4d74cdfa272430466f5209a22217c47c889ae9ab72d1c4b946e78dce4a946a2830924ce0bd488887091b3e2f243738d45254a0c249339111255623a43848d5b147146be904892c8dcf4aac474891f120a0c249338303126e444438486e7235d4aae955891f05fa2412955cd4505fa4a9647f85f911f5495e3868ff507a60f440c1920b853e01128b7c2a905fe2e927c8c5b3089a1a527a5c52b158931ce429884d153a291435586f3131e14ac4cd416186da29ec187839715820bac0b0835704f6063495b8ade82c33c3c0b081148f7320f43ec87b882eb05240ba4c398b5e098a56cc6a714ee2802524c2fb054a384a3f5c2a505f60d9c3f58a78909306143868848943f0a7c964869e8ea7110433a456d96de393224bce1f0b1d035641e8a4d1de900de524875312c215b401b83ed149e1b5c429895901aa24e44a7832111e216dc4a8849709562b6450f449794921d4c4b0856d006e0fb452786d710ae1fd4429895901aa24e44a7832111e225444aa849718711dae37e80d086430c844494037806e1d4e37f894f01aa24e44ac85b714711b068f887ee806f25844a780d5127200dc4788a4912a215b445f92a512aa125c8f8852d18161f4455e886d015a1ed20f0c4ab1529035e18d86c081ab256495580d518e629ba06aca4912a24c44478848d07660b542b688bf12462dbc04182f91eb61f0c3e689e715c61d4c53088b910b2035c06a920b0e6e07843b54c73a6220ecc52489510dfe1c2c4b08f9112a90fb663983ed1492253c2b684b111e212ac4aa895112b216c451489231c061f34530924d0b96495c49c43ed9492253c2b684b111e212ac4aa895112b216c451489231c061f1c4298709023625841f685f122dd38ce2508f4a972f18fc7334a4992b229244ac931b12b22e5c9888023129e16ac25289c894e712845394b97972e257441b894e972f256498d89571c66242c89b859f12c2180c2b68b96a623256491b894e8c0b273492786049c670c9c98889589b4f0c5444a89cd0952369c7198d17078a30b298ec31503aa0bac51092ad82ca02f22b6d2ad12a24c742b6895d18e731cc4ac531d894a253a2b6d2ad12a225642b6896114931bfc6d2894e8adb4c744a7890b0cc24ab44a884d312b2129444a856d08f20bd418d832712ae293c03e892316de44dc524531da55a25444ac931b86624c4644a894ea5b306240da52ad88c64ab42a184d504021b1c4a9482f895620ba956c955254b253c4ac8b598e16034250fcb59124516f62de8a1ea28f451c8e28c6ea4af44dc90551e58a52137c3d0806c94af12c452b51b789521afa8bdc18506320f5a8bac417169514be571852e8c2b0a8422b85cd00a21a7c30a86250c5a2aa458e87e3030610e471083d5050a0052893cac90c4a297c70d86eb035e325a5e6c5f3179941561979054a1a308fc2bb507589e6020604087c4a03b13c40504f95a3ca21827c8cb9f23e21f427aec53102921532793c5311f293c667938fda9dcf02a44374e2b8d5a20f45558c758b4215d2586c9430b3a25221f8ce3b22cd081e637847c816b166c8bd89b7016a27044e7820713a6252a103c2a9071609c44c786cb0d8e26cc4dd864106821bc205ac59b22f626dc5868c75016a1b144d9864107e225c497b825b061e47448e292f8816b166c4d680b51376081c365898f1c5633742998c631ccd32860d983dd1f61081e4dd859b161a26dc4d68971016a31d44c0917b067226cc368883f0c820fc48bd89b71366) (q (ReplayFast.packedGroup 6 0xf41c28c40996f170c35a8327238a00f41c28725188332dc2e183271ede06cc9b292e51f6a109431c46b5a46600f41c28b690d6a4d745ac8d63052e3104835c97f0f9e25f2620d33d1ac641ac37746b5807a0e145b4935d007a31043858297070a2da435a506b90c2217c3e38a7521e6314490489988d6b358c59d886110be1f1c53a90f320d6314435a8f5b12fd310601e838516d24cf42e18a3926ba48944938929188233c626f8cf0a44b064c01b922512891ac635886b4a4671c943679363006d0e161c280918b860c9c8e292330122160c2c081b307ba3fd49ab8044a467170c19391c5196e170c1938f6f036647049b292e51f6a48cc8ef53658b860c9c8e283dd1fea011497c8116870b0e149a89363819646ac06853618e3a4d7e5748eb4a6bb26444dc8983120a26d438e848d10c21f1c56952ef9316137c4be4dd988a214161ee8402870b1b34282403d8d920e1401b80cb0b8600f21c2c5c325ee4bbc1c28dd90b864bdc0d592ef070a4d5a9adcb6316314d66193839f26b20c9c1778f7516c606242528bb1075a2aba9acc0bd233d498604d9260a6af4be48af535580fa045a9a9c17d1ce94d463668036a3571c2c0654fd780be016c2a04b6996d2118c7eb91ab16d23f5c23185c3246e36cc39289850a5a4d428d5c4b113221c94367924f23562fc25b4c5c316d236cc900897696d3151c99e920116d2260c4ba897d0bea491a7ebcfd70a5648dc4d793519f2a2cea7ebc5471fae4d445a6c4df16994d462e18db313393f5e2e18db3132d2da625886a30e4a1b3c9278b691fad4d3e3858cc2a403391c448833124014d3637f832706fa0f441ec815d13f2061a9a5c4a5208946de19991b6a69326444ce8937120a410c4c15259a4b225ea99ed33d19ba45829a3cc6f21ed4d16637889691832574367898c8ccb14b443c854d0cca23044298bdaa01302a48045343931a19044c5533da2c216dc6f9400792de24344b480071276393c492425184a24cc41cf91e0a67716ac2c05339873a075c00253378b762c9a998c37d265348d416548ad864a22b2930c2cf03661b94166518587be170c9304abf8b762afa1c1cc99070632640d982d1193211cc8c28c6e8073010c3178038a64b2a04375532390762b8c990c493254b02bc7b252278d92248a904c98d0d6a410c49951af93723c8c4da45058a0a00da3d2cc770e721e941528946a2770a1489d51ad82fa0012812c9a7133e1dac4b44de59bca3ebe02f805b244d37966f285949f1323dc04189749b7b00dc0c980cb152a12ac4924d4590a6218468387329a3f33f492685b11a1b20dc4b54cfd8e1225146d2893a99cb02345ecd0d701e52f2636a846686870c4c70c4147811e03ca07fc52909b220f441d884514ea2b8c3fa86db04861f642478485235a20d42a987db0986051c5b9834301fd23a638682a111d129b6187925691d3115c68f48e189ca3432254cf7d0ccd05be0b78127133d05be5e481278da633f409392670b6229b4384816f254a36cc254932c82df1b4c0b788e9024e499c67e85b1145246bc15288e110c21e2c5368bb70dce35145ec8dbd2646065c6084bd999fa1b4c09392671c6648240b7933091c329b4369816f11d2238431f812724ce2774558c6cf006d29b6369816f11d2049c9338cfd0b62214451491af054a238431f87db10be399a470ccfd0da6049c933870917b2238467e86d3024e499c1998d9e895312a455848e18da633f409392670b62238451491ae91c34a9453692090da605bc474812724ce33f46d28dbd265a0a5c4708e6297b31b4c093926719fa16c42f89324824f049c7c49208824f33f499d85f10e1a049c15093210d3d049e369816f11d24cec5ec9337024e1b9c35584872652122c6de412782fa33f4386863f028633942f886d3107a20ec5268a75148a277437786f11f5e149c1c886850aca159c34f84d3090e0a7c36d8f7d067e36f44288f4d024e4092342c17d0e1a1a1422a8e74a66f4cec67e85f11f1248243869325a64a1a527c4c54302de1b4c7c4934310a13e262478bd900ba4cec369816f11d233f47c486ab0dce0c0495281bb14d93e26295883b153a291464f933897b34cec0b78cfd0be2387c7b0933d1f5e3e240028bd9235e29b42268f911fb21a6499b83c9150e2b7a7c4ccfd1c3e17c499d8f612412123c369934510a205bc47482990d3210f47c487f1153a1aac17a86e70602073495288d514d94cf60b785f119fa4cec7b0933ca68b17c467e933b1ec205bc9a1c6cf1f5e4cf6369920911d223842478bd9158a46bc53686e7060201e49524bd98da623a417d920919ca238424786ab10762a74522852f193e2f6299dccfd0b6629b299ccce51a0e2f62999c4df16953ebe4ad85f912ad348e1c48fe11ec9339630685ff13412f66436902482df33f4536816f07db193c6a14181891e348a0b7ccfd14da16cc0b78e1f17b200120b7d339267a008c95286d30dce351467e85b31f5e46bc99d818124ce124c0b7881b1b7a020c2368a4d107a1ab42d08ce512ad05be36993390dce35149048e9f107a2ab40b785f91136256a0b7d209092614b40b7418199fa06041f6933324114cee67e85b326761b4c99c86e707460bb4367858f10a218fc9a0831b24cd4d066ef933f948e399a7d7c30f0da633f44259267267a4a9499d93390dce) (ReplayFast.packedGroup 6 0x244908806500ce2094411874f14ea036c06982f505fa02a416588bb14d20d641be83ad11ce211c5ca920e8fe701a403586711e0217c42f9859b0b06234a360c52511c60cb444988c28a4b00ac0168047009200a450a920f0b42024429288e70d821fcc9088d5506b20b2c03e8aa6942b149447386c100fa1fcc015802d009200a4023809124220194033928f1ede0bd43558ad7108a237c5528a1501b6025c457528f80d201ac2cd85a911be17d45764aa780ca019c17a83250d562a9c4574e2d813a0e0c9924a1b8b421ab2292ce2d0d8201f43f9802b005a0124014804700ca019c50d920f1746211455280db115e0df42924e2d85ea0df41654a1b80fa019403386ab108a2a9406d88af012e2a049b185828d83286c71688af06121fcc04886ab107a29d4015802d009200a4023921105a20d643c88cff0be21b040b74e2d864a0b3a6aacd550d4d1fce3f982f526ca0b3a3f9d3650d461fcc2cd85a111a645fc1928f6e8fe702443f98a1b9e6a239a3f9c02b005a0124014804724221aa441e8a7505a20d645ca86d919fe234c2f886c19c36237a0dfc16f0add024636288e703be286c94786c10122238c3f981bf0d4e210c5e58e110b1e4dac46f41bf9186121c4718e2d26ca124c45783251c323fd428681be9c5b4da44714b3380d201ac71647f3919e123c59988ce812301a403583271096470435f88df26de1fcc5e586750c06234c04888c2a6df121c467852d1e091b069478a1b26de238c8e086c0a6df286c947806500ce1a8c2d185a111be234c461861323fa386c9638ff5008a3ec40d592f9115e45fc16683090fee0c3c42288bb154a448605780d8947f28fc3544ad780d201ac2d19121113a0644421858317962b5a9b6c6cf11951b0636288e7251e212c46f88cf0b3e234c461924f115e12449a588c709d21b042a94a439a4e07ba3a0ca431139164618285a3113a1d0442181bd179616449b5c63f1e011d060348065060a1d02947d28f116e077c3668193117d4d6e18281f4a51f286c7084cb7832e01a403281eb060a0c0c4718cb7115d44862d1889d147f28fc7224e61837a39826bdc84303e9286e9b58a1b251e0bd418482ff060a22bc45d88b723a2323c9ad90229437286c9b588cf091e239c467859b16671a9c42287f50aa613649b64a1b91ce4a3c17a802b005a011c024802926c6483c0ef936711c60c2417f8305115e22ec45b8a1b095a230a50dcc8f030a4dbc30188df0b661c3489090611a2e35ec0028b3326b6286a9b7c59b00d201ac9b88855179619d446f85b326de345c9ad8b32a6e31b6436b83590686231c26f936d8d96232a947d28f26d7238c9b3c5b711854a3e9b388430ee64a3a9b3c02b005a011c024802926c607d4907528f805600b4023804900524d8c907859b03be01a4032928f03e639140de819126ce4dac9b788df26da0b429b7c6490b314db6034806b06fa38b4473536b859e0c9424988aea6d3122c463536780fa166c032936303be4a3c03393650d5a20f44228a4d154a036c457809b08da231a9b2c4930916231c04d88aea6c716b4461535d8456101c2f750238b32408c177535b83aa02329accefd051d4d5e0be855b0c9a443294ec325260548ce1918adea44b0a6c0224a9f808a3df454f52158c6a18a487a5209893e3b628cec0ed01e212b468b50f3830a4c0c3fec44f0f061a743fe802f0a6941e615090478e1a45ea80ac0170009403e4bc84df130d3ed62e08f789e673e844ca4f159f422622757d24520291e5e19887969c5b180c5764da38b6a3de265bcb471185319614c870d030a4c0c1eb802f1f813106021803f0a4530f663286d6985327d46fc48ad894e22b25b4ca4d1cf92bb63538a43948619d252bc581242a18e2517c5ad04c528863758f33013a2a02455c1bd1cd5027e0eb809f05d920be12a813b00891ade05788aa8d6b28bc83c44b18c0631a21e5d19d07960c9c37f8a57269a0df499882cb23c2016c80743cb8d6e16dc3928327070a25ec4ca86b509120f2c0628a2087970e1435b85b711fa12c457683cb00fa20bc89f90f7022e062464a482f8e4a358c8af835906da34d44d7885f14ea3aba35bc385064e1adc35f8487096220bc39288fd144328849ac8a7126b62a12510cd63128a2fa457288610d9a34d2417c3270d7e12c435b83851f3e20bc4308c0d0b1e18fc3298a531442358c89a86cf006e14b448988f905fa0842510c3270d7e121c3658a2094a70e7469c4a21852e21845728dd1111201f48af835906da30ac98a4889852e217c53a88610f8e11ac94e898312ea01b44bc482f99ba1bbc3c9c6cb1ac51ade99e83851f3e0c9c35b923714de008c844882f0d9e00dc444852721821e4c42f89dd226a4c7469c90f716320eb40978a2105963e048238a5309a122268449111267a1bbc430885f10c621945728bcb0fea1e4c48f89a71372260c4da899d120a167c056810f051a38b23c9c80b14ea444499e83270f26481c36b8359198204448af8a111f6601f419e8da30b3e27c4487482f870a444499e8d63052e30a448f89a7137226d42cf88888d6f1c9435acd6322220a5c35b89ae870b170c01e838516d21ad419391c5196e310441790891ac62cec4308ae51e2a30f47ba4f159ac60a5c4d790891676218442f8ae514ea37446288f1498831ad419385c3238a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9446188d701b601f41d84aa7907a20ec53a8a450db22d4437845358c7e19e429a85690a4e121c52e86ee94db189452f90d491ab23544614a43889e001251fc50d1919097e251825e942b411446348d5812222cc32d88d691a716742f98d8c904b0a84412482b83620b2a2e9c021065e061471e8c6b02ce0594254829b0ba5185647486150c56297a412c32f11a920863a088bb03ca019403391209007233c3fdc48f0a5a079472c47f3830a0c5c25685c71c7a008469491dd01723764022813b027a4bb4002844b1aba02523a0c8c30092011c01680290056380404888b30cdf073c32dc5bb0b29164618885c7228d07960f2859111cd15260d881ea83cb19bc46f8549119e079432d88b683cb0244459866f11be1524467848f0e82234c0d882f505963fd40f2859b1edd07963a088d30d460244459806900d6079457688cb0bea30e42d388da8e83167459945918a92233c33788df05ea1fcc45b848f06fa0b2c3a085908fe71524467866f11be196e17d88bb0a5a196c247806700d6307c2a84741812222cc0248047005a00a4015819103623e64907466f8cde22dc18388af05f622ec04888b305420bd40248047005a00a401588c300424cdc70046518ca222ba0f2c4d903ca1a9a337c09111660a8417a866f115e0c0445d88d7039e3d042da8b271fb200922a4c54911760bec18088b7115e19be04888b30ca301e446145498a9201a40358651115e0c1c45b866f0e82237c32d867315fa20923bbc62f25f91d0604888b30092011c016802900561d0470087758c9e3d023b8c70d054220f441d8a75148a1bc41c48ae124ae0f440be83590c9a1b640b7874f8b822b223a0c0911166014446146c1992e060c55492fc8ca3152432888df0cb61a9c4218bcb1e0219be31f80911166235c2ccc1cf0b31196e04888b30b3a234c7d088d68ca30bd404888b30092011c016802900560a843868849073a43cc2da8e008b231b1446d455381362e240d6900c8a93121c17a80911166124c24588af118e230c03c8021030a38f445b80f705f6026445d8e5b038e152441880448a930a6c5eb41ef99da3b620f5c37d21dd079642287f50aa502460238049005600a401680911c01034e2958b3a812300ac01680490052011c048921100d201ac069819103d6483c0f288e30b4207bc46f85f313ca2aac96041ef805600b40238049005207ac90781e511c61684069819103de22dc182874f1df507be0f788e703d6079447180d3032200ac0168047009200a490785a1147e0bfc18488bb115e4744363930100fa026c9b288cb119e231c353852589aa2d120f7c02b005a011c024802903d6483c0f288e30b42034c0c88091242201a40328f8d0ff2200c52287771c8a07bc17a82ff037a22ec175865b07123cb446f8fd911850796048802b005a011c024802903d6483c069819124220794292859f11be230c5c0811b119e239c5ff87091b4a15244634525805600b40248029008e4844034806b1c8a1dbc3b88aab104a3e34473811b11be4cf42f9866e83cb4d9c17a802b005a011c024802903d6483c06981910122484435d86bf0e16121c46781e50ede1dd455587f51e0a14947c688e70d8e14ac46545258b3e1c2446f41e5805600b40238049005207ac90785250b3e079446f8cb7109622da292c0d3032201a40328a4283d7230c06986c10b22238c29281df01a61b042c885ad0b2a350c31f8651150e06f432788e323fa07aa2ebd193036907ae2eb88c7032207ac29988cb0d9e22fc3a086f1071241bc53688b68e83218442f8a9d1ad21fdc45b88af03663ec20f5c48b00d2019437788610ee22b9454e81eb04d237e417a80a9223222da2ebc8cf0a5a2ae42eb45919702046c9a58dcf119e239c2c888c68d8306440ef86c111c64d2c1c246c191be16b42d1806900ca16542c781bd0c7e07bc4158f008cb701a40328e4503de0bd417f81bd11760e74175459189d212246414525a08a121c24f84a7119e22bc2968da106122acc6ef40d3805600b40248029008e024490880d3116e1494471859111ce196c36088d28cb70c140cb85a10cb62aec72246c1805600b40248029008e0244908852511c6034c45b83050b22239c36088df0b52386c2c385f111860f7c46382c1107a29d46b488bf0dae137c9b646c180d201ac2d185f50e81164606988b70a4a238c182802b005a01240148047012248442c8859b0fe6237c9b186c08b23164446f87f3860a00ac01680490052011c777920f032e1684722874f8ff61dba360c049008e00b4014802b241e3bec55d8f1a8a4b1494473811b11be024436388cb005600b40248029008e48443608b03104114960699367012222dc015802d009200a402392110a4a1d3c4678549118e01a403587f3241e285446f933d0ce235fc78d4a15906e230a3f9c8b70e9e233c048802b005a01240148047242214942a488c71d36161a3a7c02b005a0124014804701224844292806900d61d3c46f933d0ce2209463b87c71e36234c2d58db314e622bc77a88c68a93122427485490aa51d3e5c088c28a4b0124023802d005217c45ff85ab0b05034e29288e31e62149447180d3090e0c9c9b386be81a71494471809101a61b0442588de8d8300ac01680490052011c9088661267a1fca069c6c1115e01f429288e3005600b40248029008e) (ReplayFast.packedGroup 6 0x22164678617129a221449f84df11ca24f2442c8cf09a609f430b894d115a1aa44218bcb00f22424852893d09e613c401484ad030a3b644a480c5110a14e42938095087a36dc4ed88df9d5627b2467c617119e134c8c38aa2919f185c4a6827d115a29e41ac88ce915b01e4484859b0b4222b2467c617129a09f45d58941127a10fc89a92a88c2f0df413e83250d8e24fc5838bab00fa24f419f894103df12b40f7433f89aa12543e2427d8c2e0bfc13e8941067e129c49e88df226a273449f88cf25521b1c4a6433f8c2e0bfc13e8325067e2eac4e6893f119e20f436382ff1282293449e84951546469a4e6cbab0c2e0bfc49e827d1282135424a8325119e20f45268e9d08d6253403e8b06919f185c17f827d128224f424a88ce867f185c17f827d12820d647fa837d06f2253446f809b07b6220419f913508ee24fc0b684d31482308c41a48df8c2e0bfc1be894d04fa0d644a0893d1546125436d8853153a233e60b8ba30b3622b62d189431176252219fc61705fe0df44a6837906b209f44a088ad110202a449f848f119e21ba13ec185095a273413e8bab19ae3fd213ec029139a185c17f827d0e1a25242d184ad03de2534192818500f224f45068a15127e28bc7fa87fb0ef214e441e884314ea2f2c19f8095087a36dc66c90df0d9e425a19fc4d3067e276446f8942945f114427e8560942b14cc506c61705fe09f438689490b46031444249cd8c2e0bfc13e870d1292168c062852711ca2212258c4df09612216014893d0ff61de441d8a4515c62d6a13ec61705fe12b40f7894d064a06144e6852711ca24f413e894908ae3b643fd8a0d07b20f4c14f8389067e1bcc442893e941b134c1ac802f18561b6c31f88531b622a745d448e581362eac1bc900c84fb00a430b85a30cc2273417f8325095a07bc4a6818500f209f47fa836d08a2425c2b484fd127e2eb43fd86a684fb239491a92f107a609f40b48ee9086214ec6208568939b12b40c28079064a159c89284511fea4ca2473c83d0ef123961ec825325e123560b485408c2f01e448488d5121e122c30b48df83660b2a0f7c18500f20c9438281ef2661185e03c890911aa0c9430b88e5141a237c48f8b0705963f0c03e81a7008a2854353883d149a1b1c03c89cd11ce109421589130e0a4bfa50ac3250596069c03c8fc3008a2c1c03e891511aa243c2ce891b0c564c0436389cd1ac609a43e148df80f2239448488d5142a1f4441e885f0d4e237c521891091bf01e448789150b3a246c46f8a2e94873d9416b8826945f01e448786cf12160aa46044a1580f2242450a86cf143a242a50ac90f1d3a2442506c617064a27be04682cc939b244448788e71e9a11ac489891f09a64bf2473c90f1b0a2442472c617064a238e16588d7a5e60b3230bc079121223541b6890b0552185c7fa807906fa247c1ac83250d46235c4298a9d0d4e166c8e28cad122d235e1ee890f0db613a47a48913145e114425683f88c2f01e41be891f1fea0d64487891511ae246430b86a7107a29d436c86db2516237e26984e91226236e0c2931e8c2f24542cd859d1fbe246c32484530c2e36c246bc9151cf22e5246ac079064a129c04d811317562c1c48583591fea247c15483db08ee134c75448cfa02e1f42465ce210acd231e8e486eb053e3262461c2a10b6a449a45fc29f192d22ee8fe88b7a3f23ec2459caff14d522be191905690433ac40d78c9890070ae436d47fb891624f21d8c48714ce3b32134cae304d2291496986f2863f25444b08f4f12a507fe2cd8581138107964168ad081b717347bc4091931a046c4c7406b82f23174122406980da1ad2033c9dd226a1bba032c3c30093086c10e81c91f9d011e3018992805b00a46e4801e805727bc014c02b005200b402380491c020244459806911c616e403288b71496019c467936f0a5a37dc3f6406780d2238c04888b300ca22dc2dc8a4b0956230a032c091116601a4471806511760c7c0ee870b00d2238c04888b300ca22ec9878487119e48a40f24065812222cc03488e30b720194033833100d627345398e37115e121c9b780af05f23b543f8406b81b6239c04888b300d2238c2dc88c700d6232c36788bf1ad20d7c1c5885f11ca2bcc4578db3119d01ae15280db11ce0244459806911c616e403584df0fae22bc6d988cf1aee2d8206dc091116601a447185b901b63d8a0f2c06700d614b40ff8abc81b7024445980690662238a034c803005600b402380490052036c90780690b3a237c46b88c30b36079404888b30762239c150870d00a223a431f8e1f0be205f48ea8aa71bbe22ba1d8c02b005a011c024802901b6483c034859d11be1c0404888b30c2a230a0dfc499010631e2034c02b005a011c024802901b6483c0f286a9107a2aac03483b10d9206fc47347418c7e2832328c70d07aa1a740be8a4287631d0445d8a1d117d01a6015802d008e01240148e0100d2237c0488e95116501a60f2802b005a011c024802901b6483c3548843179601a403586750be6180c46d86c511cd036e46a81bd0e8222ec0f280911166036c45b82a511860ec4355883b108a279c55282e101521fec41088cf1c7a22ba1d8c8c311ae121c2458a1481b71a8c04888b30092011c01680290056036c461807922fe380206dc091116619440f280911166019403386ab108a)) (q (ReplayFast.packedGroup 6 0x231a128c52709a2358a106c11b062a07ac37f934d041a0942720c6ff1b5120862e38519150220826ffcf7d08f937de637847897432e844a14dc987c2297a6e1c5170c560f6c8ae4da195521bac64c829f16e135fe1be80570dd6145c02c432981360ca47d14c0587c230126bbc5c11acf0c448a3440d881a43c26abc02f08f935562df8eb09a8b02640a04cd9894e11da65bc47d23861622641c4290afe43c261cc6c912a5308e49289c5129d2e2699e8b88983f18fc2fb9160980b189c2c24bff83420a6c10a4bf5834648ca5f2c49311f92f5e24988fa975b04ac3f34ba9936624c417d894697133e5c4d94b738c0217fc5064135826a026419b92f085ef359c48e82f71295219e0d5886696b713644ca431f8fe20c7a5a8d18d08cd2d169008384966b3d6c479400d931225ec83987d711fa36cc19989af260e25ac6ea800d0d622cce258899e8c230c9c648800d079500a60148610964f00a483d4b03805235123dac0290f69120e014848295ff00a476240b3805202ca57ec0291e7905160148144833700a40cd4af98052437a458c02911611d2e014874a8e2300a43884ae780524562570c0291e7d2b5e0148b3495a300a47ff4abb80522eb255cc0291fb5053e014814e872b00a41ca4ab380523d7a533c02915cd292e0148e40948700a47504a2f8052370a3f3c0290fcd276e01489da8e6f00a439b4a1580523362389c0290e250136014804c8e7700a439d472d80521cb2397c0290e5d00d601480348e5700a439549ed805227b2506c02916e51cce014873291cb0bf448b48df834e31ba467c63522cd227e21c8540824f049c61e8881a4ca25a242ec4ad24f5185e17792ad05d511967be8be51f1d0b667be849f1a490a8e2998c0084fb227c4af42738b763bb2121c2731aad047635186ad139e246c50d89a281871a8c35581f52145006e061801b11020de45d5401b8186006c121827d064a031435189bd023a1aac41e883b149a1b2c15187db19822b8c52286a3137a0b644bb846513390b662968abd05b21212232c029193a1a8c4de80c5055613cc30b839119b2119239fc80b0bcd185e01486a3137a031415586f11ffe119639f8f5485471a8c4de86ab108a1fd441d883d14ea2a741518b750552185c23247b982de1b5a30bc35906da1b6c4b044658d5620f452691a6854729144bb89830a5e14b418f411d8d8e030e00d824304fa0a8c06186a3137a358c062811d0e061aac562883b108a29143fa86f307121b2442e895312a2397c4aa411d8d4626f46b182970d5620f441d8845153a1f6452287f50de621b41c984651322260c4ce84c3067e2be408e888288cb0c7c4bb8e9d13090c7e4368c9f08c9030e253809b1756030c7fa42a38036090c13e807905460de45d583250f720c7c1278ade8547006c6b1824304fa01e43518617115a26f43dc831f107a20ec1b682a30fb229141cc827306ae1b2407c829721861b3426187ff13150c7e6b183250d4622b44de883d107629d4522831f0d921ee64568d63005220ec52286a3137a2b14379886d0f72254a18fc6a30e1e2b14379838907a20d641b6831e8c2f129c04d8fb101870f6c23d401b848609f403c8185095a006c0f78a0d00861144061870d0c2e02542938fd70546239419288ad1076233c522836d17ea0f3a30bc0c30e1a07bc50684510822006c25681850a86090c13e8079064a0aac269850d084e22b4467861707f10b6e01482da8c2f0ce4456883d0fb229d42cd8617250a237a30bc02914f21b5c30b8d1d12ea3f6c08f84c28c2f29e4245861685b7122c78c40c383de28342288043003612b40c2824304fa01e419292ff0a1a030c97888ad06da233a061c1ef141a1144256818520ce0fe419281ef141a114497f850d030a12b42b384d304fa01e42cd85b30b7e0b6c03e80f102ce030c8cf4a0d895a3fd45d5801b030a150c121827d00f2283476c8c411f61283619288ad119e3dcc46fc029115a20ec5228843179620f453a8a4d193a237c24589cd122226444c6898720424074636877d0c0633643de8b73088237fa4e6c53304d1237e456883b148a260c4bf897512f21c7461886cd25dd233e41d8a45107a29d452681f3015203c403e88cf0462209c4ba48cf93ce291424588cf12a63d344b048cf805232741548d3b1e0614cc6ce8cd921be2632442c4df014107ce57189e71bae254c4a8848b1ec9006e00d86c7226642942a1824304fa01e4456883b148a1b3c64e81f285b730144bd41f3805222b441d8a4510862f2c41e8a75149a3c344b0890b12a225743be848b203a168c38989db0f82110463688de80370c9429d853d000a2214256818518d6006c29390a5048609f403c88ad1076291469d86f303e60db436584ca83e70e2445688430ee61b3c1e7890b12a2257414483fb0b460b6c0f948ad85821aa448785a312fd2216256818508ae319476c461780521aac41e8a4d203a3c62121c02904fa01e419289090c2e253445686a910762914571888514f20d645d588cf0a4e1bcc43687fb04862d7c3da48cf8052233c30b894d064a22b413e888514f20d645d5893d0d5220f453a86d7149a01e448482ab2266252430487fb1e32090e0148a7906c624f4354883d14ea1b5c121835910762b8c52288430ee61fec602901d16be01f46e189ed05a61bc44ed819104d9) (ReplayFast.packedGroup 6 0x6cc7d880410d4728c403b89ef078a49d21f4c4351ac61b3c01b85190e4a1e4c2a290bd07d235a442f8e0f226a3e846b186cf006e15140c945198a32151621a87931ac61c94367884b006e4cb43848cc3019510d621a83270a8a356c85f4545886a149c6b18519064e15148e292e122ce31bc193915f059e00bc2bf847c8a8b16ac367846e8a331e4c28c44359ac61e4c21a83311ed222441f245199ac62ac485e90bf1ac62edc1f4933d019614641a08327226a3cb41c48b148a3342f41f4933d10f511ce3bd89da886b1b3c99544338c7e19a21f4c52d132d0c761929272849734fc5e040e387c22efa070c09901c5030e06186a30496038411d80990d8a2aa44b689691da625ba125c01d0a1e4b7a074c2a704e1038636f80c3003a143c24386c70d8a11d421480e90c6e094c070813f97ae475c769849311fd03a622b8e5d1551038697f866701d210c446a40c3803a143c24386a31bb611d411d83e104be15e4722401d8d4626f44e1848f003a264c243904513290076247801d0342077c09f86a3114a0c1406181971d5a15d2061c24b1331007635189bd01c2030c18e84d31386121c00e83df0743332c31a431d8a322aa2061c6a3027e22940d08305091e26f44e1906d132616840cb8cf3018500760d086a3027e22942478993032e16843308305114e031489c8a79187a030c1b383650c1a210c39789ed0ee61e14391801c83cb16840cb81e481c31a8c45389bd063a023c35188a7137a026403e81a1027e229424789c301c2250415283a12522264a1d0c305032e296c0fa40e18d4604fc0d081df091e229c4e1899503aa03847ec83a108690c760d086a3027e229424789bd1386121c23b83df13260c360cb85a1060a15d44fe8d7a8343121c35189bd091e244c0d088a707d2270c219848f13861a8c4de8913114e0c7418640e3865e038a219c3db085f442c02243e9890e270c35189bd091e244c0d088a7004211e4047891313d60fa418ec89712250926769899883431a8c453832f0d46229c4e18021091e26f4243831d034201141ed8423112e100a0d0c48713861a8c4de88a7027e22942478545132a266414d80210b76411499b882911b2086c1ff8993128209240d08257037a11cc15282fb00d603cc00280a905c210043ca842f08662aac2f78d748a8b1a8c45389c30042121c2e68545252a06ea44bc5bb13290c7604c81391a5104fe24786a3114e270c09f8079122504fe35189bd114e270c0ef813f0d46229c00d89c2827f121c7bf8caf24c2026c70c913f112e11ec09f81a707b601120f7c0b913a9051e010831d03de011410d81c721ae051a10dc219049e086a0f7c3db088a100a050c70d08ae4bfc4ba8b81131e122c6cd89871b9e244426980a1060a24a40f78c4123fa3ec26e7c5bf23a9366e6cd814b1221366e0548b81131e2e8c41d8ae3090a149c899433b932224440ee898f0b421aec41e883b06660b544b28ae3148a29d40ee898f030a25d458484ad1db2149c269848b16be1f6c379886d0db60cec3da46bb92ea07743bc898e8667006c4b241dd83ba263435d8dce83bb198435d898503ba147c6cd41dd8666077432b4d9b8cc20ccc0ee865712ca19840ee83ca8517190c1454c15a21a113c22a935300090cce36686bb130a0ccc494851f0c222592199c98b0d7626141998c1513190cce199898703ba2444505cf1b0ff2282c7bb46bb812225d435d898d106e259235dc333130e3b144c8860303ba366c48886bb12523ba474b92dc9dd31aec4948333130e3b144c881dd1b362444366898b1dab42e484546bb931202444ba83270d753b1637f809112ea25946d289888d7722544b2409181221aec4c4919b12c91aee0ee809102360c8636486568123024449f8333130e077448889910d76263419086031b36393c49446bb8912150c6b1846313220a5c048893f0d7624a4758ce6316a11aee42589888643118c0ee83cb12c902464b2898906360c842db84630d76024405481dd1d431c245608c85879636f2048c8f70912150c6b18463173e1f445728a4d14ea1fc44308d7d021e02444c8829717b63d1476b8ab90db50246351809123d6169e362898a83bb169c19886ff03ba26222d3cc850b4e0a5c64889648b4f169c4ba8c8586621a8c4b28c851cf5169e2d388f723e625922d3c5a712523a844c88fd313113aa659e87b89d43169c4948965153212ac4c28ea10666261c6b18989109626343d0c6030f421b5a750c487153225922d3c9650b9e169c4c883311ec5169e7ad87c710a6172c199898720622632199c3330dfe1c243858991131a26147508975052e169c75487971662121c49489651c8e23dc6b18f5b1cd21bbc52686658fde1992754c3331d421c2475445a79d620ccc37f870b1d420a5c4c887091ac625941e585c3119a06c41ac8ff51856169c99e4eb1806e0ccc37f870b1d420a5c4ba8985132224a461f8d6910a61f4442f87c71ac612247ad8b9f15e63aae4368b5f0e953aa61c289649d4326249a589649d37274c49f4dcf930a30565c08964866726242d58a6f1472211c17a83331d3624fc4948d63199a16540de88b9181a373c4308c149d372d644b248c7a09a26221e6c3cd118d397e2d48e10958f2b1c1f08058807301041f080391cb33c8423e4e4594be4b7a463c6250e0620e42d48a5f14da))) (q (q (ReplayFast.packedGroup 6 0x24ba258c1dd09be118c35884b110a61b5c30189430fae23ea258cae5062a1ad2195c06917021b3c0ee8db30a8e16dc9838b32862b14cc258429d95320f2a048c1ab195901a604880690656118c274924d0e8a172c2d8872503ba14ac14e80cb006e2f0c4268682853b0cac231809100d249342d8872503ba14ac8a184870b961c2418d84e924ba15340b69061053a1514538838923721bca14ec463012201a492685b10e4a07742e4831b0da62ec4167835900fa3d3c14e885281230cac2748e69065601a41f48091062a1d8c59d892f0cca118c3928aea8ec7118c39281dd05aa13a449785c309123e54436866510a61f1c572904316be02ca332cf4326a10c5618a8069012206e41cb8dbc862b118c034809103720c542db8dbd1bc21b3c0ee831b158202a4332933d11b91996034809103721b346de431580d2118c0dc831b0d7e121c51c8315070a1d8c75081dd01524cbc2c7431580d2118c04881b906360bac0ea86bf096a032c01b90d71ff9045e4148004812301a404881b900d20cac23184e90796378418a886110be1f1c53a86db06b2280c08b431588c60f2c048806907d20cac18a86f307122a1466f8a70862b0c5498e84b517662c6455b8a848123118c04883cb12d502461f4832b09d212244b591f311fa21f4195848900d213a48558389150a02a45f58b9e80d3118c195866501221b3c01b872500d2212c2e580ca80d30fa423180690656199404886cb0d9e00dc6f084e9181634f2332c32b00d213a4332846708c63782332c52b09d22f122e1d33d184e1ee228dc7970a9d01a628d84630b861c9419580690cca17242748a29168e032c01b8ac30d071b343dc451b865601a42e186650b92118c39281dd0da6146c27482e90e12270c2438c0b090e14ac27486ef0c7e1a0c14f83c7077647f402287a10be2165c911884d00fa1eec60e81408f4347b434a466588c61c940ee852b070a0f2c49786651666151a332c945054a13a470588fc8b8716dc19584e907d2225a034c5c308c60cac8f980690d9e00dc1f490890b9619944778daf1a811996274866512921e844a14665a43e34ea034d1f30b860cac23181dd0a56172c84480690dde4cf4366852b006e350469d894923ca250a034c46310c2217c5728a7500d237422e1c5cb1b060cac27482e90662121c1f489cb0b86302c3328b311a69170e23187250b861ac24e5c4630da620ac60d85c30cc920ae4158a2707ba3fd2332c8ed124247c43e88f508b8713a42e188ef1cd247c43328b828b8713a4758432b88c6259c4e589d506560e146c188f9140a170c4a082e9090e0fa45ea8ae31ea1170e4ea89671396118c7998384865727544b385c31396118c1e581b1065620ac6908ff493ab26544ea81dd139626644c983e9096127564e584630d9e26644c9860312ce0fa43b18dbf1282218442f8ae514ea3d4467b924f11f1272e4ca896713962d1c84349cb93aa07741f489670b922d1c5148a051e9a1f0c57189ca93ab118c1f489670d9e212c01b892b1ad21f445a39089139717245a388f917d249344a049c38e1238a2444c363145d1bf62958c531a7517562998bba891b1b24008447f80221b24008848d006e175437e89690d8e077408d86c5267a2364299893b07161be443086c703ba14cc4448ae52132121c664897b0a1e11fc6e4847491b34d3c2d58a731bc91bf6008848d0baa1bf451c8dd52049175636381dd0d8a00dc46c91c10baa45e44e145d5a3823a8c193856b11121bf408d81eb24de1754998931d0ab2446c97e49c38b36046c99e80370a6615ac5668bbb071647fa46cc03702361b1437e896f124a25b415388d5189a243246aca7f12d511fe37e847f0a1e1284375857908e9222637e8735895e3642246c01108d212ac8744469895649542e785c30ed6046c3b086c5128a267c48b89ab125e11a44d4401191121cd44d7884b126e25cc2e489830022269c5a389051702267486088d5123e1234926894c891b123460088b091ab172c444c8d50e6a2224367897311b20f2c5f848d9992225ca46ac73511121b3c01b8973002243043b18d8f12991d8e36787631909222639a89731306367444485cf1922267414b89af112f337473486ee911326bc39a8973079624dc4c18897120a020c4dc85b719ba1cd44c1848d1b3a07744b980110dde237444480af0956035c4a648978e6a25cc0ee8983135e16dc6d9899d052e39a466e8e668fa721b44ed47638d961d8a3cbca1522911cd639a883712e51cd64d7873516b225ca3c9cc0f1bad1cd68608735120a313c4a680af133a12443e98c4f129a26e44ce8bb515e626d436689608ef7110401a87c08e47129473d45bd8c7e00ee5228e66802325cc008803b095616f201dc9af0022212c49b877b13061c8c4a6899d218248ec01d8b47120a4c544e58e628077172c008c77b0e4625342e183851b0624140578011133a00ec3e88ae5149a218455e8f6716621b3c9a4477ba69626ba391c9af06361d147d0889507090ba6174879716891a8e52c8c928b8b09ec94145458312076a066c0cd07a514663138e76886b01147fa813d05990fa636985270f2610d42a285191ac61c9436785ab107e0fa4721832714de471435f85c5070a12d4391933b14ae47ec21586a309a11c8e39285ab064e1afc53786cf163612d48e284d11ede) (ReplayFast.packedGroup 6 0xf520fcc6d10e1e13446a5859503f20f4a2e8c4d30a0e358c72889eb1c461b5a1d1cd3f0d5507ee09a85ad07be161c5678669206a19e40fd42e79c3e378a172c13b005e088a09ac5ad07be161c09a8189144904d617281350b5a3c5c25383df1bda2b3c31a809d08fa04cc2e886130c4a4a2433b807b0da203041cd837685cb16b456781350c2618d431283df251220041738ded013a174423e86d1026619dc1bb82e50746387c75b4677a48608b2173c5ad159e04d431a83df03aa2c8c75b8fd9000a0e740bb86770cf634dc6ab83d4826b16b41ef9289159e0b9c5408c9908fa024c5e385ad1e2e129456782e715020f7c9448c9908fa18bc2c3809d105e1b7c09a42e78b5a3c5c2538023094a414c1ef92890b0e2b3c4fe81ab14720fc4387809d08fa00bc09c8133059a01ec44982e7209240041ea4a398b5a0f7c2c381ab25122b3c7e5820693fb16b478b84a700460f7c9448587159e4b646f688931f9647ec72c48938b5a414c1ef8acf0b26194c8ef83fc8f9347143e448018b5a16541ef92890b5a161c56781cf03aa4b643e4cc6f0ec3355c16646b387121bc431f8de28d471aac41e8a4d0356160c2f8846d0f2201f41ac8be68b3f0c8c7e44575834a16bc5fc441982ce466219ac6830f690cb654e8683063d0cae150841900b1048e15083d114ca3de40ae8e1e807b2514195893d001a11fc4a68123007a24848cd84b50ec100f6195893d001a11fc09188ef129a1b1c848833512920cb44848f5b0f9227f449d8575007a250a2bac59f18310cae19a894902460cb4011890912762d6444a8da512820c9c37f8921230a253419589430d9a167c76a8946866b046c4a6800d19fa24f2196c945065a48c44a6432d9276003449e83310e45048e19691b702450cb649d832d0d66224c4a2432d865a24ea091c9450246224c49d432d9c5e2512091c32d12420cd4484893d001a253408d8123127600f44a181971292167c2ba893d001a11fc84889410d462002091c93d001a0cd423f832d12421b3c0918938940b1fc44298861193e152c36b86db1dae105455c49eb9376253496a890493ab18d444549cb89c627b246cc1dd131e2f4c4ba40dd80de0d5a029c44f08aa1c348bb8ff514ca05740c1805301b923566b482fb258910ee689864d111610ec02240638c16018c36c4897830a0c4c1b6839707a61c34123487d907a35a455d89288faf23dc4a9830104211e8636689a88dcb121c372476391d2212425c440f853e39d2201c73b0f09040e22b849f0e02143c2b481030d8a460c0c18045081e370a0d7c5bf07be127c22b86b5080606bc01147359502026423d46b5893e1ac67be8e928397051c0e580048d1b0cbc6544683908a1fd441d8a451eb919961878455089e0e7492b44af893238fa131d1610c7e098c0c284af0b6225aa131c6830dc64584381863f0cca458408d86830d1a18fc37182630d621ad449781230d92256235ac325086a2eac37d46b1a2c21a0c31f86e309a61c0c28b84230d2a166c8b0811b229d1a3637191610c7e0df452f8373125e108c2898959225e265415091d28d0745848c1811b135a1c0c34189170d1a297c02286eb0be218944cf88b51f8624ba346d1610e0618ac375837d06e624bc4ac91d3132a06142578c8c8d074584381863f05420cbc8c48a5f0c56199606d896a8b63115c76c8509a16e325a257c4ad12d511861509168885f061428784a3147e460c21743eb879e1a341e942638e06098c94d850883e31c342e082a1243a3de20e1c4ed03850786006897a81a32c6488c406991f608444a1400d801a03440348463064e11843858cc903e2211c39281dd03c2214c4268ae5148a14cc7b28827110e42620f0c463001a0c9c034870b03e2211c39281dd1e9e0d64231800d00d20c9c38581f1108e1c940ee80d108c2332429981e10f8e2b947a69355213107c60f88069001a03442308cc9095e0fac0ee84df167a3ad4301896e87d712bc365933d08c61b3c01b800d00d21c2c3928a7f23820fac2cd8461064e12bc06886d302de18cc2d88c772482064416583591fea1b644268a450cca294c2028447228119964ee893a8b63118c3678037001a01a4385872514fe0344230886113ba24ec59c8d388a8b4d7c41344b180762132257c00d109612c21f1c13d0ad10a760bd80b901e907c60688968801b1a0c0f881dd09be0f8c00680d10cca077426f87b9187e4d420f8c4af03e201a423187250b620a72257c1f1095e15143678dbc8a8b003406883e303e201a40ee896f249625a430192230e16121c51a44b181a225aa257c0d103e206e44b543e380d207c42578a9483e301a4385873500d21c2c06888d503e200343418193006e1b3c25841f181a207c44298739243624ea0f8c00d01a20f8c0ee84df0f7207c44b543e3801a118c034870b0e4a1b3c2d88d9f006e2dbc17a8e111cf205bc5b789c525b6360447641e189be361a006c1e10d620f8c06884630a8a0344492806908c61b4c00689448d63375414e80688d070344492466590a61f1c59a43e381a2118c39285ab03c20f8c06884630e4a07842a2c5ab1bc90ba62d588d9053b1c2c51c41e1a69e01a2068c06909560ba40348b8108c601a4255829d03c21c2c64880d10657064c01b41e180d212ac23186cf17020a74385832b01a2078425840d181a2)) (q (ReplayFast.packedGroup 6 0xc3c1ce83cf23c2056c88c418f861e063c70c8f7b05960bc48818c6e85e30bc4286830f1bee062430b418f861e063c0118ff505e220c44b2418f86f23df47fa81850136128c616847707b6345a050c1dd131e0bd40f783a3014225d40c7891106120bfc47b893f030a026c2519261259a30b47bd82551f02345c7fa8f7d192a0b9622892fe831f07bc1d180a112ea07744c7818f127e0c04172418f940607bc1d180a112ea0bd42a980590a1a37dc5fa81a3038e0b2c2c88ac71dd6063c14a8ff08b2307bc35d81dd131e0e8c050897500b2280c2868df705ea068c16583590db2214c54e855311ee16448108e7094070e8c05082f112e91aee2c8898d03de02844ba86030bea261c563898a8b2307bc1d180a112ea0bd40ee898f067623dc1808309127e24440e982f1893e25920e9c0590a1a199419d870d191a157c0be81d3075637dc0e380bd05e1074e02c82a107a20e740e98c2e867706142518a3f1fea2eaa172c55311ed02860f781dd131e028449f8301041502860ee898f0eca0cec4c380a106120b92050c8f712ca07bc1d187650676261c2c8895308c60bd43f985990d7620f441d8a4d14ea29145718b5f014226344feceff142a2be2050c18508c6236c05084d3140646723b2c1dd0916263a19dc59112a60e8c0f781dd131e0cec18489110eca263438682a10cca27f42cd869d0eeb1dd44c449fd92220e8c0f782f503ba263c353877113e701444b247718c7e1dc23b2c9110ad60aac0ee898f0cc216744ec86a709e213cc41e8a751be2262480f819b073e3e4c139896486771b4c2c8895308c60e8c0f781dd131e23dc3b28911174620f441d8a75148a2b8c19d87b3931a3bfc57c8b5f14290cee386833a8ecb23dc3b281ee8b2307bc1d1859103ba263c3d988f7060224fc43a89888f6707bc1d185910ecb01e44b2459183ba263c488830905fe23dc44b893e874716444c381ef074607744c7891106121ac44ba86d3052e261424a85a116951ac648881dd131e261c2d088f7130a044c5d589531fea10446b1801d0d4e20f441d8a9d14ea291464f91711a0a21b4015459183ba263c1d18911061223dc4c281ef05ea16441ac85990eca1ac44ba4765892a13a48644599922207744fe898e8b2307bc0ee898f0746244418488f705ea238a1d1c1ef074624fc2c8896487470e8c78a8986874707bc17a81dd131e15ac1d1902112ca26242c887b3127d16460ee898f060201e447b43a3930a07741d18975131e1254353883d0da60a5c4f943a392ca07bc0ee82f5131e01e447b8301127e0e8c4c687b313110e8e0ee898f03de01e447b8301127e16444c389850936198481086a70c0620f45558a750db20d64623909e83df07744c78929060a0bec183891111ee0e8c2cc893f12ca072c2dd89888397129c07081ef039600840a392028397129c2e681ca83df05e40f74599874607744c7830711ee0bec49f830512220bd43b28598856f15c415b86d88b33217c2cc8989039e2594473c4a3030a00842dd80e119ae086c02245998a4e1bbc31f859913110e8e4ba81dd131e0bec49f830512220e8c4c2898910ea39b44a943a383ba263c245830711ee0bec49f830512220bd44738a27107a0e8c3534a2785ea07744c7830512220bec49f87659ad2254c1cb876491cf07744c7907905421c341cb839d12a643cc6b4859b11cd289615093028fef1f1c39c82af1e5517a60ee898f12221fdc47b85e905ea0c1449486b112ea1de44fec59b0b46263445d89648d63498425389648bd307744c782c10bd109e60ee898f0d560b04243801d12ea1ac44b2415f91261a7c34a8279087200140af81690a4e18fc615835903ba263c1e982f5058225d48368964912716fc4b2485192ea2eac47b48018b8e3c5a3b2cca713111b7e0ee801d131d19de4e882c1130e17a64c48965027225d22e8c45712c90e8e78a902085cb3c54488419f83ba263c4c687910be21b4c0cf856b10a22624324824192ca16cc22b870d0d29067e120872f0eca067a125c1dd131e1264105c33311ed021e2368ee1010d082680e802a83f70a946b941f9865e022c07641398b5a2b3c2f890531e2e121c25284a7026a26fc0fc861b1c7607ec049822302720e242e841398b5a2b3c09a81f91c760b94309861b07be3c5c25290530b0e1c3c4df8093044604e410441fb83f204d42d68acf0bd217da0fcc135137e0f7c51385ad1e2e129c252848720a6161c0c89289159e17c40fd8fcb044601f476e81f90126396c90b825b04a2082c5bc820f06b20e8c4dd824b126d0e8e36c884d148a1bbc5c48d3f0f21083e33b8356841716b478b84a507be04d45139289159e07ec7e58223137e024c12d81f9242e1b3c82984a71dba094424385f107121bcc430885f181a2a7453a820b21d617dc8ab86d70746357a105c5ad1e2e129482981fb07be4a2409a8acf1f96088c4df809304b6485c2538a271dba09441c486f310c2303438780450b0e17c402e8cd3030e3e84107820b22ae2cac4ff41f9826a16b456783df251207ec7e58223137e024c0fc85ad1d5e3c5c25383df026a289c567928903f63f2c1118edd242e096c26886d083f304d42d68acf07be4a240fd8fcb044626fc04985ad1e2e129c1ef8135144e2b3c94481fb1f96088c76e84a520a6161c90b825b070e07e2104c3d30412) (ReplayFast.packedGroup 6 0x26340ee898f0d5220ec1dbca451e5a169a1dac0c3131a0e240198929076a264476486c90c82254c37882a70326262443085f7209a303457a893e876b030c4c683b5076e0e240198929031e0a6c4c485f7127e17a44308a9d04f117a615281dd131e1df437985270ace15942438f7d0d5625d441e883b14ea279c6ac8a011c2608220c7c1dd131e26344888657113a20ec52286f10d9a4d0a09ac1dd131e00cc0c789288187030c29382a112220e24019892903ba263c09a8987031f2a3c9ad41358de6291c2f440c38542244414f83b5076e07744c780331252159c2b2848709a63df46148974815b24fc0ee898f0e5223da019c033131a1c3406180a103ba263c0c7893f0cca04d435480ad05421aec34e86858b6a2622056c0ad1311067e6368208815b030c0c7893f074625d43b2847711ee24440ee898f014204d4354883b15c629144218773107a29d45268aab00660aac3428987015a31b480e819f03da3e341048ad722e21ed20cfc0a1033e2f242b74685831e24fc06181dd131e028409a86a910762914019898d12ca0c3c35991fd24ad04d6019898d061e07744c78135122216844b28989130e092e8fe82e7073e495a09ac033131a0a843ba8134831f00cc4c680c3014207744c782d5031e218454e86ab049625d419d8ddf11ed15ce0ee898f0b4225944c48139130d063e019898d0e1a063c31f86ef0de22774293838912a60db437185730d82262433d8ef11c3d15ce019898d0e1a07744c780c3031e18fc4ee89530dde149c05086a9107a29d42b981f3187a05f43428bde8dc70a8419183d08d83166c1b68033131a1c3406186d303ba263c48885a112ca26244c384571c3e1924567817d23fa160c8fc85650a4606ac084820e8d770c8c3b8457383ba263c06180a10d5220f45268033131a063c31f86ef0a4e277438682ab12ca115c0f9817d0aca159c269849f0db625d480e82da83e7387c4c4418f806626340f985d103ba263c06180a1031e1aa441d8033131a20f453a86bb253a166419c870d0d3a44342f88c3d0db215cc44989868ae704ac55582ab0ae608fc20b8ae08d770d647fa86d908aa17c488641f383e62592351c60d13d907ce0ee898f018602840c786a9107600cc4c682d50036166419c845715c620f4555870d03e60dde34a83698b6626220f9c1dd131e0b5400d88f7092600cc4c682a112220a7c06180a1055617c461e879109a604ac0f980451a2618d4208898b130e2b840ca8f8c83e7115c62187e2831f0b54019898d0e1a030c05081dd131e166c09a82a1053224442d089651312261c00d8457027245fc34a91fd12ea1aac66686350c263fd441d81f30d46340c0848d11075e0dda09ac59b006626346598964806700cc0c7893f03ba263c06180a1131207a4354883b13ce291441e8a7506720aa46eb85991c2602a41928185160a27f44ba403383ba263c06180a1131207a4354883b148a063c49f877d10862f2c41e8a750556150c4a98c9d142a1ebc3de8135187a1b64095836900663eb209ac1dd131e030c050898903d21aa441d8a45031e24fc3be8c9d142a20f453a8a4d0c06182c3048987141a2cc435d8975026a259235dc76518d9063e0c7816112a5063e0ee898f018602844c481e90d5220ec52286bb0de614e433080c303ba263c4c486bb014207a4354883b148a1bc49a1863f067220f453a89fd12ea063c80f8f410bd6406c02c8553073e101c05e80431e4a17ba0f4c66103ba263c0f490208d7707744c780a107120e3c80f8911074622744ba883d1076163653a8a4513f907a60ee898f0b4624444b281a7864620aa061c9910d8a262c35d8987018607744c781a70f1e3daa0d3c0c31322069c0f5893f0d76261c362898b06fa07744c7824b12ea0c7447b83011da5030e4c881a703d624fc35d898703ba263c1be898d260223dc79a82cb06020c8c48881e9018642320f4c6c912a607748b7898e834f264435d89870d8a262c382837d03ba263c0c886c10dd607a464b8975049e06b40d387651f3226349808777127e0c3c3328b19216e1a7c177858d1ee91b0635d8191130e1b144c581dd131e1b8c12b86c1131a18dc7cc8429090e1d9423a89748d83095c35d93010d821ddc88d8f81127e0c3c30b477783221aec4c3837d03ba263c98086c911ee254c18086c112221ddc3d9c9e704211dde2d087f91076286c2b885f121aa4232360c37d22da06b436046bb8e0a0df40ee898f0d921aec0d981b1192e1ac448892fd0082060c3128fb1246a263417a830f127e166441d889c8d771b241be81dd131e3cd40f582cb1c5a24fc191832512ea244447b8599107612ba358c045192e1dda2ccc9e703ba1f5c4c7459183ba263c05086ab153a1b4c4c2829714090586366816088ef25940ee898f01420e8c4ba87650d5620f453a847717e607744c780a1074625d43b286ab107a293423b846b00fa3dea23bc1dd131e02841d189750eca1aac41d8ae3148a20f453a86d309a60a5c44b88db0f66254a1d1c30f014207744c78d53031e0e8c47b86b1175649842cc840d06b2129c1f0927714f10e8e4b2830f07460b3c637830f018a185c0ea8988874707744c780a1031e261424d86ab107a29d41d18f7b06b23fd436d83db1d110e8e0ee898f0142063c4c2849b0d5620ec522830f18de062455b82ea85e3)))) (q (q (q (ReplayFast.packedGroup 6 0xda60ee898f006624a44b288e912220c14061863f06d244ca2aac97503ba263c60388f68a4307744c78033125225944748911060a1aa2073c98901ce07744c78033125225944748911060a115c38680c30c7e387c0be856506d3149c6fe40e792ca115c38692ff11ee23a448880c30c7e00cc49481dd131e15cc4c489751c3e12640be856501ce2d72081c1dd131e00cc494896511d2244418284570e1a0da48c186eb25fe0d641b9838111ee040c4a98975054e12645a18aad107a1ab450d859b04b6261a1b4c96508ae1c3464b829f06d21a7a1dbc16907490dfe3868d151c890dde150874e826b0a9478140c3818604d44c4424188ae16fc34a4135826a09044c641ef901629145718a0d13da2d7c56889db0de2099c2f140c3818604d44c6870d03de0ddc31a818307aa1a242c7898886ef261c4b2837f026a263438680331252115c0288911032e0edc41e8377080717c437443b7806624a40ee935b131d0dfe09a898d03ba263c2d0840283df04d44c685d103de26440508135131a1c340ee898f006624a41bf85f1005e0edc4c3863503060dc42b48953090e3c721dbc135131a0edc201c9f312210ede09a898d03de2644050870d03ba263c01989290b42065c374883d0d5a121c2498569030a23da1bfc359026a26340f7899101421c340ee898f006624a434a869b0b360a841e0891114f2134c2b48487112643344c341ef826a26340f789870c4a224c67141ef818604d44c681fd0e1a0dfc1db81ef0aaa1a3c1ea43b786fe04d44c6870d018607744c780331252142437585f11552060c1e983d50ad20bd4150848712220ed650d85a10a410dfe09a898d0e1a07744c7803312520d641b98a5f12a6144c22a862b1b621a6c2cd82a1078224442b48305032e121c51186ac83fb1c340fe8a5f0a261154315856507821a6a0fec70d033a07bc554868f0f3907be22a870d19c639143498e98833b1c3428486eb0fc62aa209ac37f13221b240ce837f13221c140f78033125207744c78305060e244447b8277026906764a98661006624a40c985e9062e24fc0ef83b512a60dfc4c887050cc207744c780331252100c0ce838b2042297c0fe83b68bd3077c0198929076a0dfc4c887050186063c0ce893f0b3217dc4c44599931607744c78ed3130d06764a982a7131619840ee898f26860e2c70786f70f5e218442f83590f162a743d382bb13a206721dac37f0769100e0ee898f05ea0c5c19786a9127e166441d437f880600cc1bf445b8dde1bc422d89ed14ce1efc77e8e8688b707744c7866109e2104c4ba866b131217a481044038cc200cc494898b0bea116c9a1883d107629d44058a451ab233fc6288f2d0ffe0d9c2f1826714ce13c44ba896509a6127c4c581dd131e02840f78661006624a42a1845b268620f441d898914ea291462887ff0a4e15840c2840308c62c9c46989870bd304e44b2440391b223da1bfc37f08b507be0f789910806116e05086610d09100e0f781dd131e2644050843d0cc200cc494883d108620ec53a8bcb148a356422d898b268617d479687ff0ce23fbc130c15704c2100c9ac445b83de2644019837f90fa09e6366895283df00cc49481ef127e07744c782fb018609e43bb81dd131e1c1421e866108b60f540c1855b008a1bac311863113164d0c469898684f3198421e81ef03ba263c13c8033125224fc17d870501861ddc22d86b3031e07f60fe88c684f300cc19041ef8cc200cc19080c3062e1dd40c7c70514be36d41e881832449030e0ee898f006624a406181ef05f60c141838991127e244447b8705073a09dc0c7813484ef1c142878515192e144c1bf8f58826b4bfc4b240c381861dc40618135132200cc330898904f221f44a9818f0d75030e2f481350186263413b868584f226222f4c135132200cc494870d131a262413c883d10fa254c1cb8ee3127d09e64c681dd131e1aa444e86ab0b364084488848712ca09e482291dd211909de0ee898f13220e240198929107621f452289e712a61bcc1cb8527127e2e2c66681850aca17a42b384a31881030e0ee898f026a26440618389006624a4886869d0be2166c61e86a909a620f441d8a75148a279c96e86f3072e149c49f856517160614666413581860e2438282770f1e2634886869d0a12189455489870fc6149c09a868512211e3e13b80c3071207744c7878f076f07744c786610e0a26241db883b0d52227435590211222121c4b29169208a42323d7c1dd131e010428986eb0c422a044c589871e5a291c4e8478f8e0a0e2452f83ab0a2615a42b284870a4e2a4213bc389031e0e7449f82770eef297c3bac45112c909de382845b04ee1dc62e8898c88b7144c21286ea84ef198422d827713111aee1cc90d284ef07744c7803312520a9421e85a70c82234c37b88ab130d063e2258964818707744c780c30ba21aec13b8389006624a44c4818f0bee24fc4b2844b027200144ba839b11aa254a360c60900551aee061843d04ee07744c7803312521acc150844f08ae2444002888107362a5c4a946b3930e0a240ee898f131a40843548843179619d4339860326860ed6362899081870a241c481dd131e00cc49480c3131a0ed44c390210d66264430189d1107a210c41d8a75155a2f2c52289e725ba19d41cb893f1862356452482a50fd63c0c209802a8d67) (ReplayFast.packedGroup 6 0x544c780a104c21aac41d8a4508b600544c281dd03d226444c780a104c21aac41e8a75015a24a413c8d0f1316070c15f80350f82057c4f688450fea20ec52289db0a6244f223bc53123521bba22dcd6310d90e8e0cb81ec84f302b449481e9132207744c780a104c21aac41e8d6904f1057e00a8d6303d22644056892903ba00544c780a113120984355883d130a35a44a9883b148a0e8c6838683127e0a5c43a8965122204e40af89868747077400a81e91322263c05082610d5620ec522886d015a24a441e8a751ab2261468788450fea0e8c74889ed09da152a1d1c1e9132207744c780a104c21aac41d8a450fa5082e41e883b14ea291439986ee83d326240ee898f015a24a4130820b03d20c1448881cf0746218454e86a71f4e3e841ce90211fb225921d1c989002a2614199cabd06530e247d3427790da07ce5af87b483d307744c782610d5620ec52281f303d226343ff85a683d3082c4c480ad002a1b2481681e8841709840f981dd131e02b4494893f05f62b1461c41f3802a358a0f4c0cb12a5030e1b682d1059a0c8c0db40ad815a262c061899103d2082c0f9893e83d3030c4c8898903d20e8c80f838904ed07a606189890652263400a898503ba263c4c880a103d21aa454e82ab12ea0a5c3b28d6314090ca64c480c3132202b44c582ab002a077458583a308ee133c6b185908187169c056c0c303ba263c00a8985015a1b244a98329127e0ccc47b8ccd06021e4a194c98903d22634381837d0b3600540ee898f061e274c48885730b42259437d89870c4a47f421a86ea815b26240ee898f002a0074155898513220284355883b148a02b46b18abd0b220e2480f83a2815b0ccc0ee898f002a00744c880a10d5620ec5718d630159030e0ee898f002a00742ee82ab130a030c4c386a7107a2aac53a8329132202843dc8b951f1a159c2aa84ef06b2064457090ef143a24fa194c1dd131e030c4c38015003a1a9c42287f5107629142ee898506fa0ca40f581911f262c0438185f10dd6358c2698abd106a0e240b68a8a865324fc0ee898f002a00743648953055237ba061c0c3127e07744c78015003a177415589850a5a0ca44c880a1030216449a18d7707450ca600a89850a5a0df4194883b148a2ed4377898d08662622194c1dd131e1de41948850818707744c78015003a261422d89530a5a2bcc4308ae5153a2fa43bc86af11ee25d417f80c288b7116c364899088b70b540ee898f12ca006c47b801508b620ec5718d630e51159e300823f0f21155627685ff187914d630083610f21148656889dc86670774199898e841700544c281dd131e126c105445b83ba263c05086a8865300544c281dd131e126c3534321861e0baa13bc0a1002a26140ee898f003a1d420f9c1f304f1098600a86de83e70aa41c580a103ba263c00a8985158a31cc3558531107629144f38f0315fe2b5a0afc19720c9039e251831324c1030e19489108067115c2df869c802b030c00a81f301ce26340ee898f0186005421c85270c7e00cc4948fd7113e19743778861153a19dc0ee898f05f60c14183893f1222098447b41038632027a071c0430082128c80940158066030c073898d002a264408185f5131618fc050898d03ba263c49486cd12a6195c6b4887d10be1aa44ee859b1d36262200ac15f01ce26340ee898f006624a43828015030a23dc18382770dd639141ac837312a60a9c79789750d8a038c2cc427783ba263c0198929002a061447b830709a6143c2908974802b039c0198321002a07744c780331252116c269850f04ee25d447b85219f12322222dc70502be39143ba8564802b1c140af80e7018600cc49481dd131e0bec1828307127e244447b906304ee39142b28447002a0e7432e8261839e40ea0afc1dd131e00cc49485f102062644382815f08b60c14183891111ee061413b8563095a25920afc5f102062644073898d03ba263c061863f006624a441e88431076057c5558bcb148a060c3108a811316261c8108f1b0ffe3cb432c82610cd9116e2f881031322039c0ee898f0d521aac8108487163e2a020afc5f10206264438280e7131a07744c780c30c7e210c41d8bcb148a116c2b2843d0cd640840af898888b71c14073898d0a2a325c31092c913160ec61c48f2c82bf039c061863f00661b244a9865713ba3e8449f410381ce26340ee898f018618fc01989290a86028408185a3204224444b289891f4204e449f8975054a057c160848b030a12b40108e3d065e31ac41d87910152050c4f3836706ca2164104415f927e02840ee898f229607ea081c0a103ba263c61e86a9107a210c41d8a75179629146ac86d906ce116a073c0c301ce0da44c8815f09a6028438681dd131e040c29a43698cf219ec386862b1552297c28a818307aa15940f9c28502d210e4002415f8142030c07386790cf617c438681dd131e1b5c4298a9d0d56121c081856925c6159c0178e2107aa0a140024103818605f40f940e78e1a030c019892903ba263c4b288e912220c1407384d306d215cc4c489751c3e05f4081912507623e243e2410383ba263c081899101862594474891106d216844c380e709a6115c386863f0a4e1bbc523815e86d3039c26981031322259422b870d006624a4290883d14ea35a44a983690aaa3df414f86d70d3e16fc2e8c6cd02dd)) (q (ReplayFast.packedGroup 6 0x1c4c40f4037894e2722008c37d07062882006c0cd07ad000e5b886ea800300f44b58001006e00f405e800312c6003423f80112462032a05ec003007a258c0068011023611fc37f83271f3e2abc1be896b0b724cc425a80eb059900f6001803d01ae02f40c68001006e0784369847f0195063606b83cb0b92493206bc0bd0b9e28ec0f040bd8b6e02f442589d3079502f618d8fed002200342db80bd12ee000401b8927019635a40e7885f156e2c8205ec4ab01ad00f60018001007a02f40c68011001a06e46488b810c2245420dcc003001a000401b83e912ee2bcc4308ae5246e34aa0c6c001006e1dac918919b019502f60f084690e4a358c1744003800200dc05e818d12ce000c3858a370a3e128401e86bd11e62dbc492838b05ea35a4739418d800206345ac889506620c9c995418d906e12940c680012361063635e870b132902f62a185c3063606e441b84a5111e2254874826b002a02f42468546817b150c1358015094a0c6c4478001006e1c8c44a8a35019620dc47e93450922185c0c4818d21e22ec402183ad05da02a405e88dd10824cf413d8d2484d7129418d888f000200dc3918895146a032c35f826b08de4d148848d330c2e06241d68bb0891b00442968001006e13644cf860300da0e162b3884d10be1eec55e820d89860d1c56a41b98b860c6c2a181b91c82372c51d820d12d6000401b8925054e046c4b786ff2462211c4868c4d12d106e62e1896b037225ac1c2848d0022170c18d8d5b0a5a150c0008037032624942d58969162e17a43e8885f157a48bc1c486cb150a3b9c00a45e98ace3ecc00a86cb12d916ae18d8d530b5610348b383e10f910e1600080371b520e148d545cb9ad2217c5c145c38a5a000401b803d0b860e2c379885f14ea35a42e58925070a25aa2e5d1b71c8200442a18001246e173c87e8bab04d60d6452080148b8700f42e185cb007a150c2f48001006e23f405788e50f2517a60008037112a0c9c06545cb807a170c00080370a5a243424686c28b87000401b852d06621c8c2468b9311e5169e09c8924891b124447944738a56363a174c00105d200da1c2cda70c090ba66c7803c82b314cc003c6cb0029000600086c9002200340038d0d12f501be4308b031705000636480110d9a001c0ac83e916760004430806f23ee00f214bcc630df1056623f800d0e16056405f83311e150566003847f00020564539859b00de1b3401e8917052e05bc727899e852f001c0ac870b14590566246847e80030004003892f08fe0034003851f12f500060008007125e1c242e5811b0022001c3668cb506da0c9c6388bdd145206448af816f1722166c4cf85710ff242b41c483d306ae056423940018d921b341c28cb5000206c41748f690029000600886cd000e0fa459d885f14ea0a5c19385c300021afa14bc00d0d9a1b3c4be829712e90006003801107d21b342cd89ab267a2cec2e1832710c62f2c08980230b4e22440b782e90c6619ac00a8001197d170e008800d000e49622d3c00712d516660c592b688e703ac8f0421f88e6087a246c00d000e25ea1c2c007125d0ba6366933d0022001c2b98994852f25fc3c48976800f01bc14b80070be20ba42d5923d19590ba600386cd02de1232003c38505d21b3400386c900221b3c2cc933d027200542b989668b33005408d801105d20e1441c85ab0272001c14b806f1fce358c2ca85c512ce13642cb884d1c461eec1c48c1d06ad0ba613c82e9000e0e142cc883712cd1666174811b002216462958c3485d31b24367800700220fa42c886cd267a0a5c03780150b861bbc9238cd510c21e944954007870a001c09c82e8800f1b341c28e330b220a5c03785990b3616dc003459994e60e122c8c5910a3e0e122c8c6c900220e1436683271ab64cf436780151a9a15ce29585671ba50a5e1c283310b9638dc36786cd267a0054243806f052e00f21c2c385001a12321c2c0bf0d9e01bc01e8963070a249c152857317022d1c6b2908919f639222b9c06f007a02fc4b18385124e0a94367890f0d9a25f400a897f189a25e47238b5911ea1b244bb86070022333c3c4438590960f2a1aac56710bd0a5e46e80af1d7509ee215841d0bdd01be367806f091905863668b3a80df00541c2816106360e5c7f2857313861b34037818d07d22cec42f8b5b15b901be18d82970ae605844e1838515823f94366933d072e09ec86b8015015201bc1ab88dd1cb60dbc372427b84f60d5411681db007e3f14454815b030d15ce14b82d51a3e05841c280150e3e265426c86cd0b85159e3ec8798893b2b944374161802a12740b044cf8272259a24ec6cd0636356c560933d176602a424e4161870a00540b088750636356c366933d099e266494f803b0ff1133e26c852b0b85127624388dc870b000c14bc6cd0d9e133c3648297002200341c28927093a0f2c4b143858d9e005426786c90022003468e82970ace25f4487857312fe1c744308c771e36403c1c282e912f515ce3648011001a12722b3c00d20d61276383849d12c50a5e008800d1a3a005414b906b178621343a287b88aab26545cf897a899f1b2426741e183c20042267c011001a02fa22dc52b04f31b3c00a4261806e257a0f4c2ef16c63dd20eecfb9231d057e43080ad953a028600e86aa810f1cac01ac743010d00560f4899103ba) (ReplayFast.packedGroup 6 0x141607d827b0be21b24237888920da035a1a5c34b04fa09e41a5849104fa0a9425c86c908de12ac26c831b0a563c2450244db8a562812262c4530a0912de2d480cc86970d2c237888901f609ec2628327096e3fd4263d1fd01ad1316250846f11120c6c07d827b095617c4153826104f2136429584c10fba1f643ef87c70fde217c42b8e030dde0cc4399906d09763c9a25bc0fb04f60c3c16581ab1ef60d2c237888925f20c3c1658f7b055612ac20691fd0976470c19884e9234e1f1c3118a048707396c560434b81f609ec25085f10d920984153832706fa12dc36383510dd61c0c2468b890ffe217c3ec873f0696131a1a8c1eb036606c40d591d1061e0df43708383086a000c2138e5b0b0207a417785a9200103ee2b585cf01f6227a1a4c6230de5053656886f0827b1c0c89140fb8c4617c4250856b0b9e17cc07d813d06920534193846307d21dfc3ea848501522bc46cc414d88c617f42fd84ab06a2131432283e90e7236e43d48a590faa39f424289ed145e276c0a68352898b0d441aec739101a179a1a8c4630bfa17ec255835107d236e452c8e7d145d0d462ef8bba8693363c248429786060c6a09ec0cd0ad60ce413e82a7064e118c255870306fa3dec18781eb0dd6048c25b86c709a604f462b84c90fa2010c7c08baf05dd03ee2b585f30b9e12842f883310e061b2413083490dd6326414f80fb04fa0a9c1938bab061e000a07dc56b0be60cc42e787030be2128406683490dd6326414f84d30d92098436384b70bfa17ec25580fb064e2eac00182f5061e12441c58297071618fc44a879515f503ee2b585f30b9e1c0c2f884a106921bac26983310d92098436384b70bfa17ec07d835d141a0d442ef84c515a228bc3f080fd0f5a0d4a1a8c6c904c21c0c37584d30d8e12dc1a8833d17750d4625085e71022130207dc7030be21bac64c829f0a2e134c36482610d8e12dc2fe85fb01f60d4425a819709b60aec5e1878689b70bd41e8838917750d4682d8bba81f7177c26292eb01f50d2636482610d8e12dc2fe85fb09560d641be8327054e0d242ef80fb0f561f7c26d40fb86a20d3407d8a2e89b719142fe85fb09b50d261538bbb1b721ce43ef880d0bce0d24263489f8d92098244ac7d90a56191426dc4c509b62252262c645098a03f407d802a912b131c4f680fd13b5224e546896e9123007411d80e72239223e946896e8be7128424685f304f5222625085f509191d462d38926835f06bc3a89290835f06bc35a86291aa921f62e3858490df137c62b485d99a6001242cc6c918a9214618b82a1189646b41eb484b9a7e212417b484793a6241a420c4911ac2098241bc33107d235bc25544158cda105433948318552053a149d3590525048e2da8122848f0e5c12346d18dee44b22a0c5ad117512f625e85408a4712f4368451d897a148a264c4bd0a39045625e8114802b132400a410b82160052281c5030029141e28380148a17142c00a4107820e0052086c10d002914f629e80148a7714ec00a45018a02005227fc4ff002913f627e801489f713ec00a4405880a0052204c40900291b1e36380148d0f198410b45d38d0e34b209ac2fb0269048e1918122877f129c2e94065877e0192123c319048d00662dd801890571b4c903481fa2e62b9a3fdc3611111074e19181d2828f129c0a347eb8e1a43ca27cc33909f11f5e2d9931a8fa7010498c47c9893241d23e0c70326091ebe7f5846e8f4b433c130479da4d211ba244c48913e11e66936846e8f271c8c84c420587d208123c7c49f153d0fe642e83f88e9b1d34066478b8e0a33b2052c5c7014906ee2dd81ba8f13447c2374777a25611ba081c39d0205038625380e08eeb16cc94a4771862247ba3b5c30f22311d963278f908ec700bc8aa4751894e2bda30ac7050c291d3e24f8cd68e8b171c8ee47438646413a395c49f106103be25180ee87df0fbc237472597ae09ea391cbe501991c7e3fd84908e27187c963470f961a1242385d0cb09191c266c983308e0f44e423746ffa4fa0c9a37dd2b104c11bde935846e8dd3382423746e59146035a36fd15b04f51b3e85983308d97425c13046c39d5a12aa35fcfdd08dd1af666d827a816f02dc25a42c99c3e0b22268c4d100291ace045858a874341b41ef84a707411a2670a90ba8d0b25346ca86d68cf31aac33bc945060223f2338c2eb061e0c5c065400180021d8a32ec00113d5195e0008ba885ef000417b463180023462311c001215109f6000827c83ff00040ff40b5800202d2005c001001518460008dea8c0b0004957423b800208ea2f4c0011d99176e000917e8bb300044e745cf8002499a2e4c0011dbd0f9e00083e68b8700047f445b9800241022dbc001226116ae000908c8a8f000488340278002009a28fc001114912ee0008d308973000445344b780022c4a259c001096512d6000891c895700044cd44a5800212da250c00113650cde0008336892300044a5448d800226da23fc0010e1d11be00089ba88d3000425d43e9800226f21e5c00109710eb60008cc4866300044c04327800224d218dc00112050ba600085d884f700044d2426b8002176a10bc0011381080e10b832f00490786436874a837324dc26c892a831b31bc6fb90d908f5046e249890481d7173410140d7800225c2066c001135902f622883fc807b))) (q (q (ReplayFast.packedGroup 6 0x20f441d8a75148a2cec860852d170a45aa1dec74d125d0eee250848d08de188c3e743b98b8e0f7c4e34387860e23f207ec5c7004200da07dc0010be6222423780fd01f617c406b80cd0b5a4b947d083dd113e0ce42f8854725ee325c722419d890e46f411d40bb8b66035a03bc043007e1472004c27904c10006000833101f6002428785cf035e035a004c0fb0e1a000419880bb1e22035a000c0bb01f61c3407e84630002002403b8565089e0e741e983190c2101de00085f101f61c3400486eb0b9e05f44084009800202ec07d800900ee156c0ce817d1c3e033203bc0fb0012325c14f80fd00021c341ea8077073903e6386869f0f06156c1dd400989a6000423180fb0e1a03f42f885cf08de033400485a91ec20e740be83d507a60a7c17a8319061e07f418d83270b5614cc7ad88bd0f8609843dd8bc7098603e410741fd89fa1404022400188c602ec07d870d0be200042278387045a0f9c2b285cf07560f0452f8acb03fa409c21b842c870f000403bc0cd001303ec227870d0be2193c28486950b52173a000c00101f60cc4004837d06f2173c35a80d680130cc42f880fb0012143c7be85cf019a095470d4009866200242f880fb01fa02ec03b8e450b9e03342d48e1b247a09547d081b480ef0e74386845520e215940fe807703b705f470f4009817603ec3868fe706de1434254800880ef0e7438681fd14be28cc32f845506fe076c1de82ea8003118c05d80fd01f617c4000832706fa19947fa85cf00ee08b6386856507ce0f0462d40778e1a109c5a784b715921a5414c865e80030d6407e80fb0be200041308fe706e6173c03b84b5045a0c6c00480830606134c2138f5b0f9a12dc53083b90b0908b608180cc80030aac07e839d017603ec38685f106720a9c71c87c30f0e000477a831b030a0c648bd9061053e00141c380b91a1605aa000c46306b21c3452f84550a2615942af818500020c6c5a184b4817703ec07e85f1045a02ec2e743bb873a0f5205dc3bb06361b2413086c704f61c3405d839d10a212f425a817d02ce2a2c176832705ea0a9c71c81970f0e0aec608835921aa0cc205dc31b0d920984386844f185e10e41508509096a4bf4375832706b238e40cb830301750eee36482610a4e1c3498081850632323c193878b20c20a9c7228005191a1f042438e4a86ef1c3422b85bf23fa1a7c45f8e44845b12dc11642f3890e32f411d422d81f603f42f8822d019909fe22784390d2908b63868f611d5e05f40b38a6919462de42eb8582827b115c06b4009801209e203bc70d06ed00262f8813d01fa173c07d80090e1a01dc7d085c10542312c99a41db85320a0c34d40779fce115403b90fb019901de7f384550e1a076c2b2817d078201da0edcfe7072e1c340ed83bb158234cc0b382258b523d820edc45515921a6c61785a90cbd002607d80fd0be204f42e783970e1a00241ea818302fa076c08a8357044a131a0edc3970e1a0f540be807703b612dc34b41db80be234413f82f31e1e0d5a03bc70d182a001432780cc801303ec07e85f1027a173c03b839705420a7c14c8009036a08b470d835703b6497a004c8ab03060a6403b83971176001408283570282166400485830b1211c434948bb889e1f8c7e680cc91570a7c263c4c7008901de1cb870d061e0db456f83d1059a06cc0d58299045a01dc1ab48a98d760f4a408c4b71021229e386853d114b05f430848a3889e14ec2b2434b866e0f4a08fc31b11b6035a07ec0fd04f203f408f834a912b351c00248119ec203322eac3911429047e07d888902de047c2f885d501991eb622b8c5a8bab16a47b0805b25ea386a290c5c10e1a0a840be8ac91ce9047e0b78811023e03321a9c3891091047e299833109be12442f892c3064e0a946c440fd81fa11bc2e785d504fa098424880fb094217c406685a91ec2050c35087390f5a218444a838b06a60d3408f852116e5041e08384d086bb0be418d40fd84fa098424884a106ba09ec363838b0e72218435087ad0bfa17ec44a8353069a047c07e852114190d7607d85d504fa098424884a10be2228c1ae88958e72218444a48a38c7e03342d48ce2912b177c4ee45d584fa0984248888908de1b1c5c4838b0ba9204640880d68d271c3414f86931efa35240c1856890cf2a1c2c9481181f617c424f84430b9e143c23a83db1c8907868fe91f91ff103ee0f080fb066220441f48c08902312ac27484d50d8e11ba406cd7917691f8601080d68fbb096c0fcc17f03f1080e15082031f0d1f566d684aa8f570f743d4cff51a0610320d4cfa10921062e70d85a90352062c9248045020a0d5a051c83901461cfe2d48e1b0cd33d1c65640a39fce386c2d483971f5e48f42cc83570146099e70f8668843f099c10f46e18b5e472a28bc13901ad03ee07d827b0a0b035c221c13901990d2e364846e8567110c2a541e181f609ec1a585050a2e098413e86e108de0cc41f484ab09d20a9c1938319055203148f482b30fa2341431181e109091b8613e8261054e0c9c2f3c31906fa235c0f54517869603ec13d851709220a94193836d064a15ae43389ee8a2f145c13c42b390c2217c3e38a7523d211ac36d82b3064d145e364850506620d2c1f4862305aa03142378e9d0fa2217c75584848a0b0d2c07d827b0a0a098413e82a706320c9c93084a701ad) (ReplayFast.packedGroup 6 0x1b3c1fb861b101a195a1fbc5430be211bc23f84e917b6213452283bb1c7605fc1fb86f31a760e24130837107a50fde2a18622814b1b940528119021a4ae400c830105f634fc0c785f105ee0384367849507ee186c49b84e917b6213442b8a450fea1df468388831d490fde0c78d3f014a0bdc07086cf004205fc08692b900320bec17a8657125e15d48f580a90d65029600c82fb1a7e0bdc49785af0dca00843a280a519a601120c7c10d00320bdc1fb8d3f05f624ac0c784011c76024c3724401807e43d20c7c2f505ee00641fb82fb125634fc0c2818f0cae38ec37280210b8e112c2568d291aba34020c7c6cf00320fdc17d82f505ee24ac0c789371a7e043495c85dd23f610042448045241a111c04a86e4891334fc17b87450dc9063e317818e8803149c29d84df0f9d0ff6251847487ef12ac00c832705f20c6c0c2805d05ee0bd43f08c6b095a035a1e1c6cd000e0984074c38b01d1063e02f805d17f6063a140c3810d1904362f8801905ee0bd415085c10c4a18d4313810d05020c9c25582f90fd60c6a140c2f70542006417a8d3f05f61fac495410d85ee0a8400c82811a7e0bec49b817f00be017400c82f50a5a0f0c42f8a750dae1b645ed84d306b21b3c6a283cf074a159c08643c3957a2bcc1c489231fce0f3a140c2f5064e11bc17c831b02fe1644140828387120e2c1e78fe704c10a062a186230de627fc42f835905720d7c53a848904c21b5c198810d09a6351200cc0190dc909ce1b78371202506261ac83c317be1b6a09dc83b148a14ac26c832c81eb1c3452f838106e62aa463f8455210a3f04974837e80d7149c265404981ea43942b14019892234fc17b82f5004200644a285bb00d60a041e0804880d7124469f806b05ee251489a801d0b7600641ac813b2572250449083070e8a04e436780f3129a2a8c3938c2b184a39a48e68643166d03ce1c0825a8033124469f801902fe05e417b802105ea10042488d3f00d6007400c817902764ae44a082f70dbe3dac41d8a45176a09cc32b4019928a062409d84911a7e01ac4a082f700420bd42dd82810e8a02942ba8139008a334c12d80f308fe00641e94281892234fc17b85bb027601ac01082f50502129c93c8c6a8503124469f806b05ee007409d92b912821b7c7b5883b15c61c3c17a82810d9d0626248813b257234fc035894105ee0bd407086cf092a062436f870f1ed620ec5718281973e02a4953858a831325142488d3f05ee0384367813b257201ac4a0802105ea15d404581f907ee02a48f580070cad04ee2488d3f00d60bdc010892105ea0a842e6821d0506062431a857f02761a3434583fc8277124469f806b05ee0a0c1d0892105ea062431285f10d0a214c572863502fe17cc09d858b015244d4242418987421d140e285cd104a0084150821d031217cc4a08fb50d321c0c21e844d08a6253455181bb008a0a040bf83cf06e224e489a8cee85070bdc2488d3f038a0bd42e680210542196c3a341c5904a17341508283038a193c0dd465b80421734938844d037625122f9c01d092116662e682a100be113494981c48a3b05e470f44018e8a171c0528045128a20a442e43f780d62504248892105ee0bd4694858b090e129c05486cf226a13545ce83f70fa225345268a75100611aa035c06b05ee196c4a2406b85ee12b4248840108960bd40c2851d000a25140e4806a8a3b008428e44019a7e100417b451d80b631aa200c4ad004225142dd840088bf1c1464b856888bb34fc0a582f687ef124469f86cf05ee0bd440b84670b361f0c5268ae30fde121441a854b015205b421e86e50042162c1fe83f70e060a8453e8eda87ef124469f82f700420bd438785850aea2512139c273128900d6059873705f600d2079c6cf05ee34fc2a1843d10ee03cc02e817908ba117c21180210b32149c0b3824507ee14743f8886116c2001c81b8b3a8a3b34fc2a180f302f20bdc02e845f004210f443b845d084616640b3824507ee4ae42478a9d0d4e167428e86de8b331b3c69f848f0b3202a483b84d116c230ec5ce45998d9e0bd407685f300fa213c3f884d10abf1f1c6c240f38dca03cc21886cf087a150c43b92b90b320bdc69f848f004217cc3f88a9d0d4e167436f855f250117ce36782f516c214b443c855109a605b48cb84d081e71b3c21e854310ee4ae42cc82f71a7e0bd4247845d08be001429f80430846008414a85f30dbe1d1c2ce83f70d4e03cc422884f0fea2d8426845f38a860bdc22f845d0b8e2c922afd2b9087a0bdc69f82f50abe166624780a90a5a12148f58ae50cae1fc45b080068b0b00840fc80a48abf00842ba85c70e8a07e459280448a3b150c592845c8a2718c438782fb06021bfc03c88fb1ed62402263c83b148a20f455587ff16f6425225bc139125e26ac2d184a90d5e20ec52290bf0ffd12a609c82f5061223f42539260888704e40498443077212a425c83bc8953024c22183b9004604e424f89c90b361aa441d8a4522c2399c21cc4fb15110ef687386aa874f0e9c4d543b985560c1405b4093937e0ee441082231066024c54043b9827203f41dc83bd04463b7454484b90b8e0f7c419925114ae107c1288b3b135e218442f8a9d14ea1b5c21384ab0b72136413c43bd8b8e0ef478b4437827226aa213c92f16ba23f21dec4d3077204e407e849f077a)) (q (ReplayFast.packedGroup 6 0x1947e2422380320bec17b892f0b761b920c7c0f300320bec0c740e3811e18fc079801905f6038c0c7c92f02721b92071c59b00320bec01b81f905ee1bfc15086990dca24bc22681ba811f03cc00c82fb006e07e417b82f501c6166c111808f031e1bfa047c4a3030a322c17c808f126e0dbc23c422381c6166c07982f700320bec01b81f9051224dc1e78a750db6134c2128c8b011e088c372442580320bec0fc82f70dfe1b9449784198042129c200c77503750f3e00c82fb10be1092144c01905f6100442c885e81c703cc0fc845d0946061420c883b148a210c5e582f700320bec17a89dd12461b2449b86ef0de20dbc29383890ac2212c21e92b90ce612fc14486df079e038c7f3445d80320bec20c883b148a10965c1892a88330bdc0ef86a70342109495c80f304b60bdc00c82fb126e1a9c24381f905ea06141b786e5004238f474986df0c0632c4635843d08310dbe7be829b09a63df45968fbb12460e241b783ce884b1a9c0c7834985ee077c0d041c5838a036a12dc25b0dc90be628784a308ea0f84722425b85ee07e40ef86a703421c141df40f380320bec36782f9069224dc21286e507fa1de4045c1f905ee008400c82fb006e0bd42cd86a5125e1bfc12d87450aea03cc0bf92e50b0a022c054907711ba142c0a0442580320bec1a4893705f20ff400c82fb107629141a4893708032774913425b80320bec0fc82f70dfe1b943a2825a87fb1b1472b435d8e0a13fc37543498d9e0d7427984f100320bec1a4892b05f24ae41cc883d107629d452286d90efa182c1f5c9ed0787291464e89da873307e40c282f700320bec36782f50dca12b43bc892f02621bfa1aec1f900320bec1a4892b030a0bdc36782f50db6214c3e386e5095a13d469443498d9e13a48f342f98d9e0bdc00c82fb006e07e417a82a106924c0c4958495069e0be449b434f85424c0c495870323120f64269816d0d921b1c37e892286931b3c00c82fb031e24ac24a8349126e297c1b9892307160d3c2cd8e4321410d3e38182f705422b2c37243498d9e006417d818f1256125417b82a1006e0be627486db10a6213442b8a9d148a1fd4353859b1c860b5e3778be10a95063e22e86e4806f07e417b82f5006e063c150821d0dc90ade1c8839300550a061508aa90e060a0210ec0210b9a1d1c12b821c83f3006469f835d064d063e0c781f901ad0a3e321828e85072b5423741f985ee063c01b82f5050612b405286c503f20332052c185014a18ca141c019006e1b7c0c78283091a0bdc31184ab00320c9c15287db0fa2217c3ff8abd09420b5c3108b9f01c20cc2141c4ab016a18cc23783270be20a0c42f8af3052b1b341304283955629d415b418f806e1b7c00c82f705ea0bec95c86ff0dca063c49781f9003a390c122cf6b214220ec16b8be283f300840c284ad1c7a31ac83e816703f200bc7e291a283f316ec2b1856100ca11447e2863c831f1b9401b801905f60bdc95c86c50cae063c4958185095a029638280a50c6e109422f418f80320bec01b86df0a86063c72187fe831f218463b8b8e821b1b344914101982e1254292403785ee006408082fb021a24bc69f8e3b006e0bd437285af004220a42ba800518ba07e2098c0211a5209142ba8e5a821b043417b801902020bec69f80371cae24bc0dd86e4821b040469f82f7021a1b3c09886e50742024a098c10d0d9e040469f82f71c760384372410d8032040417d85f10262186c49b848b021a151400341318be2195c09885e082d718d40bf837107d504c6080848b00320bec086c38b12460b5c46e8278820300dc00c82f705ea0c9c15282f90636040415086250c6a189c237817f05060c6c2f8810d0d76098408cce79138904360bf82a10be20f3c42483590c4627fa080c019064e0be418d80370be20bdc17a848d021a04c423f810102f205fc0028e3b052a195c0b5884d148a04620b5c46f0db216e41ac86bb07a10406086813108fe11bc19380370be20bd4080885f14ea35a436c826106b222a2080c10d026211fc255846f091a0064193803705ea341c08083d306920e2c13083711c76195c08cc6230ffd04062f883890d763cb437986f104c212842958643009a0d3c71d875902320402098c10d08de006419382f9063600dc2f882f705ea06140988005052a063c42f8399079e0e240b54399821a17c423783590db2214c19391f70031063e53a8d690db209841ac8399079d05ae378863f24c60332098c019064e0be418d8185021a11bc24682a5006e17c417b81df0286063c1e183590db2214c4268c0d148a0ff430e8e3b1fce04c4130838b0de63bfc293873702d628f405481c105c50ff608685f108de0f0c1ac86d9109a291412c802f00320c9c17c831b091a195c31c87ff084a149c04a80d687870bdc00c8037064e0be418d848d021a11bc0c781850be20bd47e283c31c76011432b920d0852100442f8a750b7209e475a83fd0661100670782610e3a09e21e1c019064e04341e191fa87ef006419382f90636061453a8d690dae0984269810504f2351475a86ce831f050c2f883890d7609846b4835f069e217c4ff8f2d1dfe12840268e3b0eb20464403410d8c36195c00c8327091a0a946bc8e0f113d029614d825922d100de086801905ee0bd40c780a5091a0c9c15282f90636035c01085c7006e) (q (ReplayFast.packedGroup 6 0x18f4008801916de097c17c83b300321aac41d8a451c7213aa17cc94912ba24041c5848084bf0be4251852504bd18f636386c90d8a1cb400c8b6f0e6a1cdc37e863d128d1bf600c86fd0d551cde72689568e6b2dbc00c894912ba24cc1c585331c7235845dd883b037a18fc950472d8d8e1b1438286c906fa35fc5d586e58c62354424783b30dca1c0635786fd9da620ec32091a48dcb251c47f838b1f8d0ece4ad89390766190446e448f929225741c5848e8dbf476c2f146cf854a35ba15ac2b516a91b06355846d10791ad6355883d245a0a94387846c8d670c4488746a5807a1bba349c4d50d1b14ac62c468b927a12544a045fd9b2e29aa236ca4d0fb611b415a8cf48aa317f475942b3908a1fd426a84950565031e522886d15c6293424a8b5f173e35f43a5846d0f2e031c2a8468594221bc41a28e4c8ce7350c06b465b955629343ed8b7f0aed196641e883b10161f6c52292b30df10d1e50d8ba5107a0d1c6e046579e062b5a323c63f048225aa024cc97009118f62998ac48c5f45843788861153a1aac4bd849911f918b6794877a8c4325fc99f82c0881311441ee84088b8b171473545998b320b2a273c49909cd16660d68c96882b10542cc4409881210b22f9c83d10761f64522814f104d17864ef82c08b8725fc499895d091616120abc83d10762aac4058a450cb2055a2dcc53d000916663bd8672816314e405883fa89ef3b8427b403d807a191a273ca2f0103138404041578ffe3cb4320815709cd164626985c28b1b25f438e897e8b170f7c253873488bf007422f4585854e37ba2bac2a51bdd153e2a789d10e4a1aaa2a7c9331202475c5ae45258af21cd2285cdf31ccd13ae498871d1265139e10f8a108987075465d448f92ba240496589488913181c47844658c7e117e52e8e6688bb166c44089d312d510f62cd86051ace223a212c09b07ed10663158464838f071c63743fd88d20f8c6fb43f787b633621f1c1c70c2d0f3e0c284a3147d0e9646d932722f50e660ab8b4886df075430b436b8a5637f2124c9970492264a1a7c347098504f6248826104fa2ef205dc0cd017604f464b862d0e023a3a1a4c589239e0b4217bc37d17550b8e7d08604853729ac363428988d211e208ac36d06ae045413c421588de04044ce4213808a3ec416683cb07c507e627e81fd1fea0a7c30c935707b1022e10982150b9a009201bcd69071636aa00cc08b05ee006401b81f90dca063c06640f581ea212212dc703075642141d286eb25563f020acd2e3182901966b48cd08033022c3728019064e0a940fc82f705ea01945c48159019a096c1988283095635e45c14283894e03842dd8021030a0a2212dc08b04b6019432b846f091a006419382a5169a1ce442982790b710566045806501f6195c12d846f091a07e417b86e500420bd43a285c701261b3c14187cf0ffe13a442f84ab14ea06142568dd90b7231ac0228fe707ed01960ac806485070334098862280cb022c12d846f091a07e417b86e50042006417a829b030a12b471e8c6b02ca059c14184d323b2158422882e30dbe033430185bb00ca3f1402283f710be34ec14a42e38dca07e404582f705ea0b8a141c6e503f20a6c17b82f50116096c237848d0506180c13d82e382620332141c08b04b6006419382a505050a6e045825b08de12340fc82f70dca006419382a509560a6c07e86df0c060a0c26c80068537022c255825b08de123419381f9018a006436783e909d246342358e7d0572309436d8ae9011d096e0fc808b0dca0bdc01b80e30c461234362801901160c9c1528ef90cad038e38280e318fe4bfc2288a5e848b13ac273836b0e5a1ec2114c4a320ce11d2111c4a308f21b8404c9012843306940e482288377190c4ed41a18efa341c4ed40f381e6153c80187ef0fda190c53a8a451ab21b5c68386c081e7343c2778e1c811f1df4683888281171b9400c82fb01e6248c17b9281011e0d640fc82f5004216ec045892b030a12b471e8131037631ac83b835710d208640e48c5c81170bdc0fc80372502063c95c801905f614b4247808b0d9e04e436f86ff0489022e00c82fb03f2123c0458937018a088a079c01905f6022c49b81f9018a03cc367848b034224ac111c4e916a1068600c82fb03f20bdc372802103424ae407986cf011624dc17a8185095a0e64635883d1076050c2c641bb804212b483e8c6a82630614256813083430bdc940803703f21b940c7c1bb00ba1662079c2f7250207e407984190dc903ce00c82fb071603cc3788e57104e001a079c861181a07e400c82fb01e624ac251818505520bdc1c5928105ea1b940108e3d18d602a40b382e3037a239a079c2f700320bec94081df0a8603cc4308a9d0dca04e437f81a10d4d03ce57980188117023c1ac82f700320bec01b81f901c624ac045883b148a2bcc913408b85ee07e401b808f06b2038c00c82fb05ea022c4998349069d022e00c82fb0cc203cc3628e5704b6022c37240f38cc2006417d82f703f200dc047835901c624ac3678c170dca0ff404540e38e0a45a4375829b192d023e00c82fb125e063c071808f01e60bdc00c82fb03f21b944958021094e0074353883b148a2bcc49184010d9a395a0c7c223031e03cc17b801905f607e417a8185094624bc372802101c20a2671e8c6b02ce05943a78045077e) (ReplayFast.packedGroup 6 0x23e41838c7a85b30b642b685750ada1b24006801900930074024456d8ada0b642ac856d12861b244ab800d0032163600e9095158915b616c856d003624ec2c6800d0d9215b416c801b05ee385485d883b148a2bcc4a7458d85b215b400d800d12cd15b6364800d003a15b22bac01b12dd15be49980191332252400e845f0d5620ec52289e70a5e158e09a803c8ab3006c4b445138d5e13ae41d8a4509d513fe4e8883d10163ddc48c44f7934213ae84a87fe88bb250439488f8877f1a9c7f983bf0d5510c60e08fbe877f42043874245a626132a087c0190da61ffc4a388ff12620a9437a8f2f1822043c11f824524fd0ece853925285b3003400e82d886e7240424d899885b30b64363435d801a01ae26591bf226a01ac85342d98d921b1424042578a261a9a071c4cb0a5646fa052c94913322574035c38b053501264a490bd158a257201dc6ab247220ea006c03b090e0034035804901c6012401d8487001a01ac2d587f32239012601d8487001a01ac36386c90d8a0124052911d00360b6400c811d948e22b2024c03b090e003403580a5065e06142438705223a4b3c0108048814b003401d84870b5601ae382850f1bb611d43e983e107650036362806b001a0294071c03b0e0a16ac0c2831926621b248a940a581c600ea006c06b0076121c382850f0d8e029408e81850632199c2b48431073a12f402d800c823b047409f8229a16202da052c03b00d6121c05287230cde08ea052c50f0e0a061405282291c890476287837d03d60c3c1a192fd1aa6095c3c7823a80d71b1401d870500d6038c36386c9023a143c243837d064628ac11d867d1a490b9638285ab04370c940c2933080d718c401d84870e0a086c88e85ab030a006c86d883b148a0d7427f82e500d6158a1aec48b0b190b961b981850e0a13fc1ae82e525fe18dc22586bb2591086e31886c70d920b644308a9d21b61aa41be8bab1aa1038e243911d01c616aa08ec01905b2218454e86a90a9e0efc302403b823a00ec364821b07f63d4c1fd86c522c21b1c18b84eb10762914571845c89d725ac3f9842688bb14cc7b288870df10fee1fd81f786fa2332098c32f026100ee08e86c70d921b1401d81f704363e841fd845d09ee13ac0c9850b8b46242a27bc3b905aa25742998d690fa220f442f8f650d5a166c2c7863f0df20e641c6874b091f020c71c8bd488bb24cc48385a309d50fee382837d03d60c3c0d9923503061ac2137cd271f7d086e08e86c70d921b1416c8861153a1a9c355859b05ea006497b8fc9160e1ac404b8d5083ef25fc9158e6711ba21840548a9d0d4e1aac4b185a305ea243c7fb81a70031055e4be82311e590476362811c81c70294071411d823a458410b845d0d8d04763628559023a1b24363850b03ee123c0ab892d1c6a0c1c73388dd11f621840548a9d1c7a42ea0abc03b0a16156408e81f70e0a1b2427b859d0b22055a0fbc7051266086c1dc830718fe325c0fb8900823b1b1408e423785aa14cc5af882710da0e243da8fa70325054e299897f0c4217841fd826f02a600f208ec6c70c7a00ec2ac850b023a16742c88236823b25fc499811d12de134c2b7800b06320c5c4808631180d055e2ce86a702ae37ba27bc59d0d4e20ec522883d101624c472b86851245086e17a893307720c1c0e7890112de1c142dd82e50042038c10d863688071f94355883d155645d427b89f6846f142c35585590e0a08dc72681578b3a0a9c0ab895b06e621d437589190be222d211bc6ab10762b8c522883d101624c472b8f991c9a3cb45088b5f068a08dc10f411d8e0a25bc2b7800b054e0c5c4ae8631023a246c1b9883d032e100c37545598076156427f850b003215d44a489430e1e1ab436286b48aeb1b1400c85750c7b268c4d085331f3915d600c857512fe24cc152856f12dd156636285588aeb1674355883b0aea156a2acc5590a161c1400c86ab1076291431e86c902c51ad641e8947124235a40ab463d803215b42ce86ab107a2aac1b98c130dd515662ac850b003200ec4bf89a3129224cc152856f974a246c63c807d010624040c290548ab31b142ac455b939a249a2acc03b0a16006430286ad124a20ec52286c70b1a1ad46f7450b80761c141be856f0a1647440f5830f0cde48d40c181852302008c88d92fd0ab2156c81c450b8ade1b1400d863d09fe1b24240c4810a163fca31ec56f00361b1436492fd0d8e015c372456f86fa1c142b781eb061e1b1c31e92fd192e093c1e883890c0a285a31ec1eb00ae09ac5e3911a8adf1b1436486c72176142e41d8a4505b314cc265403b85b2376c01d850b0a4b3e844b5450b85b21c140088ddb0d8e1b14364888f12de13ae7ab86a70c824cfa16cc6c70d8a0b6410b916108bb4cfc35342d985b200ec36386c50d921174285866f091f18c424786a7148e13aa285c6050d4e1b1c362883b148a142a247c1931eae255c55a8f9888bb0b6401d86c70d92257449982a70a66392441680a9107640bc1dc811c85b300ec28792fd03d617c40c8825705b211747ea43b39502391217cc6311346246c2b78a09143500ee36387050d8a0be41d9801100321aac41d916100750ece17c86c9042e0ecc00c8b6f16ed0ece36282f9042e1b1c364837d175612041d98df516ee0bd479b8d5089032524840848e85f31b1c36287050d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24bc4ac90bf1c72389c41d82630e9900ee14d870304f60cfc19883330922033402b803b064e0a943bf8a591dea0c6c07ac18501ea118202bc0cd09220cc414d87030956188c1f481ff0c7e368c140805706360c9c5c988b083ff188c0ff433f85361c0c36486c704c214cc1998491071603342da8d7f003204f4402884086670a6c81680cc85ef0a84381837d1756016431580028537002c14d80cc85b312845da82bd90be202c7bb429b853619bc035429b80161b145c486c70a6607fe364813c83ef0c6c15283310b56020c3ed86a11d021b7c3e88a6107320e2c15e8239043d057e2998e4881cb1c0c31287831b8d038e38185c10d8a18947da88c301c5036e15085cd0e062b2c52f80db266a1bac98582852531038e150870306d24cd476d828508aa297c74c8e4481a705f41cf83d6814b264c4a18f4b12ad024e35d83d480d7002c06b403b86460df402b859925f90036192817f012e03da005c0e50076002c2f3803b00160bdc006801b0d8a024c4478e150d4e20ec52286c900d5024e01d800b003603946c5896a8063152c2a687970062220a005c6c7007603940068093014a26644bf852b01a6038c18c800b0536307c6f340e3892a24cc00c81fb1291034e00680a51332024c4bf84d5092a24cc01d80e50c361a346fc86ab1236034c00c40a58126003405280cb0d8a1b2437d82d8814b024c072800d0d8a029460f8f330a561bbc43087c71f420fa40fb40d39f4225ac3a285c70042322c86b87dc8127024c072843712dd024e00680930d8a038c06983b9016e24c400e8dcc81c733a449586c31cce0ee463040d38076039406981390b160f7c8b081ff06d5034e4478df306d5024e07280a50d8a024c29240a58d8a003400c86c902be038a01dc6c7014a2404072803b01a6152448d830903d606ac8e8807d001a266419f8c6f12fd0a6e364902881a71b1c00680a5133224044998e9f1076291441e8a4d01ca410c4bf86c501a60a3609c896e814b1b1c01d80a50536474436480e500fa152400690890d8a0a34295833318be1bbc2d188610abe243a199c641245624642d18100851b42244cb88f919d225dc48986c312aa0c2425787c5108620ec26e8bcb148a0a342738f2c8537003405290890d8a0a6c11480cb0d5620ec52286c91eae429c3ff42d99eae25546e6890a85371b1400680a5007603947d086c9132a24bc4ac82a712f623f41838f2f0c5e0d6c1c7838d149507de5be897a821f23e44958c0712ed029601d80e5014a47448e181ea814b1b1c36280e50536043c11480a50a561b1400684bb25ad043e052852b0d8a00ec072800d0126307c25d86ef10c22a747d08426814b1b1400688f919d224ac183845e8077003401d894912020dcc18080a50d5640ac41d40a5807625244808301001a0dcc07286c51362043c15586c903ee029448d8861096e2a7444786ae821f00ec0068999120224cc74f883b148a1b24052403b80763544006801d0d56291c087429b8272110c497410f8d8a1b241ae403b81ca07dc006801d0d8a00ec14d852d021d0a6e00e80190d5620f4526908e80771b14006801d00320394049803a821f006435588450fea20ec4f38a45107a2ab42658d3d021e02fa072c00d05b203944cc829b0632002c199837d068625fc24a896f00f218c46f7433381ca268c0068933066618c448d8197003a33d2199c0e505b20a6c00689ab133234244998875039e257419985c30b36298c713433392de16ec0e5429b81ca268c00682d912020dcc199830f00160a6c48d830917490a6e16c833303d6068c07291d1053626aa199c00d01ca0dcc4d18933066618c4866891a866700340728999120224cc74f883b05b20c5c005882c81cb0b6400680e506fa1b1419983430906264c4d08979098618c42758c16898701e44b4448381ca0b6419980c50d8a07ac0c882d5001a1674364801d1f321a9c4cb895b107614b45228ae310da341405943338d8a0034199863109061af447d89a1122a0c2428944838d8a0b6407281eb032200342c8800d05b203940f581910d8a0ccc36484c30c620c3c00e8f99132e14b485083890ce22b6c176433385b203940f591d103460ccc2414591803a3e644d444c392b623c44aa849b1f31120e14d899e813f0e7404f43338b3a0b6407291d100fa0c3c0f5800d03460a6c00e86a7107a2934876837d0d010a6e72d901a81cb0b6400684830d8a164414d89a10c7a255c065899f0632073c199859b0c0a008426180e48c7b007484a87ff10c2267c54e88750c621a9a14dc5910d8a0b64006859d0536032c199801d0d4e20ec52291e286670074353883b148a0cca31bc3190c433ff466f8fe48b231b1416c800d1326465449588b5122616448be801d1c99164643a899489ef073c857429b801a13dc2ce801d0d4e20ec522829b05b21b2457182d5214e09da27bc2d9001a1b244aa80cb12ce19bc4ca4483801a120c35e88fb125a2d7441d8a450d8a13da2b6c6c912ad120e00686c90d8a120c1148f57019644dc5e64483890615b416c800d0d8a16442ce801d0d4e20ec52283290535164647c892b060e09222bac33d1e5915b61c3892e890715b44e8883b148a0a6c1c486c905b23e9c2ba88fd13a220ec5228eff1a0a28542ce883d155a24bc5c3848313c115d619489588adb1b24006892b22fa) (ReplayFast.packedGroup 6 0x2aa40c1920904762e92072c1970a1e460c38286eb1c8a0d641c0845505761e3c55682f301c904060448057001610bc47686c912461b144988003120e08a436384930a66286c49786590c7e3c4a044c6c5011103d65288c1081130224005827b064e002c2468003096a282c25040898d8a022413d8331064e000c25a8057017603d4181811e81eb000c25a80570176227c0cb82a71c721e1c608811e8113022436340a58b36125c7ef408980ae1c140018089014a241c48782a5121a115c0df88eb030a236c256810118fe145464b850915520a7c971865f1f820f52052c08905aa006407a892d12f202942b641338d7600140be83d2814b015c1c5899f014a25a4080c4ad0201029602b8705000623ec052888108ae1e6a07ac08905aa00642d080f5067204cc1528171257a2e920b8c2a5032e16843698e4f105a17ec3c3814482670b5400190db0ab620ea07ac08905aa2dbc0f280f48203061438288db08ae16cc2d88c9706d23a3a07ac9271246122c8b740e5907a286a044c057000602240c280e512120c643c588db1219039602b8089030a03944a183190f16236c4b440e580ae02240c2800301ea0bd41dc80e481eb015c0c280f5091624f418c878b11b6447207ac5a1143620f45558c19030a248418c80e58f16236c492408980060224483890f11d612640418c790d9231f2044c00304521b2404489a112fa24c44ad88ff0b4212640cb82a70d5a281c60840898d92022447688fb11e20a9c0f240898d920224496897912ae126424740a5854e12645bb4089800608a42d585a1143620f45558a4d0aa202244938923173641a42708a0d10762b8c299800f15a21962048c533068e178202bc6c501ca024402b80110e06002c28240578d8e0294250827b095614ac02b848d057a1ffa02bc09101ca0df45d584b901ca0df4048805709221b2413e8261175603d417a831b071612ac2958e52814b0244072837d00ae000c00586c901ea2eac17a8101026614ac052890b16ae23aa052c52b02e223c424d80a482e334ec56288610d7a2a740fa41338a5624244a38943127223bc0fa85a1093620f442288b315561fd42a88171173628ba080c94112aa23e41548d808123024419884ab00ae1b1c36484d50a5609f46c440a592ae12245f68a1a8123039436486c700ae000c131809112262424487890b071617f2048c0a500ae039413186c90d8e024417f81010a562b14099410180161c0c1be86250dd6134c13186c912ee25544ca8eef0b5206cc28c8fb108ce23e43d987c28123002c381837d0c4a1bac2698003127a2d2c2cd858301222512052c05701ca098c00586c90d8a1b1c3308003014a244c48484731215029608082ff014a168413788b301b608c2137d16f12a9098e844801b1c2904064a089470d16250c49e852b0b42135460b8c5f14aa1a0c56887bd0565039613180e50a0a0402131c6c501ca0c9c2558057003203ec13d8491054a000c25a86c70a561b24130838b019a393c2cd8841037a298c5dd410187d2039402b84ab0d8e124419886cf064d0396001800b01ca1b2408083cd21f904061f486c90006038c08086c90d8e015c00c800323a604ce06d89508203002c07286c900ae2dbc00c894112aa26542d487db0f2a09ba072c01d00ae1b2436380190006029407280e30006474c48591370b4233d206dc52b1ae21aaa02bc0570e06036c1be81eb061e040409981c5073a035c1f680cc8203015c06d830f03d60df43818101026718940d586eb13de0d42080c05701b61b1c18780f5003a474403e8003020204cc4408967038a0e2445941c5861e07ac1be870300060c841e8829f1f0104ce18780030b661f5c1f68bc701a104067ef8995020225ea07ac37d0e062eac6a98da081b7015c06d80f502660f3406641338d8e03d419386c904c20a9c41b40f58d92000c071805701b604cc3648003038a0f3407a41c58006015c06d81330d9207142d483b923a608844a841c582661b2400180f482671b240018913125645f41828995079a3bbc4bb819112ce1f5c84788f90f9a298460840f5a3a62562071c0cb1245036e36486c70d8a036c16a800301c6039600e8993122624ac8be83051749038e00e80030a52032c4ab89231216256c1dc8a1b0b42117c41d90a10c8a2b8c1cc87b481b70c9c13d889f00ae000c25a81970d8a0004053ce391771015e00584ab0d8a128424680fb0d8e14ac3ff8b8921fd00ee00580030d92151a001c29b0076038c02b829b007618942e08edb19161c0c36282a11f6a1b1c0728003159603d452f86eb01b6208426480a71c3e04cc588807a81eb1c0c14081c480771b2402b829b0076185407a802504c61c0c1be8a650dc627e4029817d15523f045fd42638d8e14cc14d803b0c2a015c07a823b05421c0c5b793090b6a098c0de859317a218fc1b4817d17763fec1c4845514be0f52131cb6f003208ec0af87db04c6496a07ac70301e9098e3ca825b9f7e24ea01dc6c90536015c0018019007600745b78d72844314b46fd82c083ff16344a140038e060df41918a650dc627e4364815d1552096c15087030b9a2b2c0e28a5f0005015e14d902d03fe0a6c8168057062e0a8438186c7132a25ec26a896b0b9a2b2c52f8221071239a45354057853640b402b81ff8c2a25aa02bc29b0d8a40b418b86c905ee)) (q (ReplayFast.packedGroup 6 0x243c6438c748053000c008866101d605dc4d39093132610fc24a883d14ea2da436d87b90dae0d942ee901d005105de008817707d2000c355883d149a013c233417780220fa46b980110d5620f407582a7054a05dc0cc865b102a05ba0ccc00312c221d44a6417781d6000c35586c10d7e1684655891281d7000c76389368023004407580cc82e323a40a5c2a1065e0872042c36709e602146dd411f86ca06645d340eb802203ac4bd40f586ce29e409484d681d700444cf801112d603d408f8011061a12b422b80eb122d047e07a80110b5623f41838714820337bc15a8cf481f3000c4d740f5802224ba052c70d11d20a8402885f11a2618fc3268177154d00ee75384b4802300ec06b88150021020e15288db09a63022008c03b064e004407d80830032035c001846f11b603d4269826106be38e436e4083807603ec193827b0022035c2568083096a065c0528491054a1c6439840a5800611bc25a80a504c203d638688db0632040c1cb87630ec9029671c8787113500ee01d80a5124e004488e881500064474243898312f205bc45a890f01070084200403b814a249c07a803b0105029624580a481ab1aac41d8ae3148a2d7c10440a7826a0e8c48440a581aa029c07a80a501ca001a06ac0a5000620544b940a78916029406a883d000624dc74e8006814b122c05380f50149039676186aa814b03940b780a7014a268480e86ab0f2220f441d836506ce07ba052c0e50022029407c816f0f220d641978a2481f305bc4408e84814b0044355883d14ea02943dc40e5814e004407280f5803201841dc40e5800603940a5897281cb000c4d386bf0d2221aa053c48b0022029c06ac92d0d562e8c483892500720062053c003126e20f453a87b9124a029626988da8113018425a408380060292008c00300220064041846f04f60c9c198831b09221c340448649014e12d415085b51b461a74689844f0306024c8da826081270dc404940a780060a94237819701ea137c0034089854a0c6c2d580fb094207dc3ed8e810dda3e0a041c011003216ac041808911ea24f405786ab10762b8c7b280068113029c00880888177000c4b940a78022020c00c85ab12421aac41d855b000d020e00180190b56020c04480a592f225f44c185f9076a243c78e80bf12a102262d580190e2a4ad44774083800600642d589371262249c476892102de40743e487910d562dd441e82a910162b8411c85e4807720544b1401180220c9c030803b00d7192433940618e1a0a8418b80d3059100ee00184a106620c6c13d846f0e1a008c06b85b308ae00ec34e8695053e18ec21480bc80771c342d5863f1c3e0e7c0be803b0a7a184450f81fc8077020c7a688090f8500460088b0b102a24944b18969000616ac4b9888115b208a4353883b15c629144218773107a29d4526890d15064afc0cb8a0d16be07b450a4011800616ac01d802500ae25cc00888810d4e20f4555806112f2243c845897c80c32204353883d08da25a202bc2a10b6a2ca201dc0030b5600e41148011007625e4487897d1306065c640403b807208a401c85ab0076015c48a88fb01aa37e202bc5ab0d56196c41e403b800616ac0b789a70d7e018448f4011800616ac49b892d02de004201cc5b30e1a0a840e7831701a62f42008c22910e2241a005c5190869000e00180570e0a00e401d821b0112015c38280390022000c01d800b096a1b241fd86c709220b9413082a3063500ee01c837d00ae0224312837725fa325c0d983488073015c044803b1bb600e4536806a8073015c044803b04be143c0018038807700ec02b80890006029406680bb1dde16a48c18f470369029602b8089014a18941bb80030e7e25aa052c0030112015c31283770e0a02940c28319191e41843c5911d000a0dfc3e0827f0a4e0bb42cd80a9124a0ee45f740a58112015c31283770d92253c04480570c4a0ddc0528c7f192e0a7c07c859b0bd2000c11486ad107638e449240a58112015c31283770d8e1c143758e4508aa0f2c1168c8d02fa0f0461784bc8113029405386c5000618c407d827b0d92022413e8acc8113022405280a70d8a2e240018631094203ec13d81eb03222c3c2b840a780ae022436380a5000612d4364930101ca098418d80a7092216ac15140a580ae0224363800300161b2498080e5014a25e44ab88fb023e250c053c0a70201047e24c82a31229040697e91832602000c0f5830f22363e0430b40e586fa143c86a918308310296044805700164c041be800301ca029417a8d5106120b2c05392fd2236174c5e388fc81cb015c04486c700164c042d586c90006242c4758533172624240e2839d122e0fb448640a580ae022400593010b561b243638a1b10762b8c05284d3014e039449c92a511e103962d58a1b174a0aa44fa893c814f14549808003038a47441878665073a46048cf85090c9e3dd2052c00b00ae022498092fd0be216ac438408981120c9c13d86c904c2000c25a81970d8a03ec053408980ae022400580a501ca000c21782290e4a040435640a58a1e000c44080a5093e412a080c0e5125a1b246b5895681cb0404001808900ae002c217822900461b240728c7d11d61f6c249883d0d5a166c40d888081cb000c02b800b085e08a40cb85a100ae10bc36480e511e2124c71540e580ae10bc28782a701ca) (ReplayFast.packedGroup 6 0x238405389ed05020ad448442818c1e1aa441e8a7511c2183439787850eda27b441d89e7148a210c3b98281056b29244ed429b80060a463488aa081ff000c2f886bf0c621684440860d04de007407f8912837f0b542f8810100221aa441e8843107629d43b98a45037e23842fc860f0c1a35a4397876d0f0a1edc40e82810522244c2958a6b08ee2a4a148c91b04de2432140c19703da0a4474541bf80061aa441d8a4505aa06fc14080cb133a14ac535886d0e0e0cd2140c003137217c44b9826f8e1a16cc0f784571d1e3df20dfc00313721aa441e883b148a1f640df80cb133a14ac535886d047314ac0a741bf8006134c0dcc1ef12e504a6094812b05850406001801108c624dc49681bf124204040ef81b9038230c430189d1107a29d436c812b1556167414082b2838330c430189d1107a29d436c812b0b3a138c0e0860304dd06e608081bf0372000c4998921126e24940a588ed05360ad40018933124a052c49b801109a60abc4958f6d09da13bc3558791107a20ec555880b148a341c11c85dd1c86097c0c04239925a24c411c8ad121a2283211cc9dd0bc608e4570428189da34bc0e041b99266000c080893700220a04492814b11da06e415ac6d710a62a746ef41b98006134c0dc82afa412076c02842ad889e024e0c1809283831aa441d89e7148a27b4570876905523efc78181c08503000c08085b5125a24dc2f8816f0c1a19243b3892b0a3e03fe07f86aa820324b400884630202000c49b8c31120e07d441e8a750c061b64095827f15561684159854309da032c6978ae082030404483829b055a000c49b892d03ea20f453a86d90b4230f4555801108c60a0214dc003126e08f6003816e824b0e2c70986568203000c499892d120e168449b8011020208f461e4101800624b448381f5108a1fd441d8a450b4206fc4908937002205bc306829b14f20404065892b157214ac683812510da146a080c9330c9217c438681008537000c499823d89a608f40dc41bf800624b449b801108c606fc61889d1107a20ec5558a75148a0a6c1578003126e180c36c859d10ea248c77f82b515fe207c37942b5800624dc159c60304590abe0018937157621d4491429b800624dc49681bf04fe0a6c156c27901c50a6e001801108c624dc496827f1862180c4e8883d14ea1b64555859d0503150c116427f9862180c4e8883d14ea1b640958abb09c62b84137c9d1107a2aac2ce8d2e84bf21b401e41bf926624b481689070b42000c354883d14ea24dc0df892b01c6097c132c59704f1097e00185d1126d06fe0018933126e00440df8c3d09a608f60f78924845b04ac2b88417047e1f9a0f7c5b3093e236c82580231c3e1dd465981eb853200120dfc00312661c3449b85f102de1924080c9250053115c2d98694802300a40668011005206fc198832704f61234318810110be07ac429884d03de08768fb849083df21d471c826083d7000c2378a01050e07ac1308875092232740f741019ad2098443a8100837f000c014827b08de0044246860306620c9c038800308de180c75a81be84370a9470981ef8efa276a0f5ca831b8a27b20dfc00308de0a1c00441019dc61242014c1bf12f606fc4cf8011037e00a40f58217020212544ca41bf802200a40df89270e1207bc18282fb04ca0fa42c241ef800606fc4c18979124e00444bf802912ee30c44e884d9107a35a413c87a4837f000c0088029037e269c849892d03de00641dc88750f4a13e43fb885283df000c4d39093132612544d1843f1d1a20f43d28a7516d235646e2883b148a1a0c907845b10d906fe0018011005207ac0df8019077221d43d28d69107a071434441eb800624dc495893309d2462a014c02912f600a44bc8927002225fc0f581c512c507ae0018983124e180c4e8883d1ad2254405f88b5121d00a600881eb005207bc4cf41f79dfa10520f7c217091604020f5c1eb12d207ac01480110c0a447408041eb800600a400881c5037e269c4d181eb128648b404282c10006269c41e883b14ea29146ac8dc50efa0faa0f5c48b0006268c4d385430d5620f453a8d69140235644ab8875122a18c40f2c6ab10862f2c41e8a4d0c5a36dc06a41c5803219bc1dc41bf891600a400881bf02024ad438741bf80221aac41e81011ad218c42ce887512b900a600889330dfe24b424586a7107a20ec5558a7500510666354883b148a1df441e8a750db2210c5e580b101aa285411e87bd0ea500a60018ae3148a24dc5c7893116be27f408640118052035c0148331002203341938199096a40b4248814b0636063e001846f095613a43118e62829740b40a5818e833309ec0cb800308de12ac274827b102a03ec38b87b8805300a44b18199003200a449283b912d606d602b8025039e0b241cf903a833300440148e150d5620f453a819912ce13a43dc868d000d0666001802912e503ae00190c104d100a601482f5003203ac49383b9168225ea075c02900320bd4075892d07722d044cf40eb80220fa4008802905ea006407583b9168203e4014801101d600641dc830705ea2d044ca817709d20a842e688fd217e052c3ed87ef10be0b5a0bbc4e9055e0ab438d887e81d724bc001892b092a24dc27480191c8628146558ae517462e7c48380a9205d00a600883e9005225e449386ab107a35a44a88aab017e))) (q (q (ReplayFast.packedGroup 6 0x25ac0b887228253202c973859b12d61d0465940ad820205140379297107a29d47ef8aab155a150c008846303722a0c4d589171862065c7038129015a1f9a0dcc06f037106fe386864d0d2a1a5c22781ea83733f7c94b883d1076291442187730cc235a448b8959032e07b413c82811169068694d8044828b01bc4974101800601bc4d740b9a266236c1d28f7d073a186414f8c2e814f127c2d9845703de09bc7be825904a61a7470f817d119501be03781010022029c0dc81bf028a001c33084630172264c71a8180817330c44e881f709da20f441d84ef14ea35a45228d5913da1e340d080b8828b029c00380030022118c03780a7037206fc2a181f70cc238d44d0911116d601bc330814483ef000c33091110b3a30c44e8883d155629d41169128837f029c0038003037e040403785d90d52198488881f7098e26820fbc6a9107a2aac6ee84fe837f06e4053806f0202150c00380030bb21aa441e8a751ab22aac330801108c6444489487b906ce2c9c91f8d8c8373000c053806f134e03fe4e8883d1556001c00186610da1029e0378101014e06e40df81f71326117c00e86430d56297441e8abb0fb203fa0fbc59d0c0630c44e8814709b2139441e883b14ea29144f38d5919ee27b443a821b128106fe2ec86a9107a29d40df86a9107a264c0f9c52b0acd06fe03680ac8373000c053806f0cc2269c37b899d13a20dac41e883b0c7e190c3ec8a45037225cc0018abf129a2bcc07f41b98fb2032c00180ff133902e64ad8875128d029e05c806f0202046c0538968828f18242718c3c8237150c05640b9800625cc053c10100de150c05c80ad014e16ec330802111f619bc4a19323028902b62ce80ac8173000c03789a713a220ec57180a70b760084482866f26422532053c54300de198408085d90326029c05689570d5220f453a8d5911c2150c3668003107629144218bcb0cc226848888e350ffe3cb408d81f70a6e1ed2056c6a9107a29d46ac88e110862f2c55586031862138c39789ed0f0a1efc2208571097e19d40cb828e814f000c4d3806f0bb20a42037c0a7020202e405680031346051c4c9902d1286269c00e81810d5620ec54e8a4513ce14bc0378562828f004427d82af12d102b605c80a7020202b40dc8147133242f400e86ab107a20ec54e8a751ad2291464f8a8322e625743798875056e25220a3d02d015a0074355883d107629d452289e7150608f436c8367028e45cc0df81f3127506fe00e86ab107a29d411e86d906ce40b44228aa51076279c52281df029600b40df81f39a0e04d401541bfa26a23bc379886d188a0e520a3c0ad003a1aac41e8a751ad208f4541883b13ce2914405902d128229244b3902d12820a942da814b11f227ec057814705c239844cb41b98006040405380b9015a26e4001902d0b6a007486086ab107629144f386ef0c7e06e40a589728373000c57787ae815b02b40a2883d1ad223020a3c21f0bc90516354854f0b36008430240ad815a004411c84fb055e1c340a286ab04760b944248667109a0e2454d4145907a29d413c8c22815b000c00884fb015902e60018011014e040405c89a71346051411e80031326269c84a801d0d561e4441e883b06ca0d9c53a8a450dae21b42768ae3148a2d7c907414589f60aea05cc0b9014e04040a2823d003a1aac41e8a750db22aac1588576828b000c05c801d0d5620ec5718a45107a2ab406580a702021a44860886d0de61e640018007136a17ec0a282a503e502e605381010172029c070c279205102e600884fb0a86118c0f788810d5220f45558a7501722a0c11e86d70db22eb4703890c8173000c27d81b8814f029c05c89a301c206fa08dc003134e20f441d8a75148a279c47086d7057e04d452484e3241d03864b4814b00a223ec31f934081730b0c355811b014e007435586a90b360bb4302854f0043004419780e11c7a008414188290172051c00242ed802208e4172884d148a0bb411d8353104d0bb638682a100a223a4157863f1c3e00bc378817d16d90b9638686d70db2134c1ac82af08c208ea161c11b020220f453a8d69014e0b0c172895d133221d47c5856e85cb0b0c150902d0b6a20ec5718a451cce007441386ed059211740a58966859321143fa883b148a20f453a859709b217c416b42c3907a29d4541883b13ce29146b482c30592257443a92bb0e1d0b264708011205a08e436b84d309c60abc49d89ed026a0ad2161c83d14ea20ec6b492e70586257443a801104be25bc8eb832f05050b0e00882a10e1a08e436b86d909a60d641579169053708ec12fcae3148a14cc7338b5f04bd08e62da85f102de19243b3411b800626e405382390d5625cc0a5811a8473000c4dc80a7205a253495d810081ff08e453540ad93720abc4b940a78202004405380ff0006268c4d382c30b36220414d80ad13250a6e001829b134d0b0e00189a3134e30f426984d913260aee0f7896881ff268c00885f101fe220413781bf800614cc4d38993003a136462c86aa81ff000c4d3816f122a2a5c3668956814f040400880a701fe06fc2cd86310b42220414d8913015b165c0568852853707bc2698f7d0dae0a7c42685bd196506fe61e84d309b222d4489891b03de243207fc0030f32029e080801101fe1aa40df883d108620ec53a8773148a279c14d860f0c1a) (ReplayFast.packedGroup 6 0x93631a86950d2e115490542098e1a14041b888a31129012e0a780010096248c07d8e5f1262093447684931bbe20f441d8a4d14ea169c5718a45050214d4493901d0411093614080fb049a07bc88e89270d5614d480e883d1076293453a8a4515c608266368b5f041228bc16ec6450de1012e0a7804b00010b6611d86ab055f0abc41e404b81f6012c05d82758e1a16a422b83ed04ea00140be853d0aca14040fe86351d1d07be22b870d2266236c29e850103fa387c4ea404b81f60b64025883d055a062688e86aa80970b6407d8e5f149a29d46b481ef1402256c0e882bf09160b0450680d51076012c3228a4500ee1bc437789390712149c0c48ef511e10626030870d0b52061418c917b0b2a0f4c14f92d903121a3c70d42d981f604e412682d904762d9a16cc0fb02720abe6b4894e849b13ec38685a90cce485429e8f60840707f4268414f84f20334101814f125e44740da414f8406053c00040378e1a16fc22b8613006e1eb40be853d053e09320a7c0fb055a053c49742ad8e1a115c41e885f0d5616ac89988db0a4e14040fe86ef0c6a18fc445424d83fa1592101c00101f606fe0d7896a836b057c35541018e1a228c1ce83d6806f184c0df4001840600dc07d8101095614ac1418e5f000230d201bc203050612ac01b833101f6040472f8001180500de1018101006e032c004403781f604e419381b50922188c01b80088407080c0fb824d055a25dc1f48ec307590ab610180fb099e0402149c13514922852136cb73141a099627186d6849b080c495801d0d5620f46b4827912a9088624a80da843f0884129420b827202ea101c10101f610cc0c0403d89b220ec5228a9d0a561bbc4368683007a082c5024101819a265407c81011caa25ea0f7cd6912a1070e4a88cab0289040608080cc82e720f441d8a75148a343c0e1410181f225ac4ca892f01f60f7c2df81730202032c00e86ab12b220ec522883d14ea07bc16a819704f107be68789a9128a070e15f81c3074628320cbc83b148a14ac26c8a6b10da0cd2080c92f01f20a8407d85c1032e00743558995020209e20cbc9591ad220f4050415f907a053e6b48958823335a43ca821081f7065c01d80a5064e0a0c008870d029e08e48168491054a0464130817101f60c6c56a80af09a6057c157823a82330294816849100761c3408c414f8e1a0992077cf7d030a0f3c7f3804501de41dc6a2414b843e178a08fc397030a0f3c18c9220823302941938d690f2a084418d803b0022052c01340fb814a00ec00884fb064e40b415784910012009e15285b5054235a41c5879505ba0b7c4fd81bd01520c6c10184a3079e45a4417900480270294193827b0506004c07d84a1023e4b9c411885f004e12345c487ff0cda14e477e8a150f02282c1494027814a0c9c01d827b05061284973885f0f2a03ec08c8533104e399c436863f019a009c13081ef096a422c3fc87bb029d046605280fb023200220f7c03b0e1a0294193801102e20a842da902d1b460c6c670849103de1d5c7f3824d07123c7c3284119864e0a0c153811880271b3400941bb904e21b40a740899cce32740dd4013814a0a0c13d83270026123413082a71cf20a1a009c0a500760c9c008870d032e001c2998013004e09840448265814e035a044c6490e1a0a842da8da30d3a0ab46894027864e0a0c1af803713fe12440138088802709ec1418239096a004c14a4197814a0332009c1971ad2004c013876f10be139437986f1025214dc13689da843b14dc37940b58d9a128201dc0a505b202d405284ab0c460c9c06683bb04ca214c63b821d064e09ec816803a84cb188c14184ab076a099413042d9814a12ac13d83cd091a03341f586cd05b10fae311832704c2151c6b4803710be13dc24843cd814a188c255832704f60a0c06683b504c21b3425083cd10a6213463b908b096a40b41fa8490879b0a0c132c32704ca0eee330827b050617e411e84d909821f643ef885f10ae21b43778d0f025220621dac327006e032c8168490874b327450a407795a201da1d1cd070e6601de2ea86f08007000c03b439580060eea10ac00304290e06001852286ff000c1f7437d800619721bbc00314ad0dce00191ae86d7000c373436980060fca1b3c00315450d76001915686b7000c3d2435380061e721a8c003107d0d2600186f6868f000c2e7433f80064942199c00323f50c5e00186e8861b000c660430580061e2217dc00321810446001811085ef000c3bb42f380061b42100c00304010bb6001911085cb000c7b3404f8006013a170c00315a5081600182048593000c5f842c380061afa15dc0031c2d0ade00186388563000c4da4291800611fa147c00312990a0e001846e8503000c49b425980062412129c0031305086e00189b883ef000c4ce41ef800618ea0f6c003134d07ae00186328373000c48f414580062582094c60f0d45029603780a5133d046e00189a70b2e264a080c52b0591029608080a500de24bc4ca90bf003a1aac41e883b153a29d45228c9f22e62a0c4368ae3148a2d7c70040a580de004408080a5125e118c2a182170d5220f45558a751356180c61886d9045a046c4d540ad8c1e34bc36c40a5820201bc09480ad12d602940a241718e1a11841e78fe6825302b4150810100de24bc4d48145025220f20a2c06f0d56)) (q (ReplayFast.packedGroup 6 0x29140088001046d032e008800100de0074355883d1ad205840a486c301de04e4065810e82930044037801d0d5620f46b482d5032e043c08fc279129d043e09c8279023d03be00e80010d5620ec4f38a45107a29d4008806f018a03bc087899912821df452489db02be133c4bb410f803a1aac41e883b13ce291453a806f029204e40b5810e829320ec4f38a45107a29d400e8149014b02940c0ccab127903be008806f003a1aac077883d1ad2253c18c8621002103be18c81390b5a047c0778ac082d7029449d416190ea17dc4aa863f030102963be8a490149043e000896e814b3564687809993b63b044f64071828e00aa008c01101f1018624982588023004404c8019125e0ee418388fd00c21fcc4b540618132006449780610002085c4cf8071014a24bc000810f25ce1e82052c2d5000e0ce430189a922c24b9c411885f0cda058483f8efd0a721ed2038c061133e180c4978001042e25640388286813306d403080110a6602640c590191bf902660da853301320ce40308643014a17cc0b540a5836a14cc05281cb12f600440a7896a83970b04437883c837713ec544896a836b09e404c418b814a07bc4b5814f12f5057e6ac8dc5140227b204cc92f00c202640af816a813302944ac8d69107a1aac1608487013105de4b587f30e4505ae44e8916829f127c400410f8a66217c0b041038a720e3c37940fd82063bdc07e896e8207121c385880112dd032e4bb84df021d00464978011070e004425c80010d5620ec5228d6d217e05844ac401180223f8c08180ca829320ec5228001022242f4196410380020074355883b148a42fc0b040cb802243f2030c0011355004607c892f132a004400080c50196006403089ab0d5620f453a8d0f108a1fd441d8a451ab225143be8d07110607747004061814a121c24a8061017d032e4978995003206d400c80a5090e125404cc97b00c320044b54011925e265407c809900c2004416a896b003a0ce400080fd017e13a40bb89ab217e35e439390ab10da3cac3da82b90292309204cc06105aa03144b580fd132a25646b487d110be3414855838d0e961552030c00105aa265410b801d0d4e20f441d8a4501f235a40cb804b8a5a001c59d40118002004400e83bc802300ec366896b0b8e072c1f4811f0d550006065804b0002006403080b7002200be8588297064d004600080190096032c030870d05ea040c0c2801120c2029c25183cf1a2e03dc14e80991c3e0014022844f053e222c2b4802f260503be5e390d68197032c000804b003240b405b832706060c6c25582f50a5a0ed43108260819700040258019205a0ee411482f501960396310892280970334025892e81731c3405c404b8096000418383b911fa1c341508001003221242308185073a1ff422785c10022128c9718569005e4432025c0cd125e000418388fd01f200041dc801901ca03bc2e082a1003a0bd40258397017e05ac13c8e9d0fde217c0a7899480970004183801d0cc226544bd90bf12b2013c0bb8d7910da012a0a7c52909b20b5a08fc83d1ad203ee0e1895481df0e844b540e580020ee41838019002225ac47e85cd0395020e1b184e50db5012e6b4885f0fde38340a48030804f13644bb400181de0ce40a78027009600040418283064e0c6c19893170921020e2d586ab0a6620f441d87d9148a06ea000c14f0096009c08f800101f6397c04183270662124415285330506137c6c4408381ca0a0418b8253051e020c05d40e583161aac072883d1076249c4be893d14ea29144f381a1857e2384149826c831706143868487223a1c7c76c913309a6149c2458927054a1f6c42f8e670c7e00a42f88c6882e344746b6414f804e03ec08f8001029e1c34133839f02fa01842d4859503aa175c509414f81f6000408f870d04ce05f40a78e5f073e01742d491fd1cea3f9c14f8045020a083c0ea818b0cf639aa0a7c0fb023e040c013804b0b5606840a7817104c106862d58281028a0b841538de8829f053c442892682e30c9c18d88bd0661040e133805d020503be07d811f05be012a013c11f01f620e402580010e1a09340be80ef066a009c290839b1fce0d2a013c0fb0002012c08f824d066a04e4077823b004e073407d80010096047c12680ef066a009c19b813904761aac41d8a4513ce05c45cb817d00b61c3441c85a9034214441ae85f10f220d641ec83d30d1e05a43f1435d8b52219c70d41f1927235b449041a18c6a0682013c0fb0002012c08f824d066a03bc386813903e2009c19341f184761aac41d89e702e2291407d8001023e1c340258e670c7e368c2f8879106b207c41c48826866b05f438688390b52018472f83811cea028c33d858e81df03bc16fce5f0701093607d8267023d073625a831b04c20a8c248417185ca0d720acc005039a2f42013c261004e12420a7cd6d0d563b0c4a8411f829e0332077c1af02e2056468b817d0e1a047c1e7840f01dd053e0a7896a82b31c34251811f02e206141e78d171fce03bc6a38629053e0564002414f829e03e20f7cc210581053e00080fb009606bc442897a809709e4025832701f6053c000824d01ae0a0c130835f054e04e419882df09a61f2c0f7831a85bf04e429e81ef0e1a2292126c0fb04ce053a025c2790095082638685a91c3e08240c1824c84131c342d48e1f0412) (q (ReplayFast.packedGroup 6 0x98415286cd0942476c7bb404d89fa1874204403b80020044255828300c60cc4274803b0a8e1b341ca403b802212ac1418063066213a400f803b00021234193862307d2013424882a5031e1f540428d7907220e4c04780f3184a0d947484063803e00ec0088516809b21d42fb82610c7e172a00fc0cd0023004400f8281009a071405d404d803e0a04026828f01c6007c008820b00dd0136000801f0436018c0dc889d107a29341648011009a0c5c31b82e0809b000400f80630592086c0dc889d107600440378281009a04e404482790476043a031c01100de007c1408fa1051e0a940318b7504a5018e00f820b0021007e00f80190002018c4998071045202dc2d180a5124e1de441e883b149a29d45228dc501fa3ad47a78abb05b5029600885a7124a24b411480b7000224cc008801905ea0394008804d05ea006405285330c06168c14580d910be040c41389db01c2214c4268c770f763acc074c0e909ca3ae2074c9ed09c60832070c00109f21b6427187fa81b3004402682f50032029430185a30a8600045558a7522e213e427284e313da1efc2208571145e079c413885b0ce9029627d809f00ff14ec225809480e32494337801080c7007c00c8001002207141dc88751f4225bc03180070a6621d44b4894f0c060d7c19489fe80c70004176894f1cde308a016c38f0439007e038801f002201bc000804d0a8600b449988ed120e124c6ef85a3107a210c5268a7517961dcc49281390b5a249c63681e5111a2014031402d80e2007c008806f000201342a1807f01b204e42d588ad107a210c41d884514ea2ab40528bcb148a279c552810f0059036603f801f00e200040c9823b0d5620ec007810f023d003e5718a451202209c299800e80ff00440268543003e09e4074402d9ab216ac2d6802d054a29243be89db142a057c3ad88f5121e33ec5c6807f0b4606f40ba8a6301b2078c20a4071803e000407080711266241c299889d0b4637f455d810d1cad0226251818504e6091a038c0e1003e00440378001009a150c07a8131023e04e4456883d107629d45228d5911c200b40448070823f0004447817281d300040c980e881eb007c008806f000240a431b8949051a04d2070c01f01c203d449240fd800224cc0268011063218dc491810313fa03f449340f5800224cc483889d107a29d452685a3002201bc02685430272249c245901d18da07946f8860b1246066431b892081c3007c07080010326047a070c0e10262013400f801100de00042a18139115a20f4421883b14ea2f2c52289e71ab200b41528a490efa276c0af890f0b4603d44f68609187a104c3358007245500b6484871f127a168c01640e1803e0004070413580024ad44bf41318002007c0c98011009a150c31b80e981d2253a07ec001205213ec8fa81d5000e0bac1d88f5681d3000481481931216227441e8a751ab2168c037813922a2122c016cad903c9007e074802d003d003e007932110da1ed200fc8ed1bbe20ec5228845154a20f453a8a4d0926004403781df009a150c7d08921124a0004499877d193a28543ad8721015e04e400f892701b231b40ba402d81d200b2077c90126422522016c0ef005a0b6407e86cd04761aac41d89e7148a292441e8a751ab2202c6b6800111e625b46f987570bea052a07ec01100de3e8449d802d802201340378fa101de077c2a181390b561aac41e883b108a29d45228aa51ab203f405f815f1b8a28043ae802d02ea48140c588ee81fb16ac0fd81f081df004403781df000203f448086ab1ada20ec4ae8a4513ce21d44a480af149204d457e88b881d30044037804d02622494008806f009a04c47d0816102e203a40a4911d017e1aac077893a82930044037804d02620cbc0c28001094609cc0d0814909a63df43708fc50be20e246f99010829306842518148834308648fa8f7d0c3e1b82044ce670112198c13289ec82e701c449d40e9927603a44a7417182c20044037804d02623e840b9911d02e21aac41e883b14ea29144a780bf02be24ec0c5c77d078505ce27d905123e90586008806f000203f43558d6d107a20ec4ae8a75148a279c43a894902c2068412f41618002004403780fd0d5620ec52289e71ada257443a8949026a20f453a8a4d009a1b344d882bf02c225fc0b5cc6d01a9058625184fb029347d423a82230392069444c83e1056d01c615286a901ea20f441d8a75148a279c6ac877d149201c2077c83d107629d452289e702be1df415a40e3a56a094a026c04d017601341408011038a004402681f700de04e42d6821e8197165c36b84df12ed029674e897e809b02944928001014a24cc0268019003a004406586a70b36168c42340cb814a24ac02680190002004441d8a451706395c33786cd01c50296026801900220ee400081c5003a029417186a6814b00440268019077221d40e282ae809b0074008806f0d5601344958cab0ea1013600e80010d562114552883b13ce291441e8aad14ea004403780ef019602944cc894111f23564152877d149201fc02689db0ebe057c4f6817512ee182462481390dae01f423489d6814b0074355883b13ce291441e8a7500de029409c816b003a0004355883b13ce29144a490bd054a3c0c52481730d49029641d8ae313ce291441e8a75000202946e840cb8292032c4b3410f95c6) (ReplayFast.packedGroup 6 0x1e44269812b06b20734011819506c2076c0a188a709be138c4be8a0d03bb2b4473341db8b66387c7b08cb305760a6414f8045000a10a46694195802625444ad890b12ae4074640819515c10736000805103b645b20e5c70d014e192400380290be2344c36b818309a6137c3088951114224f2053c001014e17ac47441bf834600dc0df81c580020c3c12541bf8e1a00e405387d70b5620540b7879106b200042d9830f178e1f5c58c82cb0ed6446c3b241ad8002256c48589570b423eca0d2c6ab14ee032a0d1c001006e068c0d6801b04c61aac41d8a4515c606940dac1b5035106ee35581b5816e06060c08940835b03447d080f281a300043eb84a50b660c3c5e389d300461dd40684017802e1daa0d1c001006e068c00d801d0d5620ec5228ae3034a06a405b8001006e04e40d1801b003a1aac422883b148a2b8c0d281a90fea20f453a86611282250c89a917122e63afc4368bce835323e457988ee834b23c48538be91271068e00081390b6600740d083591fea1e4422985f102de19246d841a180021f5c2d98bc70272274c87783ed036e093c178419f92fe3bdc74e41938002254426f8f4f1f7a3caa0c7c4d30f71062e000831107c505de021878f12d505d63548a77225105ce000809b094e331a0a7d33312fd04d6000809b165e43da023c0471331047e08f80f281cb0004072801a823b4ccc47a40e78026255c070c0ad15c100de01b80f88113000426f84f51ef500de0008959006e047404480e10d5625ac00d872281c320ec0708a450716209a044c11d026a00dc4ac808901ce053c35581771159053e55d89aa81cf000418780e71aa610341f0813722c2053c21e85331bf9053e0a7849f00460ffc2998ce6826f0f84021861d0f1e04da08ec0070239057e08189fd135504760448959006e04d408e81bb12d6000400d90b50c5d04760008135006e2564044830f02be04741bd92fb1ef63ea497c411d800202244ac8037026a10344b584fd02be01342289161023a17c420f81730a4e07bc4bd41738002134404a812f0b563ce47bd411d800211441ee804d09fa057c9438173023a00041878b3b20fe149c1c780950b561aac41e8a750b4a3dec1ac89ab19fe27f44be4173800206c443e415f8002150c2318439023210f420686a908220f8441e8a75026e17c436b86d906c22eb209bc00122ce16240d882e8826b00743558a9d026a0074355883b148a00dc00383a6806f25ac0008089006e04dc0af81730e1a006c2d586ab107a20ec53a8a451cce25ec31f8eb50be209020b9c137017a25aa0b8c001008200fc0c1837b042505ae7a6897a817b000418785bf017a05861bd8d0282bf06fc044414b9efa081a0a4c001061e354c31a840d07c2143465b4137803a1aac54e8135803e2652098c01f1281047e000830f1aa64a4201bc001011225644b5811f0e1a06bc01b8457055a29d4098801b0b561aac41d8a4512f64074042810d0c8e18d428087e30a4e34d2098c0fd0179047e0008089115e25ac00e86ab1076291408f80f30ab9047e071855c821f0464087811f024300041f0857d01a5047e00084fb040d046600084fb03060dec04e814117ce042a087c8cf0001043637889dd145e14d44a340fd80021c3418780410306140492b88a3073902f600088af01ca008c2df840d07ba02f207ac001061e471467240f38b7e03942528023098a00042df830f0f510396000830f0b7e0782071c001061e354c31a840d07c2140c83685c881c32aec4a440d980020c3c01f837b026e471c978401f8026007a069cc6f218d022604480f88163124c73f8210814b0aa47724089814a02244ac8945254625ea017c02f127901be49c806f12a202c40cf40a5800202240528959128a0e2c7e388fd0173006c4b540a58002022405284fb045e25644a288fd016f377c4f48210816b000424f8df6814b022400e88c90d550226044899e811f004c2998993003a13643558a9d14090226000830f12b202244bd82c1203a32ac245883d1076265453a8a4522e202140818a2f01aa27f42f086f30de2097432289ab0a4e26a4386866503f215943f1817d08760012044c001061e354c044808f1fbe1a1c4b5805900f2010c47e87230f1e377c01e8994811f000418786a9107a20ec55d8fb31356097c4d4896b0e4602e400e408980020c3c6a9808f1fbe25ac02c80790086104447e87230f1e377c4ca90bf107a20ec54e8c9f14ea29148b881030111023e000830f0d5220f47d98007135102264368e00810b13cc3a4407187d205ac4bb406f800225444a78499003623c2032c0010cca1c3418780d30be205bc326869a80c700040d681a31efa37da017c1211949008600989930d7a007e26c84da803300047ef830f000e267c0008fb31351004e15580008023265c2fa89988003004400f80130032000401780630969000600080130032007c17a80110042004400f80130032018e33780d6804318842a340138022004c0108063066200440008283091a2d3405a403b87124042009c011003e004c0008007171209e401d40638022007c28b80128077000400883270a8e098403281a880430044009801f00021234193854704c2077c6b4879510be040c77f873b0eda3e84218849080270044000848d0026176401d801f064e1814337849104f6166c010831b0232))))) (q (q (q (ReplayFast.packedGroup 6 0x6de01981b7110207e4330815302de1aa461e883d107613942718aab14ea29144f380e70db20d641b081bf141a00b40ee807083f3198401981f9036e0786019888102a605bc356883d155620ec4f38a4514ea118c3c880e706b206fc0ff806982a605bc61e803300e2078403441ff975600020dbc03303f22d940db41f98002007419d823a836f00040a9816f0db20d645d581b683c30d84354883b148a20f4555812b045a105c2a18d05141a12ec0e0cad1021901c60388946837f000444090ef032206f64b68f8d12d1039e0b787b90db204ac4ab841701cd06de0008033004a00dc19185eb00ae417c09181bd0e1a12ec355883b13ce00cc12d894e82a700cc0db81e10c0a1aa441e8a75000e17740a98222836f00cc0f086050d5220ec4f38a45000e17740db80c1000200cc30286a9107a29d40df86d906b22eac10941b78002004c0f08033038209ac30280370d5220f453a883b000e17741878bc721ee026c11d825f028e06fc61e86d909ca0d6416581b7046a2aec57041c18066078430286a9000e17740e0894f02a72aec0a941c1806e02ac0ef803303c21814354883b13ce291400385dd018200cc30286a91576004c4ab81c1127107be00e821e815700042f58f41189601643298043080e17bc055822b259a062a060c0c112b9078e41e8a751d6a258a0f0c0370cc2001c2ee803303c2447474a88810d5a097c41d41e1800200cc01b81b51102198400385dd0d5220ec0f0833b0535078635480070066007401e896683770004187833b033d06d600085b50655068e01e8976804f137c013412585523932060c071129101fe019894e80e30aa409240499bae2522023c0470c062e82019c001006600dc02485f100e201fc09c80c10036068a060c001006e01fc09c8071009217c40198c830182068e2ed81a28183000494481a70b5a04e47d888ad164a20f41fc8a75019501fe0008071009217c4019807f003603042d581a38d5620f453a86d70217137c04740c1800201fc00d8071009200cc01b85eb043901fe01b8033009201c42f8866f0c621aa461e84df011e068c0f04071800201242f88033006e01c400381eb034e042c00d85ab0d561e4441e8a750dae04ac03f85430181042e00081eb034e16b419985f1061e320c5e3840d115a20f453a86d906b23dec4f78e5b0046334c3b540c18b561aac41d8a45107a29d401980c10216040c0fd85a313fa243a085c50b12b903062d586ab107a29d436b883b006608344ae8951127213c40cc407f8b561aac41d8a45036a0802038c049006600dc09c800703d50126019807f009216ac355883d149a01c47d2808f83c62542038c0010092023c03f803700e206ec2d681a725ca160c1ee81b30356011497c810b00f6030402d92f4837716ac01986ab1076291441e8a7502c606ec2a181f9041a16740fd4071800200dc18781ef000200dc019808f009201fc2d586ab107a29d441d8a45061e29340b787b9225219bc31881ad06c201c42a181e585f20d8409586ab1076291441e880b03ca07c63208f2d067a178a0f2c97d03ca246209fc7b922520d6c849811101be15d47914049811e0e04000808f006e04e40b7807f006608c4024849f09f6458c05a878f03e218c42db813f05f21c0447f80b7128d07c600083230b7607245ff404983e201242ce81ff12ad08c60008037027201fc187822986de4d1c0e5c0011e82016420283db088a140c216408f80fe00cc2ee81cb000e023c2d586ab02a6084e41d8ae30425088e4a88a4f1d69087e54e801f12aa2aec4cc408f800e072c03f8033006e04e4047821d8c621aa441d8ae3043303bc109cabb11e24c8449c408f800e072c03f8037011e000424f85bb00b214341ed84511bee018c21681c90bda319a047c037027200cc0f880490b3a023a106ca45020607ec4fe893d016223d20fdc901016e25220fcc0330d5620f453a8a4d12ba2544527893912ae4074636859d033106ee2d586ab107629141ad81bb035107c6354883b15c620f453a804903e230f436c812b03f223c48538729127107e6354883b148a20f453a81a91be23bfc08180b1013225020f8ca4f0c0607fa0e5c001006e01fc187866f03c216ac00381cb03df16b43d592e4839700cc35585dd0c62072c0a941e1800200dc337830f0272067e1b7934680ff0004019803700360c9403c8c8f013e068c0cf81e10c6205bc03f86a9187a20f426f81ad03c72aec4bf41e1800216b49728ca10b0501fe000801b006e0c9404f8033034601e4318816f0d5205d461e883d1076134c5268a75035a29141b0807f00e3044406f8eff176a01c20cfc05f006e00cc32a8075115a378c2cd883d000e067c0e5c1bf187a137c55d8950837f2aec52741a380020c94647807902722eac966863106b20de47c0902302e906568fc80008287122c4a8414180023df42128044820f0d644ff405583fa14f40834033800200dc0d181bf00361c3405385ab08ae16cc355883d107629d4522814323f247f402280550be21b5c26987e30a4e00cc26f82310de500ce00085b323f247f402281830e1a029c45388a31c3e001414c803280ab00042d991f923fa01147fa8d0303061c341208f611c3618fc0d582c500aa050473381fc8287000401b81a3037e006c38680a70b561aac41e8a75107629140e5816f0f72) (ReplayFast.packedGroup 6 0x20f453a8a4d011e3d3c1ac8088802300cc0158e150d5620f453a80110be240fc36b40118002009c01580331c2a1aac10f883b148a015c01b92c3111e00440578c3d040204441b38e0f000e0c32057c011004e00ac0198e150d56087c41d8a45000e46fc33f8af3220900460008033004e015c01b92c3111e00ac70a86ab043e20ec522883d14ea2a740ee8001052203642068043000e0c3c96180af00223ea488a83591ef64bc48f0815d1cb629a2057c0c5000e004433f91151a0a1b54296831e8057000407a8057005602dc01b85db0066009c7e8888f0d5a20ec57180af043200041878d531c760e0207ac0af070200040878057005602dc01b85db0066009c7e8888f0d5a20ec41e8a75015e177407a8c3d0db2134c1ac810c821f000402b802b016e00dc2ed8033004e3f4444786ad015e043c33f8abb12dd043e00080f507c2043c7be91cf2425043e00083e11fea177441d80b7021b04347bd821304bd043600083e11fea02742388c6f008a06ac11382cb07920f1c78340f580024a1c712814a816f000419284a324c102be000802b0a8600cc0138057006e3f44447846309f6046411786a9107a29d405785f11c7630f436c812b016e320c214810c816f0004013803300ae00dc7e8888f015e17c461e86a9107a29d436c812b06b200ac08c8e3b09f608bc2a1846301ea15ec877807f06c22c9c05b40f586ee10440878bac815f000401584fb045e015c01b8033004e3f4444786a9107a29d408c854308c6459c07a800701a602bc9438c3d0db20f840959103021b011411a8b27021a02de49d81fb1b1a02dc8a2410d92ba256c3208d8c81eb000423e84790afa2862057c001006e015c0158033004e3f4444786a91076279c52284fb045e001c069928707c2440c882867f13ba375c057914503f5034e6378000805700040158033004e015c01b8fd1111e07bc354402b800200cc0138057006e3f4444786a91076291441e8a7501ea30f436c84d306b204ac01580d30af215ec23e847521de02742438e3b237e132c29884ed021a043e1b0894e821b004c41d8a450219034e00080130056009c0198057006e3f4444786a9107603d461e883d14ea1b64095835909a6291406981ab17ce161c18e90ef013a10a42ed83f1056e46fc09084ca81a7000408784290afe034a087c5c9000100ae0008013004e00cc02b80371fa2223c354883b01ea30f441e8a750db204ac1ac84d3148a001c015810f03564a1c5f3831d21de0f8404e85db237e132c02281218a6213b411a810d941a2b8450a810d0c8a25b2087c0010242172207ac001148a17c4003802b01ea06ac94383e1218e440c12240f582420914034c00105220364206805b8a06081a015c0010b0616048b381b303560f8463785071f620a22013c057006600dc0928d1700d2009c015805b0be218d408781e30d55016e00080370066015c2d480692366009c092802b0e1a089402d817d02a6076488e84650b2500ae00080550c6a060c386837b0b5206540fe81251a2e03b445388a3000a0a641ea83890c22149c88e8a90804f00cc03486611c2a1aac41e8a4d0056009c23381a2805700cc0348e150d5620f453a802b01ea1b5a015c03300d2385401b80570d5620ec4f38a45107a1e9c5268e5f0be2002c10281810c0217fc0d28c37036e375c4ee8d3b06c619140aa802a836f004c16d8950834b397c0d2820080d300dc01980571cbe0e0403440558b52160420d805482a700041878153073e0f4a07ac033207d002e00085a9032a0c3c00580f4834b17c42d485810836015426980df0daa03d41b3838b13ba0aa42ef834c81eb00042d48581083646cc07a81531ef604bc26892450a7e05d60b3876a82a700042d48ff5164a36c432780171c3d03d60928d170b5212cc07a40558b5216040ca870d044a14f40be80551a9e0112092c0010b52167a087c001090e00342ed4069800220e47fa85a9032a011404e8be7021e141c1668479064a11a202bc05702a601a401986050d5220f453a883b148a202c09f854302ea2aac073816f187a00dc88e81e500e300046f989dd0de224ec1c4901e80d3000401980570c0a054c354883d155605d41ac8069175601c418781bf07c631bc7bd4071806608ec02b8153090101a6231805702a600cc30281750d5220f45558a7501ce0d840b7883b148a0d6461e806900e2150c5d68411024e06fc0f08163024a3992093c059000101c602b80330c0a1aa441d8a45107a2aac0a9817506b200dc124852d157a132c1c48fa7037d01a6000801d047613ec1174057836e054c019803700ae049c70281b7006644740a9805711021aa441e8aab14ea039c0b786d906c20d8c1ac883b13ce291401b812709a6345c330903f022e01c408180ed00d207440e08a0c81db00043868325253a061414c829f11460f4c00281650a7a03b41f380972225045e000830f0cca0f9c29e853b2671015e00081b702a605bc0198037064616d41508117034a07e402b8f410fd600920fcc0010e1a0a8401b85b5064600cc10e81f8834b38540d2421d80020d647fa8791090e098c2f4870d030a11548d08568822f000401b85b5064606dc0a9816f006644743558791107a0d6453a89d30f72134c81f870d144a229c3718025022d07e6512916d0dc600940be8117a10a045a0eed03f1879)) (q (ReplayFast.packedGroup 6 0x3d405e80ff0b56001404380fd922a0c2447d4005800203d407e870d05320a7c05c81fd008a184445383c1000a1014268812f0599021e0098fdf0d4e20f45558a75149a150c00880650dae1b64095822d09e2245c0568309010d03fe00084fb093e02d423a847907b6440a07ac0010cca1c340c290610172159427e81fd1fea0a7c94e40b98a7616e201dc011007619dc000803b0171022e0008ff522ee45b48428285235900ee02b803b0162000445782a100ca022c2d580f50b3625ac659863f19e225ea045c00103a6127c4b5403b80ae000400882f5115e0a84032808b12d61c3402888e90c7e03fc269803b0ec503fe00080510c7e043438681010dc60e7429d80fe82030a84080810d0e1a0d641d586d9109a2914377852701fe2142045c01105ea0434045896a821b00041508185144a040427e8ff4821724f418088f481ff000407e82a1020203fc20284d1025e28c47bd83ab14d103fe0008ff521ba011207ac6a70d7220f2064c0b91aa1015e02b80c901720002064c6770021030647883011271015e0608057019203ae08f896a819300747ef86a7107a07cc4ca405780260304058801d0022265429484d900ae281447e87c715ca3d94064816a80af000402c801105ea354c06088af003a14a426c80c70d4e166c4b5845300ae05bc3dc8ad50ace21344ac885f0f760d3c4134057800213641508d1300ae0e7434c863f1cce30ac43283590fea1cf40b68834818f2a7400f40c18182031c07180f312d5037e47e80d58612245a063c0c1003a3f7c3538019107903064ca8001115e02c400882f50182001c06388530f8e1fa44bd40c782de2f6c4bd40c18002016428183fd0117000402c850305420f6c23e80c1058e071c04540c18002016428183db0d0211f2058c001015f01e44b540a592260bfc4a0409192820c0447c406192260c2447c4057889a192c34c403782de3afc3dc86d901be13b41b08d05005d009e000831709260d0c12c4011802202ec00880270436051401b8057014a0004030803700ae0044013821b0d6606e444e883b15c6000409c809104a50186008803700ae04e412980270436018417288131e5a001c15840a580020a3c0d3801b037209642d180b080c3000401b80570b5a0044013821b0d66001c0dc82b106a222742d18369107637f452285271e5a0e2417d8a6906420c3c0ea8f6f03663c3c10140578022009c10d81ed13a220ec522805700c20b94413406180ae0044013821b03da0184000825313a220ec5718091862e348c2f0407f901607b410d82b106e63cb41a287da80c3000401b80570022009c10d81ed13a220ec5718a450cde209c1c48a69064202a409a80611ec9015e0088027043603fc0f640278022009c05d403987123f82013c0010022009c01b813904a60514092854103720964257883d007228741474039824a04e40e280f2804f004405d8011004e094c0f68145006e015c03f803905ca178201cc2530fae00e42d58091037101fe11081f680af094c0f680570a86001c158831705822dd441d82a9148a0a3c08180390586100c52182dd13b5015e12983e90d5620f441d88450fea015c075828e80af07dc33082d505f6031a013c011004e02ea017ca0d145e0532013c001006e009c2f5802f00671c34053402f802207b40dc81f5107629140a2803703ee00ac579828e805700042d9830f0fae0dbc24b83ed002d009e0088145006e00ac0138815070100ae474826e804f0004013828f00360dfc17d8ac4804f000418787d70451004601980270056062441e8a75005e17c436b810b005e009c2f8805700661b641ac80c1111e1aa441d8033005600bc00885f10dae029436c911d015e01fc1b0812b021e29144be89470efa0352060c8cd000102be013803312dd029601780110056009c02b8033006e187c30e911d0d5620f441d8a7500de01dc447820d00fd01de7d8800080df0004024c5af0b3d004600085f1002200ac013803700ae00cc18786b31906223c80386a903fa20f453a86d906b23dec08682cb025e3ea42bd800706a2134472d8eaf14d100be0008027005600cc02b80372586223c354883b148a279c057883d14ea00bc36b86d9025601bc4218bcb01ea0d840248eff02ae447406a4049936225fc0248949099613c40aa8077141901be0008033004e015c01b92c3111e1aa441e8a75005e1b6403f8361005602bc88e883b148a279c2ee80c10dae04ac77f80d512c500be00080af0066009c02b80372586223c017867f014a4412017c001015e00cc0138057006e4b0c44786a91076279c52285dd01821824305802f0daa01bc1b180010066009c0578057006e4b0c44786a9107629144f380c1107a29d45598001005600cc88e80af004e015c01b92c3111e1aa441d8a451dfe035477f83a5127901be354883d149a00ac0db402f8002009c057803300ae00dc961888f0d5220ec52289e70bba030441e87a714ea00ac36d806f148a3bfc0818a1513fa00bc506406f800200cc0138057006e4b0c44786a9107a293401580af1076291453a89390efa01ba057c0010066009c02b80372586223c3548843179620f453a802b0112001c05786d90dae04ac07a896d12de043e41d8a45107a202c0f8410d80020c3c47140f5802625744a8895b03a219047d590c4815f00cc01388928113) (ReplayFast.packedGroup 6 0x42ec41d8a45129e25bc55d800700e1014e0008043005e407c1c481cf0d6601e40028605223a1a9c41d8a451de61bc2021c001005e40bc359800d000a004417a800b1aa6016405583e3008614341768e5b0f1e06741668b990c0a0d640c8803706a5012e060801080932be477f83a4805f00040178011015e19da017c001005e1dc44b5403799d61a9a017c00d000a256401788fd006e25ec24c80f9042e1a9c41e883b148a29d40af403780020164006801105ea354c0bb402f800201e42a9911d12f642ec00ac83d107629d407c8a4502bd0036000800d0092005401b80bb000a007430286a7107a2aac53a883b148a00bc0f78006805f00148df802f02c500de0008011002a006c0488057003a001412b883b006e291400384cb002244d48538301035100de54e813b060204c2017c00522e618140738ebf22e23414017896c802b0004006800500220bd4359901f205e0e24054866f0c0a005425d86a7214220ec5228ae306de11a485e8827031a3cb40038ebc802b00040098005001a1acc3378605203e0e2416a81df00220314185801d0f461a9c850883b214e42f45228eff02061cea006c011016219dc4b580010ee202c40028217132a23f424d86a710762a74522804b003e03e2005c55300010016000800b000a004417a80151aa2006c006833b030a00dc2d48195238a014c3278e1f0116115428c83e702ce0172045c001030a495c022913b012e4672029c5a90e1a014c22a86270d29014e00085a9116d00de000800b002200546a8801b001a0cec88e81850e1a345c06a82f5110200dc3538087107a20ec1ec83d714ea29141ac8ff507121b6422a8c330de100360008015001600446a8801b1a2e035400282f50d96029400e80530966003403d86a70b3622040ca91c50c6a0114592808d13de03dc28e8db080f7029406a883b19f20602029c001003a004417a80530b52471441c8ff513dd014e00888810d4e20f40638a75000e0dac36c802586b207fa00ac0010016001400882f50b6a0a8400a870d00f6015c078802500a61a7434f8e1f011617ac215817d07963232078c001024a08e438681cd11d2014405383591fea10ac31f8e1f0db212c4453407b80021c3415085b500f20cec4248a251fea115467091a11c3e05a41f34015800a049400882f50056002c07980bb002a02442348067021613a403d80cb9d2a1ee203dc01110a621345728a45076606a4180893a80cf0004092818c802b002c002812501e602ec15080151d2a05bc03d863f1c3e032c1c4855706b220ac4268a4500ce253a065d03f202101ee00280f3002a004417a84b30056041c000807b000a0494079801500220bd400584b31d2a02ec0b780fd0856107c15085b519c20074015808d01e202a483b810d0196214c24e896681e3000407883c521c5043698684d081fb01ec15080050b6a0324079801105ea00ac00a84b301fa041e0bc81018002023462e80f081fb16d40ac407b80020014092800b01e6004417a8e95005616d403d82bb011a1d0a03dc0011fea0a8434c845900be4214119873d02fe459402240158002002c002812501e602ec00882f500560a842da85eb036a03f434c863f1c3e05bc000809b18ba2eac03d8359002a12c436c40fd8002026c07e874308b205fc8428e3081fb000421184210b9103ce0008005024a002c00882f50036015c048805b102a0044005809100ae042c274801d1d51016e000802b054216d42f580590002114c1ed86990c7e15cc02d40d583720bfc14740c98c9e112434c4057851e0c0412c402b80020724988400b8002001400882f500161c34332802b00ae16a40ca81c502e2011431a85190d2a0f9c32781751c3d0176046919c80af00ac002801105ea002c816805706de16ac0118065002e2204353883d14ea00dc0728116802f000440a81db00ba005a02bc02b000a004417a800b205a1f5c07a8881017600de88e86a7107a3a744b1402b800a002c81681490375002e002902d00220bd4015803701e6397c1c080010b52002c0b08634806f0014816801100ae00ac002902d003a0044064806101a22204767883d1076070c0638a75148a001c01b40c980560014816801d00220bd43eb88810d4e20f454e8a75017a03248508001205a1f5c68b84b3001a027c64780d521f22d4c12880e5800e063a06acbd9011a0002064c00107120c8466f8a68817b3a74039c01f12ed00ae000800500220bd46a9802b10721032015c005205a0044015805780ca1f5c05d402ba05a0074039806100ae00ac4404073800240b417a8d530fae027c647809b06864b3444090f706b22e4435381d521f220f41778a7520ba0dac36c406583720c2412c405780021a9c41e80fd05ea031c7d980070077445c48c400581f20004008803b019225ac008803b00ca008c0028057017a3f7c03985ab01aa0472039c00100e63df4286837921e2237c7bd4073800202d43958ff522063dea032c96b000a015c01d88db09a603940c2870d1612149c00882f500ca31a4000833b0006134c38682f5030a17c41b58101083a041c1e9839f0c9a01cc2f7410780020d641d48c2b0c7e17bc0a883208203000419d800308690196823930300ca0e240834005800200ec00880050191021e000833b05320a7c05c81fd01da46441f3400592d6004401d82f500ae))) (q (q (ReplayFast.packedGroup 6 0x42017c001000a00b6089911c8033000400280150226006c3eb88971fbe007436680130d5220f45558a75000a0ce40b787b90f22424c20b812b01c10056000800502260c941b68079144a02ec70a86ab107a29d481f80cb12d5004613c8004801b40644d540058002001400882f5001a006400a802d1aa200bc7d48039007e010c2ed803b0d4e012c447403b80ca2aec003803b107a29d42fa810f19fd012e00085ad009601641ce876b03ae4052025c7a90001010e0088005001a00b40179019005a00642d58011001a010401f8005005e0194353883d107629d45228df1010a371455d8007145e41fa020c90f061223d201fc01111e20c24485403980020044002800d005a00bc6a880650046005400c829100c2422406c840d094a00e4353859b111e0f741ff4039907a20ec07d8a75148a3afc6f88d051dfe0262016c001001a0044016801b213500d665c890e805b000400a8019001a001400882f5007e010401681450372086c2d18043013e323c01a818500960c5c1828053107614cc57190a10072121201ac21b0372168c12980c503ee0bdc24a883d10760bec5268a4515c621b40818034808703e4016c015007e010400c800d000a004417a802d013e323c02181850096014c02c888f0112453202cc4470b5a0f741fc405389fa14ec20284d080974384518919c8087004417a802d013e017c64780150032003400280430096166c36185a300ea14b4487891909d21f3a025c01d000a0064353883d107607bc07d8a75148a001c034897724562e0a021c01d007e25fc4cc887319561a9c2cd888f164a346a016c015007e00b400c896b001a001400882f50086406402586a7107a20ec5268a75148a014c55d819280a7114400384fd1676149c04a404b80321332021c005135500fe000840d007e3ec2016c019001a001400e89ab20321a9c41d8a4501f60e9c55d8006802b00640068005002218c400a80650b561a9c41e802d00b200bc31886a7107a20ec5228a7500d2012a017c9010612246a016c005005e1a9a00ac001000a003400c8011018a005436580d5003601c417f893a802b004400680c5000a18c400c8015028a094c10d8317060a20f441d8a4d148a2b8c03f8eff0206001c2998034802b00140068631003200b43538015005f4ccc0474015803200bc002800d0c6200b4353883d1076291453a801500220bd404f80430096014c02c8069820627f202cc01105ea001c0d64053800a25ba025c6310d4e210c5e5883d155625fc00380528087017c0c284ad0896010a016c01300220b5400680c5000a18c400c8ef70286012c4298855109a31dc5e58a450f763bfc02c802d142a276c3cf830b091625e43018eb30a6603a441340599dee001c24580538c62243c4bc860312fa48ac09681e713c9012e00a801105ea027c0178019223a112c0a180051dee121c02f81850a86003431880430106122c025886110c631dc5e5890f12f2180c36b84e3118a19d40f385708097020c77f802d13fa276c4bc812900b1010e05c80e50ac1005600c800d000a25644bd8631002a1de2017c005001a18c400c801100860194844802e80870064002835b001a18c400880c5003a1a9c41d807b148a2b8c16a804303ee086c17d8d051dfe02ca021c019000a0034318801d005f1a9c41d8a45107a202c53a821f000e04fa00cc001001a001400882f50032008c0328d511aa600bc20680430a1a1cac44788911d9e20f441d8a75148a012c000836f1aa610341f082068097001444783e108220ba409b895920fe25bc1c7838d1be20cfc01b83631c01010e000802f00220bd400680191aa2354c20683e100ca0014030801d0086223c76780c70a061722021c0010022003401781390952245a017c001001a004400c8d5105ea067c06f401980020034002801105ea026c0178d1700860064167900b0366012c06a80f91f62014c04f83e107021d8402f865326b9012e000801105ea0034002802f1a2e010c00c809b059e06cc00e900b111e1a9c41e883b03de29d4522804b00a7000403483e11f61010e000818517ed00660008005001a004417a802f04d6026c00c80d5008603e200cc001000a003400882f5005e223c00e86a71076291441e8a7504d6026c00c804300971b2c0528ebf1a0a012c77f8df10131012e684909c808700045e390f680330014006801105ea00bc447801d0d4e07bc41d8a45107a26544ac801915e62512017c0010136006c0b98bab259a3f0c7fa83791f020fdc0a082ef05d6140c00e9008801b001400881df001a150c017804300a6022c02b810b0096420c2d5806f08160efc30189d90b3a20ec01b84f309e229141b08eff0e2227b490c8aec81170004029802f03be031403c806f01760014008894f00e3004c88e90bb107a20ec5228a7512de37c477f89631b8a021439789ed0f460f0c1854059a2e21b5c04189ca80a70004021802f001a150c002801108c63f4400580570816012c84186030b3a014c767823b13b200dc1b1836115761f9c208805880a700040088043001a002c02b8005210600bc7e8840b0c060bd402e8853109a2a745228f6b00a6416202ec0010dae1b642698359016a1a0481e40538022010c006800b00960e2c180800521061bc441380072289010e017866f01760004029802f000a010c2d5866f0d66) (ReplayFast.packedGroup 6 0x542ed86a910762b8c99980410b520654002805f002a02141cb80e7012204bc107400f8026009c09c8005002200ec00a86a90bb620ec5718a45153a0ce400f804b001e1c744b6408180be021407380d91582014c72d404b800a01bc02f85a910720654022808d00fe01d405181190afe37fa023cfab0149006e00d808e8083005447a93211279009e013803b0d5220ec522800522c2399c13c4001809617040008c050c6a01fc04a4027800a0104013849901bd010600286a904f2010441d8ae3002a14cc3c94041800a004c044897b029203aa013c01511f9006e24c80808027004c00a8259004e094c24c803b00361a9c41e8aab05e5006e009801b002a09640138253093207b400280410022011c0dc8065143620ec5718097051e0214560836f0155025e009801526420962023c013000a017c0e680ba8083004c00a8259004e094c24c81f705ee21143fa8011042a14ac06d84d5019d009e0088013004e086c00a8259018606e40328097113a4c8c14740278022006c009803b0562005405981b900ca025c1478041002607b400a837f03ee009c50d852b116620f441d87d90c8a044a020c70d014e02ea013c013002a0dfc62f81f6803703e4009c0150036009c2d586a7107a29d4023803b0f72004426f804112f2004c4bf4047802a03c4013c011004e011c04bc015000a018e02f808501b20e5c560803797220372013c03b02de018c0ef80110036005400283390086049c057808b0822009c3c78ecf047620f4421883b006e2aac53a8bcb15c61ee407784e5014a3eac0548e34804f004401d816f003a009c353883d14ea027408d4063802a00fc0c580d3012e01a41ac8037090e018c00e4073813a217a023c01b002a3544354883b15c603bc023811711f5011e00a8d510025009e00d80ad002a0074353883d107629d45228ae304be209c1c48fa70232011c2cb402195c6046200dc015000a0ce401085ab0d4e20f45558a7500e605bc3dc80370256041c00d933309c625e44be80c9121d006e00a802100e6041c01180ad0b5605bc01b86a7107a29d43dc812b09a62aac0028339004e150c453801b09e2029411f81db0379041e00a80f18b56001405f80dfa66609e2039c015004216ac353883b0cc200142ee825f04f1009e010807300210086056803b02de00840198015004e3b3a010c0ad007602cc0b78015000a0ce400e86a7006e20f454e8aab14ea1ee409580110b2e138c0878021132e03262a880a48167001402f80150b6a03c409380af054202cc06481070d761c3408a820e815b02b401d816f133e037c4f1929681bf005406f4073802a42243539333153a01ca08cc0150a661172087c01f122502b60618015000a02fc2d5803b02de001419c86a7006e20f45558a750f7213cc27880a5015a267a054c4e509c602b405485708187001402f804301e2043c0614117a642250a061c0af018504565078086822720c441641119dee053a009c01304fd00067cd8000821f1a04000410d83d20002085c6e30001030e0618000820f048c00040fd8026281207dd10f000103de332800081e70cec00040f197ea0002074c40d0001039e7bd800081cb340c00040e18a82000206cd0ef00010356389800081970d0c00040c1a4ae000205ed2cd000102d68d98000816717ac00040b1a5860002057c375000101e603c800081572c6400040a98026066a052c01315c102767d980008137044c0004099a1ee000204bcb99000102563aa800081233ea4000408f80262ae2046ca7b0001022e6a9800081132cc400040878e7a0002042c30f0001020e1bd800080ff0274000407b8136000203ac2d1000101c6169800080d30b34000405f86da000202cc3790001014e0d58000809706c400040438646000201fc311000100e61898000806b0c94000402f80023dc464d8e6a805b243c2d08978804f20f45558eca803708b44bc40198d5629dc3dc4015800200141b683250ad600040028019005a005444b801a802b00040028015003200b414880270037006c05d402d8002005400c8005022600bc44b801b005a25bc01a84df213630c44b44035802625e401a827e805b00040028019005e225c2ac8001002a0064002802f112e006c0898543007200b485d883d14ea150c318909b127625bc61886031b8a13cc0cc402d8002001400c8897003600b201cc631121e25e401a897f113a30c4301883d155629d415986d8805f000400a8019000a044c14880270036426c4b78969207e30c2013c001064a0db41cb8a7b048e0f440bc8243022a27ba00cc00100f202ec000801500f2001408980bf0022447426f860516950056000800502260db419c8015007200640dc82c301aa0bfc44b802705f60bdc850883b148a2b8c13b40198002001401c801502260db401f8d17110200bc00c8897253a00d49998086807f000400280390226006c3eb88971fbe0074353883d153a02f413c4039800201e405d8001000a0db41928a25022601e470a80bf007200ec0b78fb7244500ee366800480730004002836d00f2044c1928a2512d621d481f80bf047a1b5c426893b07ca09a200cce150d4e20f454e8038802b005405d800100361f5c07c40158002001400a8113064a0db400c8d17110200bc356883d10762a745228039030a1c3494e83d30712209c0434039817a)) (q (ReplayFast.packedGroup 6 0x14cc13d860300da13641c2400b801e01bc3668001000a001c00b826100160cc426f801d1da21242005c00104c2001c13d801d09220e2c009801f0956002c18d823b0d6d007e0068005220201b2009c0010922001c13d8001000a01e418d8043002e004c41384ab10be29d402e401d801e40bc7d381cf007e05948114019801a001442988610091005e0068005001e00042f88603016209ea009c00d000a01b46678606802303542c083dd00ed003600180010919000e00080d7000a00040088533001a0cc426f801900261244001800f01c2005a008c0010032004c248800d00221c340078003024a12d42d4819503fa007468b80550c6a020c0c180ed0c220c6c453852718020824130401d8022000c13a800e80330004001800d001e16ac07080d680270044386800f000616a400681c5010a03dc05a81710c6a08940be815280230004002800d066212ac27486610c460fa48f880fd18161f443f787c710da2d7c43c8d7d0f2d000e00080d70002001400885330032004c248800d0662137c001801786362fac7a84003800a000400e801708ae003c00880190e1a004c006833109be00d446d800318ca302458e827d0eca017c099401d8002003c0088019002e004c248864900a212d400e831b05460a5200ec70d001e192401486190b663a0c03b40198002005c3868013001a004400784870b5600d40c280d71db216cc89980030a4e006458e8f61005205a431f83d300be04f200cc001001a003c2d58035002e035c22b8487030a3b6463291330b661c3400986490d9a3a0c1db80c0802f0004002800d07d2188c2558013002e1244198801109be19842a28beb0ace0e641c88f510fde00c2009c00101ae005c0088013000a0004006833109be2cfa009c00d0b56004c1f440178002003c03583468027003c2d984ad00722f1c24b817b0201004600080d70002005c18d80110922004c25a82fd04f2098413e8d808027004c0078007002e00340e6805111d2016470f8b1d114d005e000801301ae00d422b913311b6319405c40138002035c0008005001a0cc425584e900221244009831b2112188c7a88ae501f9004e0008005001e16cc0068331095613a424880c5006a01e41f4918d08d601f4009805f0cd201c2009c0010922098413e91ba802300040078085002203d4816836f0046005c06b40118002035c00680d1001d00360008505000200640008005003a12442558011063612e4006827900250076009800f002240b4031401b806e0362009c00100260066007803301ad004e0008013096a12ac13080110636006424882fd1e7500660098011001e021400ac36f01a60262009c0110002001400784ab008600ac02d846900cd004600080050022124404d826101e612ac009852b06aa34ea009c001000a0044248809b04c20e2c07980130c4600944ff40138002001c1a3401180f6003c06580bd205a026464780591f0240ca007c001019900363038ae5003d00161418001800a0004009800d04360d242d1808903710036009800d0002166c00a800500be004400785db0112065403280bb027247f4129804b008a036c0fb870d00320fb417386bb012604141ab867b0b89006600780010b3600340ca8013000a022405d91fd008a017c00a80110272019412985db0096036c0fb80e50e1a060c6a38e1b0f5a014c54383af021200ba007c01100260014006805f002a00041618875001e094c2d580bb039a07dc349837c802700740088019002a006c6a8800d0026176c355883d107629345718fa500810076009804b0033004c00d800d000204e4013888e8027006c0008013005a00542d5803b000a00746a8802100310076002800d0002166c00a808515822f1c0554013803600042ec88810c620054006800500be00cc0d08d51003a004c13c401b80360224002401b803600040618709002a00342d5803b000a21d41df883d14ea1ee4010c4df04f1006e0028089000a010c00780bf00be00542d58011007605bc911807d00d1004e355803d004220ea007c00d036a02ca006c0f9002a003400780110b5625ec26f801b17f900360078001002a0014044800d12d606bc4ca801d023e09e46a880c70141003e0008fdf042e001402f80f9001e25ec01d816f008e004c386810b071200142a28278808f001402f8015011a0e5c08580870e1a061c0ad92d0802703e4007897b002a013c84487b914ee19e2007c00101863f7a000c001001e004c00a825904a6126402b86ad10762b8c00a828f04b24c840084013801e012c009400f8002004c105800e804f0014044805f027200542d488391cbe0654022807f014601d42bf847b08fa1444234400f81f200060098015001e0bd4000802701f6012c6a840278002003c009801b85ea0054048800500be02240348d511cb60432000c00f05ea004c00a8005000203ec0408d508003003c008800105ea004c00a80050112022c0118d5101d200ec8b085330dde218454e86a71d9e1cac00e4001801e004c00a8005067200046a882d5011a052431a806101c641b425d81970d4d003e008803b001e009c08881470d52210c5e5883d14ea001419c801b19fe3144320812b008d006e354883d14ea00540028339136223fc4be81471e9e006c75a404b800a017c00a808501ce02441c14027801e009c00980110076) (q (ReplayFast.packedGroup 4 0x1c002800d00020044001800b09222e2443d400b800a002c008800d0002005c00a800f0002145c002800d0002003c13d801310ea12d400b80190662137c7c24019801e0214560839700be21d404d801a802f09e40094015a6c20cc2009c00104c2004c001800700020014008800d17120d0438e4013800209840098015001e000428b40138002098400980158662000c0038001001a0014008800b17120d040818f2d13fa214c42a8739101e0d142f140138002035c003800f0002000c0068011000a02140f5827b01fe072c255863100e62ed2008c00700021282005c007000a000c0008888800f1b340008261000e12441c58015002e002c06b8001000a003c19884df002616b42a288270be2302c00885aa801700040078013001612d405b831b0bb60a8a00bc001002a001c248826101ae00040078013001612d42d68139009a0354198807706360bf41088c0d0031005600084ab000e124413080d7001e0004002801302720cc47ca8af2800f000406b8001000a003c00985ad0272001c19884df010a005431f86531cce027c2ed8c0a802b163c00740138d9a0004006800500260cc413d8315000d004e00080d70002001c1308013092209f41c5827080270004007800b010a022c00984ab002a02f406582550281004e000800d000a) (ReplayFast.packedGroup 1 0x1001a00440028003000e2d341984007801e000428b8001001a0044001827b057a1c72001c0010012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h33 h35 h43 h58 h63 h64 h96 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u32 := (R u96 Z1587 96)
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
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,Z984,(R Z1850 u99 99),Z2762⟩,⟨⟨Z434,Z3926,Z434,Z434⟩,(R u71 Z1153 71),(R u43 Z2177 43),Z2893⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4028,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1385,Z2359,Z3304⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,(R u96 Z1523 96),(R (R Z2588 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨Z187,Z3826,Z187,Z187⟩,(R (R Z1027 u5 5) u17 17),(R u70 Z1944 70),Z2787⟩,⟨⟨Z469,Z3964,Z469,Z469⟩,(R u96 Z1207 96),Z2261,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z642 6),Z4048,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,Z2379,Z3351⟩,⟨⟨Z872,Z4148,Z872,Z872⟩,Z1571,Z2662,Z3582⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3861,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),(R (R Z2033 u36 36) u39 39),(R u63 Z2808 63)⟩,⟨⟨(R Z525 u107 107),Z3988,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1294 u58 58),(R (R (R Z2297 u37 37) u41 41) u61 61),(R Z3103 u123 123)⟩,⟨⟨Z682,Z4069,Z682,Z682⟩,Z1433,(R (R Z2434 u107 107) u127 127),Z3413⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R u96 Z1627 96),Z2686,Z3696⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3883,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),Z2063,Z2859⟩,⟨⟨Z556,Z4008,Z556,Z556⟩,(R Z1346 u59 59),Z2336,(R u125 Z3187 125)⟩,⟨⟨(R u71 Z723 71),Z4088,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,Z2483,Z3488⟩,⟨Z954,Z1736,(R (R (R Z2721 u37 37) u49 49) u61 61),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,Z1886,Z2767⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3934,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1163,(R u43 Z2224 43),Z2898⟩,⟨⟨Z612,Z4033,Z612,Z612⟩,Z1395,Z2363,(R u96 Z3308 96)⟩,⟨⟨(R u65 Z821 65),(R Z4134 u51 51),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R (R Z2592 u113 113) u122 122),Z3564⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3830,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1048,(R u70 Z1950 70),Z2792⟩,⟨⟨Z474,Z3972,Z474,Z474⟩,(R u57 Z1229 57),Z2265,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4054,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,(R u43 Z2383 43),Z3373⟩,⟨⟨Z878,(R Z4153 u51 51),Z878,Z878⟩,(R u96 Z1615 96),Z2674,Z3593⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),Z2040,Z2833⟩,⟨⟨Z530,Z3994,Z530,Z530⟩,(R Z1316 u89 89),(R u125 Z2305 125),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z694 7),Z4073,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1442,Z2450,Z3425⟩,⟨Z928,(R u96 Z1631 96),Z2690,Z3712⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3898,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R (R Z2139 u34 34) u41 41),Z2869⟩,⟨⟨Z565,Z4012,Z565,Z565⟩,Z1365,Z2341,Z3198⟩,⟨⟨(R u71 Z732 71),(R Z4106 u36 36),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1502 u32 32),Z2487,Z3500⟩,⟨Z966,(R Z1744 u97 97),(R u125 Z2728 125),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3808,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z996,Z1905,Z2776⟩,⟨⟨Z453,Z3944,Z453,Z453⟩,(R Z1187 u32 32),(R u43 Z2230 43),Z2903⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,Z1403,Z2368,Z3320⟩,⟨⟨Z845,Z4138,Z845,Z845⟩,(R u63 Z1552 63),(R (R Z2642 u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3837,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1055 u69 69),(R u71 Z1993 71),Z2797⟩,⟨⟨(R u43 Z493 43),Z3980,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1274,Z2269,Z3095⟩,⟨⟨(R u70 Z667 70),Z4058,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1419 96),(R u63 Z2392 63),Z3380⟩,⟨⟨Z886,Z4158,Z886,Z886⟩,(R u96 Z1619 96),Z2678,Z3602⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3875,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),Z2048,Z2839⟩,⟨⟨Z542,Z4000,Z542,Z542⟩,(R (R Z1320 u89 89) u122 122),(R Z2324 u105 105),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u7 Z701 7),Z4079,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),(R Z2460 u64 64),Z3437⟩,⟨Z935,(R u96 Z1635 96),Z2694,Z3718⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3906,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1132,Z2158,(R Z2883 u64 64)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,(R Z1373 u123 123),Z2346,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z752,(R Z4110 u36 36),Z752,Z752⟩,(R u96 Z1510 96),(R (R Z2563 u49 49) u58 58),Z3510⟩,⟨Z975,Z1838,Z2753,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1001,(R u70 Z1935 70),Z2783⟩,⟨⟨Z460,Z3952,Z460,Z460⟩,(R u96 Z1198 96),Z2239,Z2908⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,(R u96 Z1407 96),Z2374,Z3335⟩,⟨⟨Z863,Z4143,Z863,Z863⟩,(R u96 Z1562 96),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3577⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1065 6),(R u71 Z2004 71),Z2803⟩,⟨⟨Z506,Z3984,Z506,Z506⟩,Z1281,(R Z2273 u107 107),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4063,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R u63 (R u43 Z2401 43) 63),Z3386⟩,⟨⟨Z896,Z4163,Z896,Z896⟩,(R u96 Z1623 96),Z2682,Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3879,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),Z2059,(R Z2854 u127 127)⟩,⟨⟨Z552,(R Z4004 u51 51),Z552,Z552⟩,Z1334,Z2332,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),(R Z4084 u51 51),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2474,Z3446⟩,⟨Z945,(R u96 Z1639 96),Z2698,Z3733⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3916 u36 36),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),(R (R Z2166 u105 105) u122 122),Z2888⟩,⟨⟨Z580,Z4024,Z580,Z580⟩,Z1378,Z2354,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u96 Z771 96),Z4116,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1518 96),Z2579,Z3517⟩,⟨Z979,(R Z1846 u99 99),Z2758,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,Z1851,Z2764⟩,⟨⟨Z437,(R Z3928 u51 51),Z437,Z437⟩,(R u71 Z1155 71),(R u43 (R u35 Z2188 35) 43),Z2894⟩,⟨⟨Z607,Z4029,Z607,Z607⟩,Z1389,Z2360,(R u96 Z3305 96)⟩,⟨⟨(R u96 Z781 96),Z4121,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1525,(R (R Z2589 u113 113) u122 122),Z3546⟩⟩,⟨⟨⟨Z188,Z3827,Z188,Z188⟩,(R (R Z1029 u5 5) u17 17),(R u70 Z1946 70),Z2788⟩,⟨⟨Z471,Z3966,Z471,Z471⟩,Z1212,Z2262,Z3052⟩,⟨⟨(R u6 Z644 6),Z4049,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1412 96),Z2380,Z3352⟩,⟨⟨Z873,Z4149,Z873,Z873⟩,Z1572,Z2665,Z3586⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3862,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),(R (R Z2034 u36 36) u39 39),(R u63 Z2815 63)⟩,⟨⟨(R Z526 u107 107),(R Z3991 u36 36),(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1295 u58 58),(R (R Z2299 u41 41) u61 61),(R Z3104 u122 122)⟩,⟨⟨Z686,Z4070,Z686,Z686⟩,Z1434,Z2435,Z3415⟩,⟨(R (R (R Z924 u3 3) u17 17) u51 51),(R u96 Z1628 96),Z2687,Z3707⟩⟩,⟨⟨⟨Z315,Z3884,Z315,Z315⟩,(R u7 Z1120 7),Z2117,Z2860⟩,⟨⟨Z557,Z4009,Z557,Z557⟩,(R Z1348 u59 59),Z2337,(R u125 Z3192 125)⟩,⟨⟨(R u71 Z726 71),(R Z4102 u36 36),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2484,Z3491⟩,⟨Z957,(R Z1741 u97 97),(R (R Z2722 u49 49) u61 61),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3803,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z989,Z1892,Z2768⟩,⟨⟨Z448,Z3936,Z448,Z448⟩,Z1170,(R u43 Z2226 43),Z2899⟩,⟨⟨Z613,Z4034,Z613,Z613⟩,(R Z1396 u32 32),Z2365,(R u96 Z3309 96)⟩,⟨⟨(R u65 Z824 65),Z4135,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1547 63),(R Z2593 u122 122),Z3566⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3832,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1051 u69 69),(R u70 Z1951 70),Z2793⟩,⟨⟨Z480,Z3974,Z480,Z480⟩,Z1269,Z2266,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4055,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,(R u63 Z2385 63),Z3375⟩,⟨⟨Z880,(R Z4154 u51 51),Z880,Z880⟩,(R u96 Z1616 96),Z2675,Z3595⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3868,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z2042,Z2835⟩,⟨⟨Z532,Z3997,Z532,Z532⟩,(R (R Z1317 u89 89) u122 122),(R u125 Z2312 125),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u7 Z695 7),Z4074,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1445,(R Z2456 u64 64),Z3427⟩,⟨Z929,(R u96 Z1632 96),Z2691,Z3713⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R (R Z2140 u41 41) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z566,Z4015,Z566,Z566⟩,(R (R Z1370 u89 89) u123 123),Z2342,(R Z3210 u122 122)⟩,⟨⟨Z735,(R (R Z4107 u36 36) u51 51),Z735,Z735⟩,(R Z1505 u32 32),Z2541,Z3501⟩,⟨Z972,Z1745,(R u125 Z2735 125),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3816,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z998,(R u6 Z1920 6),Z2780⟩,⟨⟨Z454,Z3946,Z454,Z454⟩,(R Z1189 u32 32),(R u43 Z2233 43),Z2904⟩,⟨⟨(R Z627 u69 69),Z4040,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,Z2369,Z3328⟩,⟨⟨Z856,Z4140,Z856,Z856⟩,(R u63 Z1553 63),(R (R Z2643 u99 99) u113 113),Z3572⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3839,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1056 u69 69),(R u71 Z1994 71),Z2800⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3981,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1275,(R Z2270 u107 107),Z3096⟩,⟨⟨(R u70 Z668 70),Z4059,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1420 96),(R u63 (R u43 Z2394 43) 63),Z3382⟩,⟨⟨Z889,Z4159,Z889,Z889⟩,(R u96 Z1620 96),Z2679,Z3606⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3876,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),Z2049,Z2844⟩,⟨⟨Z549,Z4001,Z549,Z549⟩,(R Z1321 u122 122),Z2329,Z3158⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R Z2461 u64 64),Z3439⟩,⟨Z937,(R u96 Z1636 96),Z2695,Z3719⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),Z2161,(R Z2884 u64 64)⟩,⟨⟨Z577,(R Z4020 u36 36),Z577,Z577⟩,(R (R Z1374 u89 89) u123 123),Z2348,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z760 u32 32),(R Z4111 u36 36),(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1511 96),(R (R Z2564 u34 34) u49 49),Z3512⟩,⟨Z976,Z1839,Z2754,Z3761⟩⟩⟩,⟨⟨⟨⟨Z141,Z3823,Z141,Z141⟩,Z1002,(R u70 Z1938 70),Z2784⟩,⟨⟨Z463,(R Z3956 u36 36),Z463,Z463⟩,(R u96 Z1200 96),Z2242,Z2909⟩,⟨⟨(R u6 Z635 6),Z4044,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1408 96),Z2376,Z3337⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4144,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,(R u96 Z1563 96),Z2647,Z3578⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),(R Z2005 u99 99),Z2804⟩,⟨⟨Z512,Z3985,Z512,Z512⟩,(R Z1291 u58 58),(R Z2274 u107 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),(R Z4065 u36 36),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1429,Z2410,Z3388⟩,⟨⟨Z897,Z4165,Z897,Z897⟩,(R u96 Z1624 96),Z2683,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3880,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z2060,(R Z2856 u127 127)⟩,⟨⟨Z553,Z4005,Z553,Z553⟩,Z1339,Z2333,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4085,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2476,Z3469⟩,⟨Z947,Z1730,Z2699,Z3735⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3918,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),(R (R Z2167 u105 105) u122 122),Z2889⟩,⟨⟨Z590,Z4025,Z590,Z590⟩,Z1379,Z2356,Z3301⟩,⟨⟨Z772,(R Z4117 u51 51),Z772,Z772⟩,(R u96 Z1519 96),Z2580,Z3519⟩,⟨Z980,(R Z1847 u99 99),Z2759,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z1880,Z2765⟩,⟨⟨Z440,Z3930,Z440,Z440⟩,(R u71 Z1156 71),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z2895⟩,⟨⟨Z609,Z4030,Z609,Z609⟩,Z1390,Z2361,(R u96 Z3306 96)⟩,⟨⟨(R u96 Z784 96),Z4132,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1526,(R Z2590 u113 113),Z3550⟩⟩,⟨⟨⟨Z189,Z3828,Z189,Z189⟩,Z1035,(R u70 Z1947 70),Z2790⟩,⟨⟨Z472,(R Z3968 u51 51),Z472,Z472⟩,(R u57 Z1220 57),Z2263,Z3072⟩,⟨⟨(R u6 Z647 6),(R Z4051 u36 36),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1413 96),Z2381,Z3353⟩,⟨⟨Z875,Z4150,Z875,Z875⟩,(R Z1586 u127 127),(R (R Z2668 u36 36) u51 51),Z3589⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3863,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1084,Z2038,(R u63 Z2821 63)⟩,⟨⟨Z527,(R Z3992 u36 36),Z527,Z527⟩,Z1309,(R (R Z2300 u37 37) u61 61),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 Z688 7),(R Z4071 u51 51),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1439,Z2437,Z3417⟩,⟨Z925,(R u96 Z1629 96),Z2688,Z3708⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3885,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1122 7),Z2130,Z2862⟩,⟨⟨Z560,Z4010,Z560,Z560⟩,Z1353,Z2339,(R u125 Z3193 125)⟩,⟨⟨(R u71 Z729 71),(R Z4104 u36 36),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,Z2485,Z3495⟩,⟨Z960,(R Z1742 u97 97),(R (R (R Z2725 u37 37) u49 49) u61 61),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3805,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z990,(R (R Z1901 u69 69) u97 97),Z2770⟩,⟨⟨Z450,Z3941,Z450,Z450⟩,Z1176,(R u43 Z2227 43),Z2900⟩,⟨⟨Z616,(R Z4036 u36 36),Z616,Z616⟩,(R Z1398 u32 32),Z2366,(R u96 Z3310 96)⟩,⟨⟨(R u65 Z830 65),Z4136,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1549 63),Z2627,Z3568⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3833,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1053 u69 69),Z1952,Z2794⟩,⟨⟨(R u43 Z481 43),Z3976,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1270,Z2267,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u70 Z661 70),Z4056,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R u63 (R u43 Z2388 43) 63),Z3376⟩,⟨⟨Z882,(R Z4155 u51 51),Z882,Z882⟩,(R u96 Z1617 96),Z2676,Z3596⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3873,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u70 Z1093 70),Z2043,Z2836⟩,⟨⟨Z538,Z3998,Z538,Z538⟩,(R (R Z1318 u89 89) u122 122),(R u125 Z2316 125),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u7 Z697 7),Z4075,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),(R Z2458 u64 64),Z3432⟩,⟨Z931,(R u96 Z1633 96),Z2692,Z3715⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R (R (R Z2141 u34 34) u41 41) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,(R (R Z1371 u89 89) u123 123),Z2343,(R u63 Z3231 63)⟩,⟨⟨Z739,(R Z4108 u36 36),Z739,Z739⟩,(R u96 Z1508 96),Z2554,Z3505⟩,⟨Z973,Z1836,Z2742,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3817,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R u6 Z1921 6),Z2781⟩,⟨⟨Z457,Z3948,Z457,Z457⟩,(R u96 Z1194 96),Z2235,Z2906⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,Z2371,Z3331⟩,⟨⟨Z858,(R Z4141 u51 51),Z858,Z858⟩,(R Z1555 u32 32),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3574⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3840,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1057,(R u71 Z1999 71),Z2801⟩,⟨⟨Z501,Z3982,Z501,Z501⟩,Z1277,(R Z2271 u107 107),Z3097⟩,⟨⟨(R u70 Z670 70),Z4060,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R u43 Z2395 43),Z3384⟩,⟨⟨Z892,Z4160,Z892,Z892⟩,(R u96 Z1621 96),Z2680,Z3610⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3877,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),Z2051,Z2845⟩,⟨⟨Z550,Z4002,Z550,Z550⟩,Z1322,Z2330,Z3178⟩,⟨⟨(R u7 Z704 7),Z4082,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u125 Z1463 125),Z2470,Z3441⟩,⟨Z939,(R u96 Z1637 96),Z2696,Z3722⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3910,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R (R Z2164 u105 105) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,Z1375,Z2351,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z763 u32 32),Z4114,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1512,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3514⟩,⟨Z977,Z1841,Z2755,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3824,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z1003,(R u70 Z1940 70),Z2785⟩,⟨⟨Z466,Z3958,Z466,Z466⟩,Z1202,(R Z2249 u36 36),Z2910⟩,⟨⟨(R u6 Z638 6),Z4045,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,Z2377,Z3339⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4145,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,(R u96 Z1565 96),Z2658,Z3579⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3859,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1071 6),Z2011,Z2805⟩,⟨⟨(R Z522 u107 107),Z3986,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1292 u58 58),Z2276,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4066,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,Z2412,Z3390⟩,⟨Z898,(R u96 Z1625 96),Z2684,Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3881,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z2061,(R Z2857 u127 127)⟩,⟨⟨Z554,Z4006,Z554,Z554⟩,(R Z1344 u59 59),Z2334,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z720 71),Z4086,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2480,Z3470⟩,⟨Z950,Z1731,Z2700,Z3737⟩⟩,⟨⟨⟨Z421,Z3922,Z421,Z421⟩,(R u71 Z1150 71),(R (R Z2168 u105 105) u122 122),Z2890⟩,⟨⟨Z596,(R Z4026 u51 51),Z596,Z596⟩,Z1383,Z2357,Z3302⟩,⟨⟨(R u96 Z775 96),Z4118,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1520 96),Z2583,Z3524⟩,⟨Z982,(R Z1848 u99 99),Z2760,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,Z987,Z1881,Z2766⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3932,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1158,Z2223,Z2896⟩,⟨⟨Z610,Z4032,Z610,Z610⟩,Z1391,Z2362,Z3307⟩,⟨⟨Z787,Z4133,Z787,Z787⟩,Z1532,(R (R Z2591 u113 113) u122 122),Z3563⟩⟩,⟨⟨⟨Z190,Z3829,Z190,Z190⟩,Z1037,(R u70 Z1949 70),Z2791⟩,⟨⟨Z473,Z3970,Z473,Z473⟩,(R u57 Z1223 57),Z2264,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4052,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1414 96),Z2382,Z3372⟩,⟨⟨Z876,Z4151,Z876,Z876⟩,(R u96 Z1614 96),(R (R Z2670 u36 36) u51 51),Z3591⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3864,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),Z2039,(R (R Z2829 u39 39) u51 51)⟩,⟨⟨Z528,Z3993,Z528,Z528⟩,Z1312,(R (R (R Z2302 u37 37) u41 41) u61 61),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 Z691 7),Z4072,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,Z2446,Z3422⟩,⟨Z926,(R u96 Z1630 96),Z2689,Z3710⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3886,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),(R (R (R Z2138 u34 34) u41 41) u58 58),Z2865⟩,⟨⟨Z562,Z4011,Z562,Z562⟩,Z1356,Z2340,(R u125 Z3194 125)⟩,⟨⟨(R u71 Z730 71),(R Z4105 u36 36),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,Z2486,Z3498⟩,⟨Z962,(R Z1743 u97 97),(R (R (R Z2726 u37 37) u49 49) u61 61),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z991,(R (R Z1904 u69 69) u97 97),Z2771⟩,⟨⟨Z451,Z3942,Z451,Z451⟩,(R Z1184 u32 32),(R u43 Z2229 43),Z2901⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,(R u96 Z1402 96),Z2367,(R Z3311 u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4137,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1550 63),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3569⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3835,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1054 u69 69),(R u71 Z1988 71),Z2796⟩,⟨⟨(R u43 Z484 43),Z3979,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1272,Z2268,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z4057 u51 51),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1418 96),(R u43 Z2389 43),Z3378⟩,⟨⟨Z884,(R Z4156 u51 51),Z884,Z884⟩,(R u96 Z1618 96),Z2677,Z3598⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3874,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),Z2045,Z2838⟩,⟨⟨Z539,Z3999,Z539,Z539⟩,(R (R Z1319 u89 89) u122 122),(R u125 Z2318 125),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u7 Z700 7),(R Z4078 u36 36),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),(R Z2459 u64 64),Z3434⟩,⟨Z933,(R u96 Z1634 96),Z2693,Z3716⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3904,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),Z2154,Z2882⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,(R (R Z1372 u89 89) u123 123),Z2345,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z746,(R Z4109 u36 36),Z746,Z746⟩,(R u96 Z1509 96),(R (R (R Z2562 u34 34) u49 49) u58 58),Z3509⟩,⟨Z974,Z1837,(R Z2749 u113 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,(R u6 Z1925 6),Z2782⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,Z1196,Z2236,Z2907⟩,⟨⟨(R Z632 u69 69),(R Z4042 u51 51),(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1406 96),Z2372,Z3333⟩,⟨⟨Z860,Z4142,Z860,Z860⟩,(R u96 Z1561 96),(R (R Z2645 u99 99) u123 123),Z3575⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3841,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1063 6),(R u71 Z2000 71),Z2802⟩,⟨⟨Z503,Z3983,Z503,Z503⟩,Z1280,(R Z2272 u107 107),Z3098⟩,⟨⟨(R u70 Z673 70),Z4061,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1425,(R u63 Z2398 63),Z3385⟩,⟨⟨Z894,Z4162,Z894,Z894⟩,(R u96 Z1622 96),Z2681,Z3611⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3878,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),Z2054,(R Z2853 u127 127)⟩,⟨⟨Z551,(R Z4003 u51 51),Z551,Z551⟩,Z1328,Z2331,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4083,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1475 u89 89),Z2473,Z3443⟩,⟨Z942,(R u96 Z1638 96),Z2697,Z3727⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3912,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R Z2165 u105 105),Z2887⟩,⟨⟨Z579,Z4023,Z579,Z579⟩,Z1377,Z2353,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u96 Z768 96),Z4115,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1513,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3515⟩,⟨Z978,Z1842,Z2757,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3825,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R (R Z1025 u5 5) u17 17),(R u70 Z1941 70),Z2786⟩,⟨⟨Z468,Z3962,Z468,Z468⟩,(R u96 Z1204 96),Z2260,Z2911⟩,⟨⟨(R u6 Z641 6),Z4046,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,Z2378,Z3341⟩,⟨⟨(R (R Z870 u2 2) u17 17),(R Z4147 u51 51),(R (R Z870 u2 2) u17 17),(R (R Z870 u2 2) u17 17)⟩,(R u96 Z1566 96),Z2660,Z3581⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3860,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z2025,Z2806⟩,⟨⟨(R Z524 u107 107),Z3987,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1293 u58 58),Z2280,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4068,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,(R (R Z2433 u107 107) u127 127),Z3412⟩,⟨Z903,(R u96 Z1626 96),Z2685,Z3690⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3882,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),Z2062,(R Z2858 u127 127)⟩,⟨⟨Z555,Z4007,Z555,Z555⟩,(R Z1345 u59 59),Z2335,(R u125 Z3186 125)⟩,⟨⟨(R u71 Z721 71),Z4087,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2482,Z3472⟩,⟨Z951,Z1733,Z2704,Z3739⟩⟩,⟨⟨⟨Z433,Z3924,Z433,Z433⟩,(R u71 Z1152 71),(R Z2169 u122 122),Z2891⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4027,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1384,Z2358,(R u96 Z3303 96)⟩,⟨⟨(R u96 Z777 96),Z4119,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1522 96),Z2586,Z3543⟩,⟨Z983,(R Z1849 u99 99),Z2761,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
