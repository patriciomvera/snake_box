import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1830173 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 4362575901) (lf 131407143297191) (lf 126458870415456)) (node (lf 1269787) (lf 4899512387) (lf 132507192090831) (lf 1269787)) (node (lf 100616656707747) (lf 14027448519) (lf 8188166204) (lf 100616656707747)) (node (lf 11216124835161333678124) (lf 6510321741) (lf 109962437656616) (lf 11216124835161333678124))) (node (node (lf 148439304618014) (lf 69823216705591) (lf 16175145191) (lf 148439304618014)) (node (lf 10805813397) (lf 127008023044291) (lf 8855513644349823500462) (lf 10805813397)) (node (lf 128104984289447) (lf 132506252353741) (lf 17249067249) (lf 128104984289447)) (node (lf 32989107339284) (lf 123710025195727) (lf 126456051843126) (lf 32989107339284))) (node (node (lf 86321931657363) (lf 140200551866543) (lf 130857723322538) (lf 86321931657363)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 9445818463007429755056) (lf 14966579351)) (node (lf 129205167022243) (lf 122060287959238) (lf 3260685) (lf 129205167022243)) (node (lf 4362543145) (lf 9371954918371161129118) (lf 117660629778496) (lf 4362543145))) (node (node (lf 963857191877664914) (lf 106115691323553) (lf 131957302051020) (lf 963857191877664914)) (node (lf 11476983971) (lf 5436448837) (lf 2105529) (lf 11476983971)) (node (lf 4228243495) (lf 1794139) (lf 3252619) (lf 4228243495)) (node (lf 4501284810151336230938) (lf 843875) (lf 1835104) (lf 4501284810151336230938)))) (node (node (node (lf 13020446866) (lf 499757) (lf 127558852591782) (lf 128658296356966)) (node (lf 120407060603027) (lf 13691846853) (lf 132507192058031) (lf 120407060603027)) (node (lf 127005875314855) (lf 14966972619) (lf 7248511036) (lf 127005875314855)) (node (lf 132504104607919) (lf 121510666272924) (lf 123156577386536) (lf 132504104607919))) (node (node (lf 13825851550) (lf 106115691405495) (lf 128108608430249) (lf 13825851550)) (node (lf 14832345237) (lf 1035945575865442498) (lf 62129856946281) (lf 14832345237)) (node (lf 8560081976655523119240) (lf 1080987069898670284) (lf 141304358772929) (lf 8560081976655523119240)) (node (lf 4353683833214512447510) (lf 140202833862871) (lf 105565599039546) (lf 4353683833214512447510))) (node (node (lf 47832447000599) (lf 7084410014100092207262) (lf 1941613) (lf 47832447000599)) (node (lf 53330676293661) (lf 1663051) (lf 974899) (lf 53330676293661)) (node (lf 11879686315) (lf 1777753) (lf 3326223) (lf 11879686315)) (node (lf 106115288719529) (lf 53332690051105) (lf 128655746220096) (lf 106115288719529))) (node (node (lf 1253401) (lf 7121298999747529801888) (lf 1957999) (lf 1253401)) (node (lf 3020234789) (lf 15906480331) (lf 17248886969) (lf 3020234789)) (node (lf 11879702695) (lf 122610379350171) (lf 109961363914776) (lf 11879702695)) (node (lf 105015911211163) (lf 59380608024644) (lf 2080894) (lf 105015911211163)))) (node (node (node (lf 11275534473) (lf 105565801365676) (lf 7047274569) (lf 139653681234026)) (node (lf 120409073901723) (lf 113812943986883) (lf 131407411994831) (lf 120409073901723)) (node (lf 127005875364007) (lf 16040845519) (lf 572024230804963390) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 69825498701915) (lf 139649252048936) (lf 1080961229026328744))) (node (node (lf 5570207763) (lf 106115691372719) (lf 1080992019110232232) (lf 5570207763)) (node (lf 10805829787) (lf 128106595147973) (lf 141303419363561) (lf 10805829787)) (node (lf 10994736874783114616866) (lf 1761367) (lf 141303419248833) (lf 10994736874783114616866)) (node (lf 104465886920854) (lf 122610245099727) (lf 119859250413626) (lf 104465886920854))) (node (node (lf 118207768879251) (lf 9371810785588483047582) (lf 7315742797) (lf 118207768879251)) (node (lf 123708011454623) (lf 129206375243971) (lf 8523800679) (lf 123708011454623)) (node (lf 11879686309) (lf 15101272279) (lf 3227927) (lf 11879686309)) (node (lf 12416639129) (lf 123709890961569) (lf 117661166649416) (lf 12416639129))) (node (node (lf 101715094462601) (lf 9445602264933327044768) (lf 62129856897103) (lf 101715094462601)) (node (lf 11275640994) (lf 14832738501) (lf 1007707) (lf 11275640994)) (node (lf 12819226795) (lf 122060556427418) (lf 123155503644696) (lf 12819226795)) (node (lf 103366643761306) (lf 1892455) (lf 128657222615126) (lf 103366643761306)))) (node (node (node (lf 1417373) (lf 35738356244535) (lf 57731273269289) (lf 1417373)) (node (lf 10805813403) (lf 127007486189767) (lf 140203773452495) (lf 10805813403)) (node (lf 1035927981531660455) (lf 123709085573321) (lf 140754603065566) (lf 1035927981531660455)) (node (lf 483379) (lf 69825364451415) (lf 1490998) (lf 483379))) (node (node (lf 84672462880915) (lf 140200686117023) (lf 131407546245323) (lf 84672462880915)) (node (lf 10671579287) (lf 128107132035269) (lf 9445818464107210014896) (lf 10671579287)) (node (lf 129205167038635) (lf 4353854987594686316566) (lf 3219847) (lf 129205167038635)) (node (lf 3825655833) (lf 140202699612319) (lf 131953878499386) (lf 3825655833))) (node (node (lf 118208171532435) (lf 106115691421873) (lf 893005) (lf 118208171532435)) (node (lf 1008894837821505688) (lf 129207314800843) (lf 7986798647) (lf 1008894837821505688)) (node (lf 15906218149) (lf 123709622395033) (lf 3211591) (lf 15906218149)) (node (lf 12416524441) (lf 8302034753247350751392) (lf 131954818023496) (lf 12416524441))) (node (node (lf 7969822190145161576596) (lf 13624713411) (lf 69826438291535) (lf 7969822190145161576596)) (node (lf 56628003282983) (lf 1695823) (lf 8523833403) (lf 56628003282983)) (node (lf 16040583343) (lf 1810525) (lf 139648178307096) (lf 16040583343)) (node (lf 4362575931) (lf 4353927054535982366758) (lf 126458467762266) (lf 4362575931))))) (node (node (node (node (lf 1335443) (lf 532541) (lf 130857454854342) (lf 128657893703776)) (node (lf 10404368998033204142098) (lf 112713432342723) (lf 132507192090799) (lf 10404368998033204142098)) (node (lf 127004935774371) (lf 14966989007) (lf 8188035132) (lf 127004935774371)) (node (lf 106114751783085) (lf 6510321693) (lf 1376296) (lf 106114751783085))) (node (node (lf 1433759) (lf 69823216705583) (lf 132506789404841) (lf 1433759)) (node (lf 12684894365) (lf 127008023109831) (lf 9372026984762365821102) (lf 12684894365)) (node (lf 101716705222793) (lf 132506252353737) (lf 17249067233) (lf 101716705222793)) (node (lf 32989107224596) (lf 140202833862875) (lf 128655075131446) (lf 32989107224596))) (node (node (lf 10470203538) (lf 140200551866527) (lf 1071986469458493610) (lf 10470203538)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 1007735) (lf 14966841503)) (node (lf 837765199746654370) (lf 122060287959190) (lf 3162383) (lf 837765199746654370)) (node (lf 4362543129) (lf 9371954918370892693662) (lf 119859653066816) (lf 4362543129))) (node (node (lf 963870386017198226) (lf 106115557171377) (lf 131957302050988) (lf 963870386017198226)) (node (lf 93469629776035) (lf 14027432139) (lf 1908953) (lf 93469629776035)) (node (lf 7449468967) (lf 52233044189267) (lf 3187075) (lf 7449468967)) (node (lf 4501275802401721630746) (lf 876643) (lf 1884262) (lf 4501275802401721630746)))) (node (node (node (lf 1122313) (lf 499741) (lf 130857387475110) (lf 131956831289446)) (node (lf 120409073885339) (lf 1630279) (lf 140203907735759) (lf 120409073885339)) (node (lf 100617059360931) (lf 16040714443) (lf 2089087) (lf 100617059360931)) (node (lf 106114751766697) (lf 123160135041180) (lf 126455112319016) (lf 106114751766697))) (node (node (lf 1543675923) (lf 106115691405487) (lf 16175145161) (lf 1543675923)) (node (lf 14832607389) (lf 1646665) (lf 508967238281003088) (lf 14832607389)) (node (lf 8560118005452542083208) (lf 6107619411) (lf 17248952545) (lf 8560118005452542083208)) (node (lf 104465954168998) (lf 123710025162911) (lf 109963645616186) (lf 104465954168998))) (node (node (lf 10256777031044749778962) (lf 9371810785588751548590) (lf 7584194667) (lf 10256777031044749778962)) (node (lf 53330676293657) (lf 120410416455883) (lf 1007699) (lf 53330676293657)) (node (lf 11611234469) (lf 53332287348809) (lf 3195157) (lf 11611234469)) (node (lf 106115288719513) (lf 436900847076180000) (lf 131954281152576) (lf 106115288719513))) (node (node (lf 18143619768341) (lf 9445602264933595545776) (lf 62129856929895) (lf 18143619768341)) (node (lf 3020234789) (lf 14027432133) (lf 140753059381432) (lf 3020234789)) (node (lf 12819243183) (lf 122610245001371) (lf 1245208) (lf 12819243183)) (node (lf 104466222637226) (lf 59380608024612) (lf 119861129461846) (lf 104466222637226)))) (node (node (node (lf 13423018121) (lf 105565801365660) (lf 7047274537) (lf 139654083887216)) (node (lf 120409073868947) (lf 118210990497987) (lf 131407411994799) (lf 120409073868947)) (node (lf 819750800968704162) (lf 8781650092566125297862) (lf 141304358887647) (lf 819750800968704162)) (node (lf 1080969475564880044) (lf 69825498701911) (lf 102266795671606) (lf 1080969475564880044))) (node (node (lf 10134659219) (lf 106115691372703) (lf 1925227) (lf 10134659219)) (node (lf 10805829783) (lf 119311039013063) (lf 141303419314385) (lf 10805829783)) (node (lf 102816082665643) (lf 4353854988144777773126) (lf 1157564758318907584) (lf 102816082665643)) (node (lf 1515577) (lf 140202699612375) (lf 123157785346106) (lf 1515577))) (node (node (lf 100615985504407) (lf 1581121) (lf 7315742765) (lf 100615985504407)) (node (lf 123708011454621) (lf 129207314784459) (lf 8523800663) (lf 123708011454621)) (node (lf 12685025453) (lf 14564384969) (lf 3277083) (lf 12685025453)) (node (lf 106115288604825) (lf 141302345474209) (lf 119860189937736) (lf 106115288604825))) (node (node (lf 101715094446217) (lf 9445602263833815416992) (lf 69826572574799) (lf 101715094446217)) (node (lf 11544076450) (lf 15906480325) (lf 1007675) (lf 11544076450)) (node (lf 16040452267) (lf 999920078253801626) (lf 126454038577176) (lf 16040452267)) (node (lf 104466155389082) (lf 4353927054535982596166) (lf 131955757547606) (lf 104466155389082)))) (node (node (node (lf 1679517) (lf 69823350956091) (lf 7584161865) (lf 1679517)) (node (lf 10537361557) (lf 127008023060679) (lf 140203773452463) (lf 10537361557)) (node (lf 3837174995301750325284) (lf 132506252353743) (lf 140754603065534) (lf 3837174995301750325284)) (node (lf 417827) (lf 69825364451407) (lf 117659958689846) (lf 417827))) (node (node (lf 1677893651) (lf 105015911309487) (lf 130307900137643) (lf 1677893651)) (node (lf 12819095707) (lf 128107668906181) (lf 8892402629997261095088) (lf 12819095707)) (node (lf 102816082649251) (lf 122610110881991) (lf 3350935) (lf 102816082649251)) (node (lf 35737953558569) (lf 140202699579599) (lf 139650460008506) (lf 35737953558569))) (node (node (lf 118209782145171) (lf 106115691389105) (lf 892973) (lf 118209782145171)) (node (lf 1008911880453079196) (lf 129207314768067) (lf 7986667575) (lf 1008911880453079196)) (node (lf 15906349229) (lf 15101272217) (lf 3342663) (lf 15906349229)) (node (lf 864792845495894168) (lf 9445746397716005191840) (lf 139651399532616) (lf 864792845495894168))) (node (node (lf 7969822186296669536392) (lf 13624729795) (lf 69826438291503) (lf 7969822186296669536392)) (node (lf 56628540153895) (lf 5436465223) (lf 8255266875) (lf 56628540153895)) (node (lf 8781505959783715651750) (lf 6510321755) (lf 100066832859176) (lf 8781505959783715651750)) (node (lf 4094124077) (lf 131407277777095) (lf 128657491050586) (lf 4094124077))))) (node (node (node (node (lf 1597587) (lf 4362575917) (lf 130857454854310) (lf 131956428636256)) (node (lf 87421711769747) (lf 13423386818) (lf 140203907735783) (lf 87421711769747)) (node (lf 100617059377319) (lf 16040730831) (lf 67077457805372) (lf 100617059377319)) (node (lf 106114751783081) (lf 123709890977997) (lf 117659019165736) (lf 106114751783081))) (node (node (lf 1695903) (lf 69823216705567) (lf 15638257865) (lf 1695903)) (node (lf 14832378013) (lf 963883583378350274) (lf 9372026984762097385646) (lf 14832378013)) (node (lf 128104984289417) (lf 1008921229322191048) (lf 17249067201) (lf 128104984289417)) (node (lf 4353710855362368127014) (lf 123710025195679) (lf 131953610063926) (lf 4353710855362368127014))) (node (node (lf 10470228117) (lf 140200551833775) (lf 129758144315562) (lf 10470228117)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 974947) (lf 8191210140627843104918)) (node (lf 1053937981860438178) (lf 118761685827734) (lf 3211535) (lf 1053937981860438178)) (node (lf 3825541145) (lf 9371950412022486253726) (lf 123158187999296) (lf 3825541145))) (node (node (lf 963870386419859607) (lf 141300197728433) (lf 130307833036972) (lf 963870386419859607)) (node (lf 1351717) (lf 13758980293) (lf 1908921) (lf 1351717)) (node (lf 7449600047) (lf 52233044189211) (lf 3219847) (lf 7449600047)) (node (lf 105016045559963) (lf 7181492323) (lf 1917034) (lf 105016045559963)))) (node (node (node (lf 40134926082057) (lf 106115557187757) (lf 1908841) (lf 139653412798566)) (node (lf 102815008776339) (lf 56630687899719) (lf 140203907735727) (lf 102815008776339)) (node (lf 127005338427555) (lf 14966972615) (lf 572024230805094494) (lf 127005338427555)) (node (lf 132504104607913) (lf 1826911) (lf 128654135607336) (lf 132504104607913))) (node (node (lf 1812111379) (lf 106115691405471) (lf 16175145129) (lf 1812111379)) (node (lf 6375596055) (lf 44535120453701) (lf 508967238281003056) (lf 6375596055)) (node (lf 8560118009301034123400) (lf 6107586627) (lf 17248952513) (lf 8560118009301034123400)) (node (lf 104465954168982) (lf 140202833862863) (lf 1523770) (lf 104465954168982))) (node (node (lf 87421443301523) (lf 9371810785588751548574) (lf 7584194667) (lf 87421443301523)) (node (lf 106113677910169) (lf 129206509478091) (lf 811059) (lf 106113677910169)) (node (lf 12684992683) (lf 53332287348761) (lf 3277077) (lf 12684992683)) (node (lf 12953526455) (lf 436900846807679008) (lf 139650862661696) (lf 12953526455))) (node (node (lf 3246879176145877778440) (lf 9445602264933595545760) (lf 69826572574827) (lf 3246879176145877778440)) (node (lf 335909) (lf 14832771277) (lf 1040507) (lf 335909)) (node (lf 16040468655) (lf 122060556427466) (lf 117657945423896) (lf 16040468655)) (node (lf 104466222637210) (lf 57181181870116) (lf 123159664394326) (lf 104466222637210)))) (node (node (node (lf 13423149193) (lf 105565801250972) (lf 62129454243913) (lf 13423149193)) (node (lf 837756402579759250) (lf 127007083520195) (lf 140203773485263) (lf 837756402579759250)) (node (lf 1035923583082487970) (lf 62128917192777) (lf 141304358887615) (lf 1035923583082487970)) (node (lf 1080969475564880040) (lf 69825498701903) (lf 105565330604086) (lf 1080969475564880040))) (node (node (lf 10403094675) (lf 140200686117047) (lf 59930565173291) (lf 10403094675)) (node (lf 12819112095) (lf 128107668906183) (lf 132506789224625) (lf 12819112095)) (node (lf 102815948431523) (lf 4353854988144777773078) (lf 3162371) (lf 102815948431523)) (node (lf 4362543159) (lf 122610245099679) (lf 126456320278586) (lf 4362543159))) (node (node (lf 118208171548823) (lf 292768064666533920) (lf 925805) (lf 118208171548823)) (node (lf 123708011454617) (lf 120410416439491) (lf 8523800631) (lf 123708011454617)) (node (lf 15906250925) (lf 14564384921) (lf 3162411) (lf 15906250925)) (node (lf 12953526441) (lf 123709622460577) (lf 126457259802696) (lf 12953526441))) (node (node (lf 101715631349897) (lf 4765294659) (lf 69826438324327) (lf 101715631349897)) (node (lf 11544101029) (lf 15906611405) (lf 8523833451) (lf 11544101029)) (node (lf 12819226791) (lf 120960977551514) (lf 128653061865496) (lf 12819226791)) (node (lf 1548349) (lf 4353927054535982596134) (lf 139652339056726) (lf 1548349)))) (node (node (node (lf 1679533) (lf 69823350956087) (lf 7584161833) (lf 1679533)) (node (lf 12684861595) (lf 118211393151171) (lf 9372026984762366017742) (lf 12684861595)) (node (lf 3837174991453258285064) (lf 123709085556937) (lf 140754602934462) (lf 3837174991453258285064)) (node (lf 3959873587) (lf 69825364451359) (lf 119858981978166) (lf 3959873587))) (node (node (lf 1946361877) (lf 105015911309471) (lf 131407411765419) (lf 1946361877)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 9445818464107209818288) (lf 14966579355)) (node (lf 129204361715875) (lf 119311441649815) (lf 3178765) (lf 129204361715875)) (node (lf 35737953558553) (lf 140202699579551) (lf 109964048269376) (lf 35737953558553))) (node (node (lf 118209782210711) (lf 106115691389089) (lf 132507057873101) (lf 118209782210711)) (node (lf 11208532131) (lf 981897982156300482) (lf 2105577) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 14564270233) (lf 3178833) (lf 8707709976289488486564)) (node (lf 1531963) (lf 9445746397715736690848) (lf 1753174) (lf 1531963))) (node (node (lf 7969822190145161576584) (lf 111063963566275) (lf 132507192090855) (lf 7969822190145161576584)) (node (lf 56628540137507) (lf 6375989319) (lf 8255135803) (lf 56628540137507)) (node (lf 1450033) (lf 6241869901) (lf 102265856147496) (lf 1450033)) (node (lf 4094124061) (lf 131407277777063) (lf 131956025983066) (lf 4094124061))))) (node (node (node (node (lf 1597603) (lf 4362575901) (lf 1071984270166769830) (lf 139653010145376)) (node (lf 120407194837147) (lf 13691822274) (lf 132507192058063) (lf 120407194837147)) (node (lf 127005338443943) (lf 13893198023) (lf 67077457805372) (lf 127005338443943)) (node (lf 132503030849705) (lf 123709890977949) (lf 119858042454056) (lf 132503030849705))) (node (node (lf 1695919) (lf 69823216672799) (lf 15638257833) (lf 1695919)) (node (lf 12684861589) (lf 1035941177416278210) (lf 1974385) (lf 12684861589)) (node (lf 8560118009301034123428) (lf 1080978823360118984) (lf 141304358904001) (lf 8560118009301034123428)) (node (lf 4353710855362368126998) (lf 123710025162959) (lf 139650191573046) (lf 4353710855362368126998))) (node (node (lf 1237015) (lf 140200551833759) (lf 130857655943338) (lf 1237015)) (node (lf 1318945) (lf 8560262142083443753096) (lf 974931) (lf 1318945)) (node (lf 1053944579064422562) (lf 122060220711062) (lf 3244303) (lf 1053944579064422562)) (node (lf 35737953443865) (lf 1843297) (lf 126456722931776) (lf 35737953443865))) (node (node (lf 963870386419851410) (lf 141300197630113) (lf 131957301805228) (lf 963870386419851410)) (node (lf 2751766563) (lf 14832738507) (lf 17248887001) (lf 2751766563)) (node (lf 11879702699) (lf 122610379350219) (lf 105563317338136) (lf 11879702699)) (node (lf 103916399583387) (lf 6913024035) (lf 1966192) (lf 103916399583387)))) (node (node (node (lf 110512261243017) (lf 106115557187741) (lf 7584161895) (lf 131957099724906)) (node (lf 120407194820755) (lf 12027664488512367419458) (lf 140203773485287) (lf 120407194820755)) (node (lf 127005875298467) (lf 16040714439) (lf 572024230805094462) (lf 127005875298467)) (node (lf 864788446912544936) (lf 53332690034775) (lf 131952670539816) (lf 864788446912544936))) (node (node (lf 3422724115) (lf 140200686117051) (lf 15638012073) (lf 3422724115)) (node (lf 6375858207) (lf 3837319128084159971396) (lf 508966138500743216) (lf 6375858207)) (node (lf 8560118009301034107016) (lf 6107586579) (lf 17248821441) (lf 8560118009301034107016)) (node (lf 101167352037526) (lf 140202833862815) (lf 117660227125306) (lf 101167352037526))) (node (node (lf 100615582834835) (lf 9371810785588751483038) (lf 893035) (lf 100615582834835)) (node (lf 123705863954585) (lf 120410282221763) (lf 549504032302579762) (lf 123705863954585)) (node (lf 15906218155) (lf 48934106505241) (lf 3211543) (lf 15906218155)) (node (lf 12416639145) (lf 123710025113761) (lf 1638472) (lf 12416639145))) (node (node (lf 119307817394327) (lf 9445602264933595480224) (lf 69826572574823) (lf 119307817394327)) (node (lf 94569275629730) (lf 15906513101) (lf 1007723) (lf 94569275629730)) (node (lf 11745452199) (lf 999920078253801626) (lf 119856968712216) (lf 11745452199)) (node (lf 855787295844155546) (lf 59380607778852) (lf 126458199326806) (lf 855787295844155546)))) (node (node (node (lf 147339658756124) (lf 1564735) (lf 62129454243881) (lf 147339658756124)) (node (lf 981871590655615122) (lf 118211393167559) (lf 140203773485231) (lf 981871590655615122)) (node (lf 1035927981128999074) (lf 12396644407632502292552) (lf 140203773386943) (lf 1035927981128999074)) (node (lf 450611) (lf 69825498701855) (lf 109963377180726) (lf 450611))) (node (node (lf 10403111059) (lf 140200686117039) (lf 4501501009324950700106) (lf 10403111059)) (node (lf 14966595743) (lf 119310502125705) (lf 9445818464107210014928) (lf 14966595743)) (node (lf 129204227498147) (lf 4353827965996922093590) (lf 3195139) (lf 129204227498147)) (node (lf 3825655849) (lf 140202699612367) (lf 128655343566906) (lf 3825655849))) (node (node (lf 118209782161559) (lf 292766964886405152) (lf 7584194605) (lf 118209782161559)) (node (lf 864779649745649816) (lf 129206509461699) (lf 7986798679) (lf 864779649745649816)) (node (lf 12684992677) (lf 15101272265) (lf 3178801) (lf 12684992677)) (node (lf 12953526425) (lf 9445746397716005191888) (lf 128656283091016) (lf 12953526425))) (node (node (lf 6789122479188201341064) (lf 13356277955) (lf 69826438324303) (lf 6789122479188201341064)) (node (lf 1368103) (lf 8707854109071898132676) (lf 8523833435) (lf 1368103)) (node (lf 16040452263) (lf 122060489179290) (lf 131951596797976) (lf 16040452263)) (node (lf 4362575931) (lf 4353900032388126785574) (lf 123159932829786) (lf 4362575931)))) (node (node (node (lf 13691617436) (lf 69823350956063) (lf 7047028777) (lf 13691617436)) (node (lf 14832345243) (lf 127007486173379) (lf 9372026984762366017710) (lf 14832345243)) (node (lf 97318121824393) (lf 132505178579145) (lf 140203706269886) (lf 97318121824393)) (node (lf 32989107339300) (lf 123710025195735) (lf 123157516910646) (lf 32989107339300))) (node (node (lf 1243008891927830546) (lf 140200551866551) (lf 130857723322570) (lf 1243008891927830546)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 9445818464106941382832) (lf 12819095703)) (node (lf 129205167055019) (lf 122609976533143) (lf 3195149) (lf 129205167055019)) (node (lf 31339772715033) (lf 8265145767599913156766) (lf 1572928) (lf 31339772715033))) (node (node (lf 819742003801809042) (lf 141300197744825) (lf 132507057873069) (lf 819742003801809042)) (node (lf 11476967587) (lf 1053955576194228418) (lf 2105561) (lf 11476967587)) (node (lf 7449468971) (lf 1008925627905540248) (lf 3285391) (lf 7449468971)) (node (lf 4501284810151336230954) (lf 9445746396616225063072) (lf 1785946) (lf 4501284810151336230954))) (node (node (lf 7969822190145161560200) (lf 1613893) (lf 140203907735787) (lf 7969822190145161560200)) (node (lf 96218610196643) (lf 14027448523) (lf 8188166236) (lf 96218610196643)) (node (lf 62126769446953) (lf 6241869853) (lf 105564391079976) (lf 62126769446953)) (node (lf 499771) (lf 128108608413863) (lf 139652607492186) (lf 499771))))))
set_option maxRecDepth 524288 in
private def p1830173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2c34c41218162026406c406f839206ac08485e30efa01bc206812109d6104420785cf0bce0d5c1ae818d0ef1048609085dd039206ac08485e30d2604143b785e909a21d92037c77d024217740e48693035604143b785e90212178c08087710ef61e042f3842d031a13ac135806f0146083406c80f306ae004c097478183921a4c0d580f70212178c082876f0ece17a23bfc4550a011df609085dd03921a4c0d581050ede17a408485e301661dec3b88271031a103c2f3477b824217740e48693035604143b785e90212178c3b8827102fa06342f3846f0eef1154256477189a207243b2412183921a4c0d581050ede17a408485e301ee1dc42e7841103921a4c02b81ab01ee04242f181050ede17a4080805d0ee2004c268877706a2048426f83e107ea11a423784750bce17940c684b9025e117c079412189ce04843bcc27104d6028c06c47778ef213ac29687768ef310b43bbc7670bcd1dc6268842f06a61dc23bac349069a0d3c2f085cf0a5e1dce21784ea8edf14943b7477187c213ac29685e708de103c1fa476f8a3614743b6c311018200a23b5c32b0bbd1da62988323097d118e0f981eb013a18ea230c461003a118a3b3c3e109a211bc1fa47658a5a14bc29285e70bc217a427686eb0d1e11bc10b85e30ec704240d546258c4a143c3b0c21b0b291d7e3af84d509b617d23afc59b09a6169a3aec60d09a617ba126c10f0361092e126802304951d6e1528301061e12ea3acc31508d610543abc44d095508ce119805303591d5626c83e5099d1d4e2db81f90b911d4617783248e9f1234014474d87ca0fd23a5c19d09b2191a3a4c48d0482146a3a3c2470a391d160cc81970b251d0e1f083e30c111d0607683ea8a87158c2a1473f84f20b7a39ec199033d1cee26b83328e7301f403f803300cd1cde0cb86488dab13bc36a46eb89da1baa39ac4ed09fd0f2e1a683ca8e6707e4282473181960952397c4f90c491cb627686ce8de3001401b86f08e5713d42874729806e07b2374c17f0dd11c9e10d850e8a8f151c010472588ea1432391c2210a211c86195838f06691c7e00280930de11c7610185088d9b13bc366471b89e61b5a33bc4f30ced1c6607081448e2f03b408e4715801a0472389c45509fd1c4623583e507e51c3e0cb819e8e1b12b4234851a8e1703b433046fd89ea1bf21e5c0cb07951c260cb84ce8e0f03b40cf43ef81da0fba382c3e1099d1b4626b86d08e07011401c463989b618e2380c44f07d51bfe23483f28dfb11b428646fb87c6112c1f546f988d2146237bc1cf035d1bd6087840a8de70b7c1b646f185be0dda377c2df06e91bb623a83f28dd70e4c28646e9862a12ba373c47507e91b8e27786e28dcb08640d346e3889e140229bc5650a6d18c631880208dc301240d446df862a12aa36ec197034d1b6e01e81a08db307dc12a453d8a7a005a36bc1ff0a051b1e08486c68dab113c27f46d389de13fa368c28d06651b3e10185028d9b113427f46cb889e0fa2109c27905ca0a1a108c21300320842364c489021a1012363c1c903551b1628c851d0472197a358c2a30d611b0e17882868d83122425f46bf8d7e175420f858a8d7f104420985808d7b0c2c17f84be8d7708d428e46b986b20f7235bc2990805195e24486568d6b13040b684b68d6713e428846b1890e100a357c2210d1d1ab610e850e8d5711fc32846a989aa08742884549851a0fca29dc0210a761522353c1ff03c11a9610b868e8d47085c288469f89a21a7a350c09303e51a7e23c850c8d3b11bc286469b8406095234cc46f0d2f0f841f9469587c20fda349c22903591a4608484048d1f0e4c346c4d30a211a2e1dd868989321462343c29b08051a160ba80288d070ea428e4681873e0d0a33fc19d034919f6239850c8cf7063413846798732144233bc1f90a0519d61d882d906ed19ce242851a8ce304240d7466f871a0d0a336c3b5068d19ae23484048cd30b6c1bb466783aa0634096466586f6140a331c19903fe067a330c3e107d5197e18786528cbb126c18780288cb7050422346598206109c2044657890e00a232ac44f0c41194e0bc80288ca3148428c464f88d61802326c2e906e9190e07d83f485af0b5c27786028c6f090c1de851e85af18dc16b813f028204e427684f10c0e17dc16d82d905a60024014801f0c86024c12180ab03d9190e31b82d7027e050427684f10c0e17dc16d86430012192e04983708c9301240d3464781f6069231cc049066918de31c863705ae04fc09c84f10bee024404586430c6a007c1b6864585ea10fa31bc64506ee18da322c2d7027e18dc31c8643877218fe1db802885af13b4303863f0c6a111c16b84f10bee0b640148641848207ca31fc4ed0c0e0b5c12181f285af0b5c04e8637012218ec31a86388c771104223815b05d2007a16bc2d7012618da16bc1eb017618ec220844705d20b5c004863701160b6400f802902b218f60ba80e285af0b6c16b85f7005213dc12086068c7702ec0bc8029092a18e627686068c6f13c42fb4635892e18ce24a80288c63151429cc0170a7214fa317c46b07e918b616d84448a6b000400b85350ac614f2315c14f03d518a616c8627876e0db2312c4d50442143a311c4550c43080c280461f85360d0230ec4d707e5186e16a827c8c331514010461784f210fa30ac0570689) (ReplayFast.packedGroup 6 0x18c20681d504d609c4106841b0bce195c05880cd085101be031800b0b9e106c228400b801606342f3845304c607d41ea8265030a0cf4031840d00de166422a84eb06ae178418f85e9091e1e22005c3d50015114e1ea8063081a075413684eb0f3e0d5c3c343d58a4a14bc2f4833d0bc201bc2cc84d504ca0f9c229431f89aa0d4c229426580c6178c3a7826503ea083c106801f081a103c2f3818d063e130422e86e30bc909963a781d50dfe09aa0c2c063030a09942e783d10bc6173c20681d509d6100c20d85e7031a12e425f827107aa0c043a843d18822018a132c18500c61034037859904ca0f440c682630cd61e143cf85dd0ad61e6c20243d1830a002e0ea878500150996031840d04ca06341e8866a84cb11dc0c2c063095206340c282650bce1e8c3a7c4a90dff0634335c5e700c6103c2f143d1880a041c1e845458732177a254c0630a5a179c3c981d50f010f9e1f3829b0ed9114e37585dc867b114c254818d067a179a29fc09904d90cf62348063081a01bc2cc81d5067a146c2ee85e908de178c20280f70836173c3cf86fe8953018c2298469081a14fc107820d003e01b42f384a903ea146c3cc400b8bba1e7c005453f88a611de0ea826a88a71d3c228c52d0bcd0086276820b08ee00842a285650a7e19ac2298451002d1d3e23480630e9e061413285250bd211bc3d185e287a31014201826707a11e8e20684050806099c3c983d185320a541e8474f80c612a43a781f50a4a1e6629b85e88e9f11a429285e908de178c031840d03aa09a42028403020e1d3c3c9c41b0b9d1d3e14c8029016207b2394c0bd03d9150e22e845f003d0e0e2a1802084170e0c10585028cd7140427f820b04120e0400b416382ca058c0d24635807a082c0d043d1805207b4046c08d001107262268500818f0dec2ef406380de16640ea81c9018e19ac31a85e900c6179c0c6826b04e2083c106801f0bba136c0c685dd03aa13ac036846909da1434375838d073217842ef83d107aa0db417484c0895f0f54260406d89720bbc25f406383aa031c31a85e90cd601bc2cc81c90bba136c03184eb08aa12bc37585e106b615ac00981b90e5207d4256817d00d91ca63d3826a895f01bc2cc866b03aa031c22a84eb0c6a17a40e485dd00c6173c234846f0bc6101407b84af0bc20d6c37fc3cd0ad512be27683150f2212bc1354635818e07242ee81d500c6173c03785990a36147418886350bce06343a78699816e09c231ac51b0a3a0c44234863508aa178c24d8029016e1e9c138466b818e01bc2cc81c90bba136c03185cf084e10b42f185e7051a18d434c85e88c6b0a341f084db0dfe146a063c06f0b3207242ee84db0a4a14bc2f485e10dd614942f481c90bba018c2e7852d0bce01bc2cc81d508d211bc23685e30bca109c201840501ee041c08183cd0ad61e4c06343cd832e136c0248798818f14942f4852f0bc20e4c29685e7062a0d2c31a80090cd61ca426f8079018e0f3231ac29f04f600a421f80cd089209a4257c17d095d07260ea80630f4a07242f3842d031a13ac135827106a20d5410681210853004c0f9877b025d07260ea87a50852018c2e78455039213ac1a886df0bc10726031806f0b32173c21487a50c6a17a40ea845509da135421385e30f4617841a8879104d609b40c280d100520e9c0e447a782fa12b231ac7a50852018c2e7851b0a3a0ea41de85e10c6a0c543abc7570bc91e9621480630b9e14b429785e70bc21e8e18a8455095510a60ea84690f460cf42f3842d031a12e413584bf041e0834177801e867b11a428d85e903aa11bc23685e30bca109c2758403080a0d441aa833d08c60a84081842903ce0024381c20f0e051e8e23485250a5a17a42f3846f09da178c2138403080a0a8c1508107020600a4004808d03da07d43bf453789da1402000c5370001018e0ea80628eeb0dec366470d827e07aa214c78704d9018e3d1856b0eea06342f3817d00de16642148063085e13ac1ab85e108aa1e9438685e88f4b06342f384db0f361bac234846f080a178a3bac4290f46018c005c06f0b3215ac13581b904e2031c0fa8049085e1dd4005806c8f47018c3cf47a1889617923cfc42f0f3b0d74275478d806a026c021477b81be03ca133c0e103d5018e3c0806300de1664214842f04cd19ae3bd800884cf06342f3826709b6149429785e90bc21e342f187970ad61e6c33586ea8f37012426d80f7032e1e660dc81a88f2f003c1ae807c8f2b13c43b8c37b09fd01b60cb8771025d002e005806c8f031e043c9c1f50a4a14b42f485e709da1dfa3c7c1a901ca03dc0934781885e14bc3c787808f131794277850080c71e4c1328429066201bc394806304ce003c1ae87890e711e4e2178429066214942f4806f0a5a179c27684550f1e019405982690f2307d428047758eea15ac3c7c00f025e04b406e80f302ae052c0f5478d88de136c29786eb0bc11e2e247851e8f1302e40f6476588d2100a214c5dd0eca178c14d84290edb0d4c1a244298bba1d942f183e788520a6c1a9840908060d04083876c81fb136407e83e707e91e1e09081ec8f0b10bc1a984ea8f0705040f5478183da0484134477d85260d123bdc03503d91dc6072819e8edf0374079476580de166426c85dd085e0d4c275852d0a4a179c2f4846f09da14341c681c98682)) (q (ReplayFast.packedGroup 6 0x1c9a0dfc1bf0e95187e20184090912044a30ec4d50cdd157627686228ab7080c0d0445b851a0f9422d455981da107413a4553884a0a922a6c22f0a4a14722a0c41107c20a3430e453b8176092229ac1bd099b136c3244473816e036a22dc46b0c39081622d82050a11106600d801908c90c5e26b831687ef10ac1634317851a10641fb42e186460b12156c27705510a3e19183de850307b40a681f284eb0fac266819e838702dc06b41a389e60b5c2d9419b86e205861bb80ab05ce007a057c3e1081e134423783f309da11bc268850d05fa066c2878161015e103c1f0845509560e0c29d855d0ab60fa417e827505c20a3c1c98316833711bc20783e108aa12ac15683e882c30584335403d8172017a01dc2030386068c0cf803d007613340cd83eb07da116422d82810a69115e1f2862e886b035403f439b87361a7a17cc47d080900b601685e684c703b437d42258a1a1bf4237860884170f94376413181a209ba00bc01703ba00842c8866103fe03a40e085cd0a5a1dfc30940e984ae1642010c01700421624074852d038e1712074c0210c0a00b60ff84f90efd00862c1801701d200843598393071a13e40ef81b70059008627c8511038a13e4105802081d3086c2df82210a5a04c41c6839303be1c6c1ca838101d104c627c820b03fe1c6c28083810bce115c33e863081d303a4098422384361aca0fec559051d057e1a9861e81d307140af80e90a71078e1b680bd06e9072e08581aa82bf06640fe86da82630894111861881d7116c07540e7833a1e9a041c2e3064900c60fc8730802f178400b85df06f61c6a00bc5e90bc2005c2c181dd0cc200b40db81c1038a16642df856b0396098a016c20b0a2200861ca83970e360e04074853902be186200bc58303ba198400b81c5043608842cc85bf0ad6072c2ee839304360884111822503fe1c6c10585010702112422d85390c32143401082f8802f0d8400b81ff033218d4074873d0446089438d8381005a078c31a83810a7a0e0c1ca854101ce020c098401786c207fc39e80e7033206840748223044a1c6c1058501070200b429e80170a82153401f8031099e078c21a813085f316642df85e5039a11a417c869f08e6178c2f38421080612dc21f84eb05c60acc19241df8b3215ac3df85dc81070084286402d833203a40d08017005a154c041415f8a1e06640ff815f03bd1efe1aa87b08f7b181423686028f77086c3db47b981c2050a337c1a70a22011c33741cb83ae0d540e58057068606b41d8823100511ede0fb84288a8f173410c85a683f70a8c0144163834e058c2a3804a81d307ec074873c8f6b0d4c1634137826e11023d9c47d08051ec602b83428f5f015c0d640cb82fe032a3d6c1cd0b891eae07d86e68f53183c18a85d6869717841a585ce8f4f08840d34631844a088c31847a58bd2154626985dc8a8f15442a347618bc2177c1c785dc838f07dc0e345f78ec21e942fb83990bd91e961c883930bd51d8630385f5071e17fa39fc7610e7d1e8e1dd879f877a00a23cdc14108c51e660b9817701c51e5e086840a8f27150c21f4789804e0c24223814b02851e1e27984ef0b6d019606080648f0b13c427785fa8dcf0f9426886e68f03180c1bd85fa8ef7086c11085948ec3144438587608e9f1d3c3b7c44f0c211db638587678b4a1bf42d14765817a02523a7c73b0c211b2e3a186ca8e7f16a435485928e770f8c1f4472388aa113c307470b89aa1c8a331c0230785198627984ed0b75193e32786028c8f15bc024859c8b63016c0d6456589e213cc2d84563832205542b0c1490881157e00d80948aab10fc0a5846681df037c077425781da198a0e3c19903821c1a0a7c2db04f9052e21f814f088d032e06581c704ad03be0a580ee8377067410c81bb0c8d03ae075866088a3059c22840178abe005a2a8c5610aa1152e2b2854a8a83158c2aa40178a82005a32ac4ef0ca91bae26986ea8d5f13e435746ff83b21e7a335c40f0ecd08ce0ec87968397072c11944a988261c2a23bc14b0ef50b96172873e88a70d441a044518292064a214c0cb03860952132c0ab0716061600e821480df003c03e400b801608ac116802900de0614132818d0cae108c25f8301080509960ea8264867b0a8c2054265830a01bc00582290b3208bc2f484d5045608b40148217084e13ac0cb82650bc20d6c1a8856b0bba06e4324426589da135410b826506790f46146839906561cea0c2c3d100de002c115822d005206142f0818d03aa10b427583d506b60d5c009812f025a05643b743e785b210fa0c2c00b0452166411785e909aa085c276850f0bc6002c1148599045e17a426a822b045a00a423484750bca085c34785110bba0e440c2430386220c0c25f43d589720c1426043d18bc6179c005822f0bd211bc114859909aa0dce10b8062863f0b64248843e853318e42b5426585321d9418f406f8a5e1784005822f0bd214b4114859909aa13b40378427045608b4014821704ca0cf62e7850f0bce11a423687650bca0a2c18382a3061a1774223843f06960e4c0f4813908ce0ccc17a832b06e6177a132c4ed042e0f9c131c68f0bb906162ef82d90cea07a4223406f8bc6002c1148599045e17a426a82170a5a179c237806389da143a005c0630016173c037818d0836179a037c06f0016173c1e885e3030a) (ReplayFast.packedGroup 6 0x22861188270913f120424180288d730c8c35c489d88aa1e5244dc17502250b0610982c0829b02f40f98729029a051244cc4c30d9d19961018664912f091c0144895889a1f0a449c2a10011224611481ec8ca70c440618652911f12fc25b8155031d0546096812b02a2064a446c301054921b61d2886c91170754135826d0316029400f48898e92146c2458028910f0dc41b6808b05a6007a442c1d1039e00420e1c3df03860f5a09ec13d0051220e24d851a896712cc1ed4881841e083400f41c98406072243fc229035521f6188802886c30d842b2866490f707ac0f681390116007a380c3e30e0121e60ab80f290ef146c40d81b090eb184c10e85ca80cb0cfc032487387b60f74176832690e3109416082bd06ba004240fc1af0812207c202486f813e2112394c0c30e5117fe27684f10bfd153e27686128a97152c2a7414382e2050a3e8c1d50a5a1f4216ec30704f60b72436c2d3003e0e1c043837090d7109c20248698046009c152800500c1219e24d851e908b02e44224865811607c2431c0d507b92186245851880b30164004485f817e00e2041c4b705fe020a026c04d0011217627184dd07ad216e047824d001121660e688578182030c0d6485588422142429c3530ff52146061840508060c34342463d85b60b4c0458093003e18f400446a389da1a8a321c4750c85213e2a98404909b13b4286484b85b60a92424c28d0d2d211e215832306ae1acc1eb81d703aa0044420c3f7058a09dc361483d88221a5a41cc42b06ae0af241bc2e705bd15f62dc857d0fca16d240cc0bf049110f61a083431086137441e8833106a20dc18387fb04f60b1c21e851f017e1a143d6802902e205ac40c8051001e002407180f5003a056442082de90330d0413d83070686210c27084dd1072004401e8003024e0dc407982e70e1f00641c5443d86820d0c421883d1066137441a88370ff60b1c13d830709c2149402383310a261454423802300ba015405c84a100220dc4169843d06f20e2c0f9801903261c3c38d878f88aa16e2387c74510321c3c3e185a88e1f080c0da878f0e1d211e014849702e60b7c00d801d05ce08541b881eb108b00dc04a48438a3a207c28c483d9076149441e48418a3e110405f8171005120f641e84550b961bb42fe483f8822103c2ec483d89fe13c438e85c29077031c2f048398052002402f87ad039520de1b683790a4a179c22a871d0b7d20d6194837706da027c176838a86530bfc17183289067084c1bb836d013e0bc41c54831820a06aa417c13f08c520b605382149057073c0f980e1022920a6060881a904f091440a48258776208e24a8518902b125c28d465d852e0d02161c2c3058a0bac14343a98a460ea434145138a26130c32e88150776178c41183a90a321254245830f06820d4c2f085e70b9e1d642f248238a4a14842f388218c4616fa40ac513102a178a1d4c35107520d0c28c8341103f02fc32f481590421eb6123824500511976289865d0bb9144e40a85130bba0eec28e851f09be0c3c1a045138bc620543d685250a42138440f85130a3e20840d680c10052042c08288230b7e130c310482388921d2c391482189b2166240fc4d9103d144e3d684df09c2136428988191036207e0d58598903b003c096481b82ee00a240cc5dd068601742cc47ad8bba14743cf851b091a179c253851d07661a0c28d84d90986125c0bb8723102e167c0d586230f59205e06384fe902b135c2f147e588aa12a2392c4d10e491b2e21986ca8e6f06e439b449f89a2082a24ec49d004e127a36fc41b0dbd15660e085588043142c010472589ea1c923b6c4f90ed9189627c86248e6f136c39b478986221e22075c41301d51cae23a872a8f8f12243f2467989a619e227bc4d30f8d0e6e27b839a8e1713e43854813891e102a3dcc16f0f711fee18387fa807b00dc01e465d89ae178c26d8599048e08d411f865d101b20342df481188aa1fd2407c499005120362c181c70b591ade35b80288cbb042421386910cba10223e6c0370f99202e110867e8e1f06d43874809847e06aa403c21d03491f0e27987c2900b04040d548038006010a293c47f0a4e2006117851a8353065c0d447ff8d4a09c21fac3e107e91ff607a80e28c8713541f084130c851fee13d82a68ff3080c0cb81a08fef13b428847f589e607e428047f385b60db23f8c09303e11fbe22a83e88fdb024c1ba47eb84ce044a156c2c5055a0b1a395c4d10e551fa60a084448c7b10e40ac863d08c51f9e17a80ab003d1f9621187e3820e10123f0c2390a391f7e24d82370a351f76191853107bd06960cb81b503491f6e055809f03dd1f6620a845a8faf028413747d5814a03623e9c1cf0fa310b42754631892618c23e7c48f0a351f3605c80608f970ed41a1474b822a05dc3a547c786561f1a3e4c0f702551f1e1cc83348cf313dc33c47c586da0c4421f47c383fe1402258c51f096214723e0c4d1002d1e9e27b83910d511b960da86e48eff04fc0f9474b82de1102398c17904a1190609f86408e4f05140f846d9836a086436c46fb88da1caa376c4f10d9d1b6e1a883428d6714b421584ea8cfb044c20242278226102a056c4d5044e069c0568510886b0d6c21a466f81220ddc21e81f284c71074131466b845e1472324c4fd099d18d61d1851c8c6304fc220462f89f2))) (q (q (ReplayFast.packedGroup 6 0x22c0f183ed013623541db85250052220c005800701e210c4141818291ab0fbc3f7827903c60fb43ae809b11e622f426e84e511aa24aa479c38d04fe10340148311076223cc105c42f084e082a479c8bd000e1d3c0e681ab022a1094144801d028a24523a7c277000e09fc20682270e771d3c45e858c87df1fbc13c875d013618d41f683ee8b1b22ec47943ef871a09fc20683ef084e1b2a1f7c72304fe103439d83ef0b1924ae0f5816704d5060e4408183003d0fb621087ef04f21d74216827f081a0fb2175c2eb06e924a622784a88967113c3fa43d989660f62370c5990dc215aa493c01b05112496225846d0dbd248e0b78173081524860768582923f04cc0f5491d841a060a37ec5110f521bf443a41838266060a380c0ed0e011ea62e486a90b451d760f187a911fa00a23a4c5210e911b2e45e875d08de143426886cb0c11246e4798758923302440f94917836e1b8248ac8d503d5244e186831108152446331810d0051243e09a80e28af71694131857a90eb21d42d248c58b8e08742d048c3828207ca45cc7430e460fa2085c0290216198a321c5e30b06179432185988cc72314014457d887e23f4252406191720182112c0270cc5082e3a7820b11860892088c111035500b6016857c8fdf1fbc21282848b17162c0e385c68fdf09fc20682850856178c3f785e6921b179c3f2858292170d2c2ee46358a4618d22d4c6610a0607fc2dd872d0b511f1628181ff0d9e16a229fc1ff0a7d1d4e28184ff0ea611342dc86770b951db625a82708b6f1db43e285b6921300b42dc4907805a16da482c0370011151e2a385ba9173030405c836e8f8b1bf42dc47a985b21f120c1c18302b904f609e80e2855f18242eb87a911720aba172c37106ea0edc17246398bde18e42b940cb8ad6160c06585be8a7f080c2d4409d813a14fa481c5970da21682480c1ff0b591f5e05387d691ff23fc2cc479780521e5c00440338066002247fc2190b7d23f621f8173088923ee01184a48a13142428184f30f1d023e047800891f311543e148f7815e169247ac0af0b9523ce237850c91df179c05785e28b2716a410e85928fbb03443ee4137810e023c00f8137001123a60d58009021600a2471c2210b311e2628186d50ea5185e287846f8c2e11bc23686088c2f182c23a860e81371e24474861711c609e404d82f106f20a24215842f11de232a478c3a10625232e45e88ca91df001c120822f11de06541bb809f03d2079422b801e90fb05c40b5815c8e4f08ec393461784f21114466861703d20ddc061887c91df090431f48ed82721112471c0c311c523ae1d988eb0cbe1462475c3b3068123a6361809a91cf233409c8441088a0b6425248e586ce10fc18884a49183001416d88c091c3005c2dd48db870e007a46cc5ad005a17a212fc1790a31097612e825f07b9218e29488628f13238404d88db06ce236406186c3000e1e2401447ef87c21fba471c02501760b941bb48e181360bc414483790856237e39188dd8f0e13fa46dc09b04261b0c00288c191820dda465c72309fd230604f80bb0129131e46086128137131c04d8213088a07a41ba44c78136131c10988cb11b200a43c4836c91b305e421f42b189b20ac23f6c02906121fb23acc6110bb6184c30687590c0d235e1a3834106aa00f2464c02d0b5d1f662e085bd0b8e1f642e548af804e092218bc0fb062d154614e800888af03c40ae409b8136115a113c427044d115e22b88af071a22f410988cb042e09fc2068029076215443a748b18126002222bc2131196235a158c0fb08ad026e04d8213042e05e40ba824104760db415888bd071a102c46788d28137026c10988cb11b222c4175802906da0ec41d0842b084a10bc45d88c891b3084c46bc627005115462a8851089f713ec27c84f50b6d13ee2dd84fb0c21026e109837511ae236201ac03501352366109837500460bac212842f0e461f0c2be48d7804610ac17548d583ea2342469c5110bd1234639185008abf13442f142eb850a0a24002855e85730ae4175828885630ac413b82848edf1644306876f0951233e26485a709b21832462c13b01c5194e120854f848600a2263c8c50a9e001c10b827f081a084c14287e905620db406186530052090411d8797071a233c45e84c6919f22f4288874e919b05e40b88440918b001c143821300362312263c4c70993134426a85a0898f1324263860d0c221d542d348c5918a232e06180bb06dd231600188c49193005c2dd85b5118f02bc2dc409b81360252050c07b00fa0284021454f8a9e00941098003000e0a1c00d88c5812a0dd2458c21306e91d76365861087db1d0c1f686cb01da16322a7c54f000e10ac1424225917a082c3a7875d0449082e309860b0c1e17cc458875d0415230e0578601072617ba460c5910fca183245fc6130be60e4c30248b9851a17c2458c60b051a17622a7c8b1000e0a1c109828505d60ac4212854f11711d76268875c8a9f0ec43f4838d042e22f42a788bb044a17a245ec4ed09de184245dc5dd09ae1d7245cc7e9093a0c4a346c46d0dd5153e309854f0d1a17ca45bc5dd0ad60d342f048b5916a136c26c85ee916b166c26b85a0916718842df48b1876e22be109836c915b0bc413e48ab803e0b4c3c948a9817e02e40f948a782ea0942452c0b9006e019a451c53110c5) (ReplayFast.packedGroup 6 0xb6418582ff08ca12da3ffc8bb037e14b4275855f06e20db42ee88e306ba048433085e904f206343ff48e3917609e4471818d05a60b6419284c1087212fa36bc5ad0b53198436b455f8abe14b44a9455f8abe0de42d4495386f225442d6455f92a6157c2f44953837e254c0ea827892a7253c0c6827892a319dc2df494f929a253c1c5494d85ea25324a7c0ab014a09ca4a6c2ed098101de3c68076899b085c266494b8952160a0dfc1bf1293179c41ec8f90b59176e31985ac8bb3176405788c7107a176a2ecc6130bb211bc41e475991aa1d62016c02d0f81251e1b8836d0ff6235a4a2c8d50bd100b601685910b4e06dc12b48fb804a23ea2ddc2f508cd03a601680e90b75231e237846b0c211f0646385ba8c67179c40885be8b6b149428e8519046e08e4319458b8a4a1aea0dfc1bf0bc508862c585b4837f088435581bf0bd113a63e0876c837f13a40df85ad085a25024a1c745099d25062c1893f838e16fa0dfc5ad085611d4216893f0e8a1db40df84d1085a245e2c1859906ce245c2b5476d8a5610ac216801503ae03541ad807d07ba1ce405f876c927f1f0421689298b0624842b581ff038a1cf23e0c1cd085610b400a80d506b601f403f83d9009e0e1c021434f869e15aa0dfc5850b3606fc2b644e984421aac268842d04f3005c2d642218bc613a413c842d0f8106fe11081be8f8316b43e085e891c717842ee85e90dd70ad437541bb8b7e06ec2d645498bca24a42c144e984f210b4215840d08ea17742f188bb09d21d0c15a85488b03238c2d644e98b0224a42eb447586a21a041a087fb10dd0ad62f284750bd109e62908519091a1c3c15a851d127e225c2348743085a10ac20684e904f2178a274c8b508d213a213cc8b50a9209e20ddc5990376160a49fc239005121be1b6886f06ed22be01288ae8943009401184a08a5314a43f0493d927621b6175836c87cf12541f346f185d621b41b64037806e1bc41bb82e706e124ee16c814a92730b642aa4937816a02fc03e478f89fe140c3c7845503f2172a322c2d30c8924d617a836c9267090c0b08008926302c4014492f85ce0dda370c5e306ce1b821b4c369050124b6246851a9113150c15c4849847e2222258c5e30bba21242e742b5876623cc38784b1091a0ad40144927848a146a15ac3b3017e02ec15a8376921f16b42f2844f0fea16fa15ac2b505ad242612089078f36002247ec70f0f5923ce1d9851891cb014400448e182721fc246dc7310aa90c761c2831d07ad235605785e690cb219404588c982e207b2137c881045609ba22cc1990b650e061c084590e6922e60e980d504e5217e16987e88fdf058442f80288fdb0b6c15c82e501351f6e04583768fb30bac44345ef8126058433a81f3076a04fc014447b85b617ba1fac88110f50bee17d83f281f303e423d83f4813302c404c80d680b7016c14980088f130c8400f477b874a0dc23b2c04f00110ad61a382b506851d7644088908c570834315474f811608523a6c36b04fa002239dc7ed0c951c3e1db88608e1b08f411d80288d9707cc0bd868d812200a2252c7e90282038c16c844102ee12922f7c29304f916ae1b8836d01160b3c00f41618126192c140816103d915f604884fb850213ea2abc20d04ce243a27dc19b03d91206466870c85d70e1446d42e5919a0aea16bc7fb068d0aee241882e85730b64240843e83030e0c2ab818085130b54014427f803a1c3a109c157042902561bb8093026a04cc004829d0135018603082f105d6025204dc02901220dda04ac2d70136025431a8832812b09fc03082f105120b94143800505760ae410982d706f220cc1bb8387012a0094058857d07ba13ec297878884ff018417882e504260b5c13f840d10660e1c00f88ed117116363bd854689d316142f785f10b3603ec3a643158bc20c542e743678b0603ec2cc42eb884a0a2216bc06106ce0e3413f840d05d60b5c1d983b109d210942be86ca89d30184262c2f105110fb644081ee85af0b5c1dc83b705d601841b382f104fe10341448425005223f445c42d785d60184178809b07da089414382890716001c2178425003223940a287db05ad09a613784e904d10fb6175806106ce0e34178827f081a0abc14488fd084a1cea175c06105e20b96215828884f316ac2c085d50b2e06ec2de40618fde09e41b683ed0fde09e43ae800504fe103403082eb0e9e0b94493876485d701841f6838d0fde09e43ae827f081a131417584250d950bae01182ea898b1e1c1c682af07de0b5c213858d0bd10b5e206827f05ad0fbe1d883b500510fa6269801685af1c8c16b88e1002e232448389090d1a16ca16bc4c507d10abe1d08183874a00a2030c3ef0fde09e40f183ed0eba026c13f840d030601841db83b300521f6421784271216234c16b84ef055d234e39188b28fb309fc206874f08621374441420b8fb21722030c18307de1fbc13c83750116078c1f6838d0eba026c030820b084e234c0e7883091a722f42f488cf11a611ce43a80af1189082e01383c308e609dc002827f081a082c3a7c4251171082e1448015003a138c27283450086085403f81eb00be05bc0d5406184f2078c13f840d00520ec4105838d04f2078c014831107620dd40458473000e00143a784e309ca06b40d5804300c2045403f84250029060e3f7827906ea)) (q (ReplayFast.packedGroup 6 0x15ee2bd85a28e571cac2e546dd836a1b722bfc57f0f5617223b4c341068609ec373c03d06ed120625284810dc3055c07a466f82b203d21b3c3410ff60db210ac1eb02b7056c10a431782b619320d7c685035d036e2ee88c103761da42f1831701b606ec337800b0bca160c2f4836708261b9a337c31701b623040dd8229039a06ac07b866f001617942f486bf0dcd19be11481cd035a06ac42087cd09f607cc14082250e310c5e45d80db118206ec33785e3062e14b40c6842d03aa0c0c4a787c9110e0dc422f809105ca00a218bc5830b3206dc0cb831710821b8218bc59907c20c5c2e7466f81b606ec11481cd03560fd400d801d08ba217c455874b113e10b4181866e9183036c0dd88af8bc6002c48642b185621832326c4670b761932158c6130c22169c1588590912b0a040a24865914a01ea320c08b03e50f9e1f380930c8120ae04888c300460ee449987e785b6026a1f3c497027e1f9c16d844681b7036c1f3862991de17a21f3c0db0376179c41084ef0bca2194415862907ce21e613f85ba905720ac01448658482125c417482b87721f5a3b9c729050220b401c4709835a20ac0d846eb8a22143410b84690f350ae6276870881b717743b980db0bd21bac15c87db889213b445946558caa17923e4c2d90fb6222206dc7730376036c1e182250e5202f406080c304ca07cc1408375042a006c05380390f911bae2f186eb0bc1036e0dd87d701b600a4423885385ca117c2a1888704ca2192423c4ed1166210e22785e481b71dcc2f440a381b6028c432483f8c1a16443b784a908920b923ebc02301220dc41bb82e704ca09fc1c581f101521e1c3e4c7c905be001c0a247c985b60504004477383761da63a485210e1e1da41dc80288ed314843a4854f8a9e147239cc35b0e711a7612287ee8a9307543b941bb8bc606ec2d6428f86ae0a3a0ddc02d03760e8c1d083a5071a152434e4751809e10ac1ab83230fa21ad600882ac809f14bc05780d503ae0d6c420842d002a1ce403f807d009e00a4021818904621f5a2a4c0290bd223540c4852f0a921ad405780d503ae0d6c2168271002a08c439c46b5802624a421684af83aa12bc3e84549831210ac1ab87690fa2120c2a4469d91761f2234cc52b08560c8c35a447f830e11fa181c52d03aa063418183c301861a6223ac4bf0ea212e20ddc5e3005a06ec41f88bb08ea0e342d685e70bd213e434e483f88ea0edc1dc883e902b08dc40a483f8a4a16b401482370a36125c2f288950bcd11d6296847511761c3c41f447588ea16b2420c1d706ba1aca23ac8410a5a177423a8017031a10b41818859078521061db883f877200a411b87ee837706ec28988ba8fdf1484496463388d617920ddc02d0b5a18cc2d681bb071a1f262df82230bd106ee48783b7077206ea23fc42d097106ee290847f0a361f24018824902d61fbc21681ba8fdf12e425f84490ea21bfc4a547c9904e00a220bc4d7122d0536061814c81f3134407c42b1882e0ac2345c4a70f910ef624788f30f9e1a2c28c83bd0fdd20e624785230a320e8c1d6851b01861fbe342840b005205c422388cd05d20b72257c531095d1bf628586fc8f0f024c3f747538f0e1d4a3b6c76d015d072627781c88c7b08ac495414d8046053221dc43b0c791ffe2968846887b0ea421e40f9882603e23f3c497121114a61d785288f930fc446347c191821fca36fc3231071039e26a80e68b1b07742c6425d873e0972304c50b0cc118060ad87e68bab180430586090dbe17523dbc34310a60d1a31cc6390b41016e1a9834300b60d02395c5c50b9216f436fc44b0dbd0f5626083d506491b962f085bf0f6e15aa35cc5190a3a1c3c24682388d4f087439545db903604b22c5c8b7053111d62f485e10d5e1662074c35b03b213aa062c8af0a3d029605280c4806323fc2cc85bf0ad606f42f085bf006215aa040c52b06461a9c275402d810206fc23a802d06a209742ed852f09d606cc0ea80e884bb0d441a184530a46210a016c02d0bc502be297835b03ae13aa016c5db08ea00b42c58944805b02042ed8475005a20fc45a852f0bce02bc2f4851908d212c2016c0810bb614bc23a81bf06ae13ac0ea802d0a5e0d5c27586350a5208dc12e8695863200a22edc5db08eb020423a86948d4f1a9c1ee83d7014a02cc06b46a78a560c8c35c83d700ea210223ac52b0bc61a9c0e6884703aa075c2cc874509b2245c23a85dc8d4f178c2d685bf0f821a9c1a18047075206642f484d11282073c37285988d4f16b435385ad0a6a16b40ec89408f830d441ad85350d4f073c4a046958b5a02040df852b09d61a541ad8357002624a4257c18d025a04bc06e887901e609cc0ac84ae8d2b020435381bf0a5613ac1ad835106ae1f0445d85e3002616fc2b585cf0bba0a34208894100761a5407287c88f8314ac47e86348d4f02040df852b09d60d6c1a885358b7e15ac47f85990bba067429a455f84ae160a040c08112910b5e27985ac84730d4c01480bb017e0b5c1bb40818102194424686ab0a421c3c28e80290472243a040c5e301021f042af88f90c25157e46a80818bd21ffc2af86610b5a16fc0cc821b06e2020435347ff8ffe07540e688e3919e09e23ffc5e10abe238c3ff85e291c706fc29684eb06a60dc41b689470ff60d1c02e88450036006404e82310052) (q (ReplayFast.packedGroup 6 0x13ec3e681ac80bf18a445d80330f92017c3ec813908be0b9422084690bb2176c240802906e6036a2edc52b085a03a22ecc7c9005222ec06d86f1042e04e422f8441039611a4031405f8066230402f8028894b073c418443b8876190a0cdc5d509f60584045887b0336056c10984a50011175600e8385110d028600781d90141110e44f85430885155e2ea82b082a71b2c0f581f302a61d3a0bdc8bd119e05ec2ec860c82f7233c0bd44c1898211244738722898f14bc1ab8549015e1ad2148c477003e155c48e8009052200a2260c735098d048e2158123005212fc2608173042b106410a42978e620a5c12844838856048c0148483097d1756237806285230c64148828911e116f61d280da8af303bc2a8c6410425105e2cc81970bba105c2f144bd8eda0e9411844af8a5610b425780e90025127e3e681f2890317342d38591040606d40cb870688e7171c2e085410b79063e0c7814902a607aa21ec15901e50fce17585aa8587056c48f42a78046009c0b9881b03e607ac094808b0425072e2fa81cb0b4d0a5e0b584be84f3192c09d81330b56002211cc56304d50496218812504e108c60eb80d50e71072e39b857883370b6c3f982eb0c0223b20bdc4730c2d045e47a85c6820b169c47b85a081b7036404881611186002206cc023004a1f9a02fc091047a0a04175877a8067036c01983b3005a153402f807b0a421ae4475851c80bf0ecc21e80d909be23cc28e8241047e197c02f823881b3009431b82431056128203dc0250fad017e18586a68067036c0828033005a0ec41da807b06a618a402f87d111c501ee06d8033005a0ed41d881050c52017c46782790a5a07543e8818d085a0d5423a80130bb5017e29681cd035e00a40c482310ef1014600d801908cd00de0bb84468067041406d81cb0fd201441a9803307620ed4457852d108210ac00880370efa00a409d822b031207ac440820d0f3201b201bc3b50762001404980290586190c19f87028067036c0288353006622f40e581050f520d041a1884100aa0a5c149803700521c8c004822b02761e440f5405180661fa40e5810501b6005402f838d07620ed40cd852d0902045c028800507de08ac0c482a702f611d427184e50c7a09c4440820f03ce0364167804300f60dd419f88ac854f233c23483f280a30a9c0288008890300a4115813b03d611ee0fa848080a314b404980290c8608ac0c4820f03e605cc23a84e309ca0d14138805101b10fce45e829d8a1a17a20cdc8bd119e246a02fc7e90396041406d894704fe03d40cd8003053a08b4115811901c607a41bb87b70ff6017c1aa8340853b066c00380330396041423d852d01b6251c27d808b11ae0e2c14582a7061e0c0417a84b7081a127a0cdc0db0396251c13f8033020a0fcc116822b005205140cd800905120a74353419b8126066c3f843f380661d0c0e5810508f614b406d894704fe233c0b0873f09f6002404588d707160a2c14e82f505da00a40c4894d097a103423483f30bc5120629b85e888f71754019c1cb020a036c2a8835308f621043a583430cba1da401e803309f6000c116805e88f7036c2a887e9020a12041d883b50dee00a4115813f105e0fd440d801d05a603d4222866305e611ec004448186a60d041a18297052600cc0a088a9005208ac240882f0c561e6607a87988067002401985ef04561e1a2a8c7e90396041406d86290aa21d2e1d883b5005208ac15d46f7876a0ec43a585ee8aa3036c4a3827f0dee154400381410f9203d415380e311ae04640cd86428aa3154422e87ed0011154606d8551128d1fa600581048fb708b43a5c22b00511cfe01280230122026c0a282e707d91bde2f78093045a08ac33a80288aa30e2c16ac08b06ee0a0e16d80088397041411480db039a1a4c02e85b103561ebc0e583b1067e00a440d88e902d205bc41781eb03e622041b5812104fa09c4141852d0ba9072e16a81050452073406d87af0d2601740e581ab0aa213ec09085d50bd214b4136860983ea14da0e5c35300b619740e580288aa30fd400e82d3110e0bd43f4874a85ab036c08281cd0d26017411485b1106e20c4402802900120b5414e837706da022c1c582ed05e20bd4189814f093a14b40c6842d098104162a8802d071a18242a881050bd2178c2688278835f015c0e881ae820b036c2a8802d076a0ec40e78029020a06ac48780290bd21f6c4664655830e041409641af835e1eba304c8cf0bd2182439f4643919207c22a8c5510c52036c42386550c8617a232ac65507620ed437b883f907e00a2423c629118a211c2f448c581b619541f788c184760aea429c4c1096e05b40c7457f8b8e15fc2ca410186a6073c41b81011062197402e80288efb002402f877c8aa315442f44537908614da353c8d706ed15462a8862910a61a9a30ec197043a06d430e46a78bc616fc2f286a70b31214e06d865507620ed437bc0290fb60b9232ac8531181154606d8629039e20c441b88c1068f19542df4101906e073c37b83470f6e06b40808377047a1a14049855091831f243eb8028906f073c41883ee8e4b1c9446285108f530d041a18769052e20da373c34106861fec37347258e4a1ea242fc5bf0ad606f42cc46dd8dba16fa41bc03d0eb30ddc41b83708bab17a43ac846f0ba9127e2f185e9093e1792418c23b1061) (ReplayFast.packedGroup 6 0x1ec41a82030e460a142f481e90592179c2f283e308da04d20f4c02d084e07a41ff83fd06250a16016827980b60db4135c379119509a6248865a83d30db41bb827f03d21ff212ec30b060e1bd20ddc07b004e0414016825d045206ec185805b060e089a0ddc07b06ee024c0dd4203840600b212ec02d020a01ec013802504a2080c0dd80930c9609fc132872684070c7c16c887906d9054e497871e80f704143ed802d02a6109c03d8203000e00b43eb891101ea007413f86f2840700b40a9842700f600b43eb8029122219bc3184153820a00b4077c1e5045a1f5a03dc1050fb600b403d8425040617a408281a5117a0974048809300521a1411d840b11261d7c077815284bb00b4082807b040606941bb837105ce09fc13282df0e4e09ec09280fe84070414101809303d200243f988790c59080e082837706e20b9c16d8879071623340548787001101ee082802d00f6079602f86850cbe10120d2c1790945063e0d285a6826b13d421b412582ea102a082c02d020a108409a86b1024904d60828161005a108409a8025004e121c027805b0d6e100c14f83010012040c070826703e6022c0c7852d110224d425b418f8842063c0ad875a826b00b42108125824a07942968161005a108409a8009033609fc39f805f00520a540c4848908e904960168421024a0796364857d005104960b0802d084204d4004819b024a09ec04d83770912022c202838b02d20bd417684ba83370db41b8809100be09ec004413582c2045c16a8542824b09fc01684210812100c244881b028a024413281ee820b00b40828161024a09fc09a8025004e066c0dd81e5009e109c0c8847b04d21f540eb81db89ba09aa0ddc02d001220cc0bdc29f0c3504d609a812506f21b542f24135824a00b443c8116824b0414016864b037604940bd800903b60dbc0458135084a013c0f2c47b04cd04d623085e9050a182413381eb026a007c17b83050602102a0edc0270616016c16583070dea109c44087eb081506ee082864b005a0db41b88091037600a40ed800905be244400e800b01e9076e13c85ab041a07aa0ddc1050c961fcc443820d0f060022094c21312210416082802d02520de4465819b90f20c7a094c02d020a0494094415382a61ab4395417b804e0094144836c82a7166c2cf83930ecd049632584910fe6241a082c10506f221e40924105820a04a645e88d2824b232c016811781b618c4014410b8812100c0bb84a2820b058401680db0fe60024080c79b092600a207fc4a3044d03be2f385e901af11b42f240a18f7a181a04ac405021a038448c80288103102c3cb80e11231017e204881b0805016e18583070805013e202830f081100b6019804f0a460e8c31a802d0482090c02d805d8e1e00a202dc04f00660e8c01686350486148c28c865f047e09042a6825d00b60d5c18e86530632125418583d707ba11841bb82eb012607a445281e5013202840ca815d01ca03c40038287057a1034391874307d5016e02780330746148c28c8469005a18d42a6825d0ca61254185872306da11cc1bc871c809f00cc02781bb073e00b2027c033009e0e7c1a884530686017402d852f00be19743ff831d005208ac094405f873e0d0c02e83670ff60e141758881012a07ac114822b0dce00a406a830107b9016e019804f073e0d441a1805f00b610ac040405b809e00cc1a8839f00be19741a1805d0052016c46784530526035c10b88a70e6205ac07787a90aae10bc0ec881c81df17543ec88e70aaa00640ad843a81af04141cf834300ba00a40b0819b0012127445e813b02a603fc158861d022d017604880bf09f5016e02d810100ba1c3408580ef0af207aa02fc04f00660e7c229828b06a20d9c3fd8379070a0e1c1758377012a024402f86e701ae176c22186bf117a1dbc28182030afd035e1bb809102f6236c0cd405f8066013c1cf84530ff60ddc048835106ce0bac04a838706f21efc06b805f0a56110c1ee88bd063600a411d81eb024707d4281405f8066013c1cf84530ff60ddc048835106ce0bac1bc805f0cbe052c465405f873e114c3fd835106ce0bac04a837903d6066c0fa88bd0e461412027c03300be048c09283a1074a013c3a88628809f18a4257804f082d049602f80330a5e04941ab85490ffe0c74094822d045600a418c83d706f213041754129910213ec0b0812903d60244045849d08c20a42092c05f024600cc09280150c5212f420b4187845a00a2094c5d507e90496005805e824700cc2978229039a1a4c0d58125055e073411480330a5e0b9409180d506b20c74440826c824b05bc0b481f304e203543e64123839a08a4019852f09f60b943c680af01aa0d6c274812500fd017e01986290a56017c1d083a5056a04a41ab842b064613ac15682970246076c03a828f06d20baa091c42b052e120c0914129856a00cc02f83a507420e3431488bb02520abc41f84ed0e4a1a8c15d4129856a00cc02f83a507420e34314852b085a176c0098029030e0d1c1618297114e1cc4190812908fe056423242c3830e10b415382c3083211fa1a3c8bb0576085c3fb81ca856b00cc02f83a10c5214ac15a835708560c8c275888505590ad6019805f07420e941a38629055e230435f88bb0bc60ad42584347894a00a2161c187054e12e403682c308c9017e02f834685cb))))) (q (q (q (ReplayFast.packedGroup 6 0x36c1d880290c12190a06dc5e90786089430489131122044a06cc00502f600a406c88930785022e01680a3084e03c4230842500c6013c1cf83a1005208ac48e808b00120a9449186a081170bac031802d009e0e8401480a308c2018406c827b06ea022c00f82f7079e018c02783a1005208ac29780a30e46103427285e704e205f42f480d709590366115892304fa0dac16783ec814700b4027807b01b5018e027802d00c6108403d80a3000e1b2401483a50122030c39488c304ca061437740a3805a013c031842100f6028c23e80d91156022c06f83a50221037e0f280ef0051028e016804f00c6028c0118091018603fa051c42100f6079405180090052019e03386a08147108403d81e5000a00a4080848900ce02642958215097101ee18683110805018e031804f071a00b4051807b09ca037c1da80910186215c461812c81bf00b40278063014601ec213838d0052244409d81330dc207ac38681290bd213542bd407b80f6008c04880c31186128c04a407b83ca00a4488813b0266154403d40a3805a018c02780df024e028c09980290122043400482db03c621e421f806107f6053a051c12701be013c45e872308c201840a6802d084a109c00a8063009e0f0c01481170676224c19f8093007213940518643014e01f40224117805a018c0278923024a1a84004827d06d6045a093c02d00c6013c0938183026718c4249813f088e0dac18b8642824f013c1d2839f005a037c031838d0052049c1ff812d09ca08ec0d5412d8ebe04a645e87230c421bf42e6412781be00b4230806100c6013c49181250d421d340934125834a0492093c723117a045e3c881ee82030f0c449805e81bf037c031804f005a040408b83c300be07942f78892822f040406f804f01220446061810d00120b6c0f1826503d9043606080c30ee504161e181fb00bd040606f8063009e00b408581010046089403381e50d42224a080c063009e053401440ff912a07ca06fc02d00c6013c1d281e50306037c077c493027e111c350828281bf00b4031804f074a036e0f2802900ce22f448a409982da05a4202406782de05cc2024063805a013c4898027004a018c09a810f04a20262031c02d009e0c34188840306120e84013802500c60c7c2aa887905e61cec0bd800880c70e84013802508c201840bd80090e7609fc13281450fe1013e027802d00c6019c210852b090e0c6c02d84bf096e0554436409984ce07d4391809881af035c2f340778ebe143a033c063009e01dc033836d05fe2172033c063005a013c033826a813702bc2978357058a15240084077809e00b4031827900cf0b64248893c80c7013c01680770842037c03180070d9200a4048875880c7013c016807701be019c00483f301de036c04d827b00c5036e2108023026607940f5406381de00b403b8421009e037c03380db0806017c2048469091202440f68217047a044c3af85db00c6072a077c02d00ee108402780df00ce066c1bc88bd0245037e23e87d901b304e422f84408103001c0018023045a128c0404099917a140203dc0dd01be10140d281ea80ef01ec003804f00ee22f401687230eb202444888099084e109407a801d064e21741bc84fe8133001c3ac80910052043409d89110216079404a816d03d602640ab852f015e03d40ea812d09d60adc0094099800e061416f836d06ee0e1c048812880f7013c03b802d00f61184213806701e2002406d809907e6007448e820d005202443ae80d881b7224c2294099813201ea06cc0670012109c078846106ee0dc413d82eb01fe04cc43e81ee813304040168425084e005402784dd09c6139443980db01b21e34432809881b313ec32180d881b7036c07784fa820300b4212804f030a0c9c0fa8077117a21741bc850281df044434640db8476036605a802880f701dc027802d0216019c4498009033609ec14a8379070a0bac04d802303ca0364230807b0a5e2474440888b01e101ee02782eb02660e1c1bc81eb005a101423481f50426036c03d81b10356074443440db82da0a9c09381d90025036609988bd02d2041c23080f10246057203dc75f117a03bc389887480ef013c016807700f6109406c87d909ba138c43980b5005224440ac863081b3036c080407b80ee0504027802d0fb2006403d821703ca08f4116809103e207d431d815708d2038c081840108a61d7c077407b81b6045c0ac891080ef00b403b8425009e17543ec832701b201ec32588e10052180431840d98fb2006401180d90b7a00243c380b5008a13741ad83dc80ef013c01685d50fb20064082802301b216f40048787017e08b4022807706aa1a02082c1e502c201ee00482db0052124c2aa4077805a013c2ea87d9003201dc3af8139004603642de80090f0e085c05f80b511c201140fa863b08d201ec20482a5046603be03186130b9a164422a855880f71d7c07b8063031e173203bc07703ca045c0ad887a80ef08f42de40678126054c325404f805a01ec21081050406000c00386c901de009424386b1009e1adc2018103021e0384446801504a2019c29684bf04c2096c12c84eb03e201dc1af418580360612101c02d00f61084077848700b6100c1bb829f116103be03d8105005a108407741e984fe0e2c0a280ab0fe106ee3af85e90bce1bec2f2413585b209a203dc1050376) (ReplayFast.packedGroup 6 0x2002108c0d50a6209ca0c8c1910a35080e0c488a083e31aec29483ad005107be1d681ee83230c4404a416b84da09cc0b5819083df0ebc01441e986a2042633c85dc80c70424211806283cf103c23882fb0955078e41d84fe83b7124419e41d386660cdc1c78646839708ec3bf40f18f1a03c202fc34500be0d02089c0290226244a0ddc2e905ba06ea0e3c3910bc1061e11681ea8287050c0b88186837710e420141b188fa117425d81a585c610fa0cdc45d064212da0cac10908460be20c7c1d706aa13aa0a5c67505b20ec41b6809f09220c7c0a588890b7506162fe860506f61bb20a4c1490321060e2e6801f0b85059628681650a2105f60e9867a82f700a41d6882282db14bc27541618c66179a0aec69f08f20bf41fc415b82aa064a0acc42d0ccd054e1ab815282af06d43fc415388560b82055c0ab0711017e19f80c100bd01ee1a9829b084a0d0403d805f01820d120a7c52f06ae15220a6c393071e169c00f859c814717c422780a2828f09dc30f41458bd2007c09dc76b0bb904d62a3858d0b2504462ce821d0b8504362fb850c8133026436040ff87561b6a078c281105a07b2077c6250b26143a058c04909b60d343904081884e0202051c5af0fea170201bc7b9006d02561df801f078500c641d850880470c1418883dc803f025400f83a30a4600b40518031004602c204ac01f0746148c01680a30062025401440b1803e01741d1802d107218d429180310a7603bc058837081b7117c2b084b881630de43a94023804600a2045c23f0a3900c624d851880470ee43a3401f821a00b400f848f0a3214943c580ef00ba008c045853b103200c41b883430162139c202403180ba008c086802d003e1e2c24785190a4a03bc045853b0062109420280b106e103162af85ac816309fc43c87b90881022e09a82d9063e24d40454031821a00b400f848f0a3201743c587c100620a9426e84028063017401680a30a4a031200fc01f021a00c428e80bb01620de41b840b1805a04340188519090a03fa018c0db0a2a03c4290801f00ba00b40868833106a02c401841058f1a01e2058c0250162040442d87588163109414a808110e100c6290810d106a20cc078801f012a009402e802d020a04043ac80b109c2137c3c68079006104162128295057a0d7401840f181b611a4290801f012a01742d680f10e5503fe391805d11b903c639187f481b7007c086851f048e009401680f101fd007e00f802d00460434044c6890051007e02e80230276149412485150a4200b40868833020a02241bc836d003e09743d640898a4201b200fc46100ba0dc41b6802900120b2c044801f0222084406d411180ba00b4213811081b7065406d406d8e4601b209dc02d00460434407851e826f1b742cc40e181c2044a09ac8970f15044628f82470222189a011c02d021a01740114117826a16ca011c0230936219c28c8245046e137408b41358c0612cc2e241338b66167c10c85c4825b0ca4160410d876e0ee4014810d005a024409687cf0a4a0f9c4064091884e0242096c02d092e0ee41db83b302ea05c40f28813088e1094425410d821a00b429287de821b0434246802d10aa1fba018c0310b59043602e802d025a172c2dc810d038e163a096c05d005a17942d6849b089616fc0fb85590b06041e083886a821b109c0864129862a179a093c5dd0bce173c22d85e2824b0ddc183827b0eb101be0e9806e810f1fcc1b6837105a6021c2a18136822f147c06281e48223147c0888245021200a4183840682230924086c49b0fc504160bd8028820321bc16f875900362112064c0c904a903fe28f80bb0eb20ddc13d840281e3008c28f80bb0eb20ddc003827b044d031624c80c481df121432840df848a220a06dc14708ad03661bc88de81470edc34440958a4a0ee43f0409380f6016c1bb409189261f8a045c4911271020608481cf00c7207c3b1405d809e01741dc82430af9017602780630a421d2402e406380c6013c0168525045e1534441863e80cf09044414063809e018c1db802907ce1c8c2f284ef1165018e031804f005a0204045806700521374344408b805a013c04080030126192c014837705b20b2c0f440818482219a033c067005200b409a805b0e460db41bc806d8da61792033c04f005a002403381e510ce00a2033c499053e100a031c04f005a148c1d1863500c31a24329404f809e019c1d2802d00c2108403183b50606030c048802310b201b423e88c30cf901b6016806300c2019c02783b50122030c21088590ebe01ec1c688bd00da0254234829c80db008c07f4067805a013c030842100f6019c364802880cf018c0168061084214b4027807b00be01b41e182a103ca0414033800880db01ec0c1848903121b0403683cf04dd01860278061076a018c42c875f01860244040838d07ea0a04169864d087e11a442685e88103013c03080c301220ed40118063005a03fc01180250946001c040855301290186030804f005a04cc04581350051022e016804f00c601840458133005204cc213891306120c4418f893b0226111c2b1864d045207340f381da811701ec099802880c300b4051842700c6013c03084dd09ca022c01389130762043c2f486090fd6085c0dd408b80522444370863c80c300b4051846100c2109c031804f011617a406c80090126)) (q (ReplayFast.packedGroup 6 0x1b6345860c80b7041c036846f00b6034c06f860c81a711ac069868a80db11bc30980610c0a007c2fe837b00d9041e212842f0e46041c2c784a90c15041e212846f020e184400f80d380c2034c2fd4107884a11bc235860d003e037e03085f901a7227432740a3907600cc1bc80d30145021e213809108fa1ac41f780870051034e21387c70d6204841f7802908fa021a051c83b00ba2522044c3a7005101ae03586d880cf0e3c1c9818280c3018405180670a460224242849b093205f40f780df00510226051851301a607bc24b87430456142c1d48145099e06640cb85ad01121662069c50b075205142898061014611a403385230a3a05e406980df0052125411587430bce188c239866b0d76250a06fc0250449034e051817909161aac014822b0e86091c121894280c3028c03081ef092e08ac0b9848d0a2e1c8c28080b583ea07fc0f585ac80c3028c030852300ce152400f851d0a521b140bc80290632008c1eb886301a600441c482f1057d01861d480a30a16037c0bc8145016a0184085823f048608ac014848b0bce188c2e381750b2902d6083822b0146037c0bc80670a46210c29f850706f20f6c1eb80b50d29041e2d6850b07520514291801f022e20e445a8565042a1bfc1d4853481bf148c28e40a38a46041c05180df0752144c00f85650a16051408dc7050bc5037e291810701be1d12083c51b0a3209040f740df811206642d640a38146148c28c81ef01be1662051c0a30a46146c28c8851084e160a051c1b700c2095c2d640898a4608fc051808b0a361a0c0e883af03de0eb40b9814c80cf046c083852300ce091412381ef0111019e09381070b32019c0b081b9028d05861ad856a828f1d14266411b86a21774083811b048a091c01481ef0a46045c11a812706a20d5c2d688610416178c0fc81470dc6175a0a3c1610a81046e083821706b6046c2b987370b41046e09385ad003e148c1a4835106b60d5c2858145116a16640ce811b071a0f840a386490ba5051e37c8540824f041c12182410052148c0f78519091608fc10b835b06a2049c2f985770e6e1692093c35700c20d440838243048200a429181ef0a32122c08585e30bca173c20a8126820f142c1a8814506ae0d6c1a48523020e019c0a380610a36060428e84a1071a07bc1d681730236053624f8876828f019c0838357028e05f42f185cf09ae106c14687110bc9051e2f381070bca051c0a685e2830b210c283414d8a4619ca0a3c06706a2041c1158185028e16b40a6893e828f0d5c1ad80130a46064c2c1842d0caa051a0c9c1cf0b0506161f284d70a1605144a141818a461d240a3417d8a46220c0a3406786a21772030c52300c2019c0f7417b884e1a420a5c5210e9208840a540b980360c8417881c2812f01742d64003812e02e40014097920a02e404b40db85f2036c3dc416d873a087c2884169864614c404c86570d6d05760e6816c822f045c083415b8a5613aa0a6c523039a07c411a892702ee06aa061c1d101260d5402b87af005a0d143d8830d01860f020a3c1ef0a39046e198811a810b0f840f34007800e051a021c4f30e6500260428008808301040044005800a010a04bc005012d000e001809682971e8c2a7412d8a4a20542da88250f3d04960c285ca823722d431c8903066a1b440248568822f209c123817a8217148c0838243048205ea083c5230a3a146c24b81ee820b0e642cd821d0b8103ee01484910d6d03a619883c7071e03a445f40f38d4a1b1a074c01f0bf903661bd8734819f104c07d811b015a03e40ae8180817703ec0db84130e2d028e404823f0a46147428d83af075a206a049c1d106aa1ec430a80a30b62024a051c3550c2a0a8c3d880c3035d024e449833f049901e60168101006a052c048802880ef04bc095845102d2064c0ad801d088a0b74096405b806a10c2029c43d01e600741ea404f8b3e05342cd4035805a109c02981070d22007c027802d084e048405d80a3005200d406c822b003e1ac403b4035884e07641ad80e90742016c049836d10de00d41e98078814704840ec802d084e007c01280a306b6176c06783a50216049405c81048147007c09081010176013c115801f00ef17a409a81170d1e028a029c0bb024200b400f804f045611a40be865700a601dc080c35500aa1f2a029c1d900a619c206cc01f009e08ca05dc121005a109c00f804f015e02ec1aa85e90fa202040af823704760e341a0834301b20a84080423b89aa16da0afc15f0d0d02ee09080bb02fb00b400f804f010208ca05dc02d084e02bc0ec801f0a5a06344a7830306da0dc43e386bd126200a405d817c824300b4213801f047608f40ea852d031a1f1c1288255029e0c0c4a7837106da048435e8271017600a212ac7d1095e0d7a128c02d0f8e02040c6852d03aa1f44213835106a61ac44a78013005211d40ac83b50802235c1b84249803e17a211ec01f009e243a06cc01f005a013c151805b11ae03641b7423b803e013c115890111a101de2f4813500ed08de11b85a2846708cc2d642378b4a167c4928596846717a42cc80d70e5d08b6150840284571e1400f88bc80c3018428e4175832e08aa08cc175023108ae3aa85c8844b02d44394221877621820e3c1c70bbd00e601c8008842b1d14382822082bf0d4c212829b02be0c4402f42138a4a) (ReplayFast.packedGroup 6 0x30405e870880ab022c35588270a32015428e4065840600a202ac055092a1eb202ac8fb049d013607485f2808b0254014825f0a3901060cf8209019d00f610080c8803314bc0eb80d51172006201bc5c500ce1702018c5db1082001a00ec5990b5a071c385401b82ce052200cc27302aa05aa004c0490122109c0408009006201540a780fb00ea00f426f803708d2100c20282950206010400c8045003600e400e8077037601e201cc2dd0aa9006e02e808f00720194437837105a60e2a00cc00900aa109c0248081006201d401b84690806006c00c846700ed0106066804d00dd00de0a7875f006e17a4020814f0ebe00dc08685e8807b002402a814f00920204018875f006e17a42138083007a100a041c427001207542758055029e012404080310ebe00dc2f482b7010600f6234803c8107002403a842703aa101408180bf025e062c03b846705d201e6223800b0f7101de21384050206015414a8009029e012404880fb004a00dc22081430f720174046883b024607b203ac05500120754213847d0d6614b43d9818d056612fa02ac009084e015423e852d0f6606342578475060212fa02ac427001201540578049010200c42f480730ad617742cc85810e6d01ce005800880ab00c4024805500bf17dc05888be80ab01242f4808100121664385800b0b5900f601e804180ba16b4397804f0a1900f601b810c806300240248037084e00c40c780af0a5a179c03c803c8063109c0af8009009202440098031054600a40298041076a01542f3803701461c4a02ac0d100a9014e25780528083010406883ab00ab0d442978872808300dc2f3803d90761c4a018c4270012020404886590f66100c248802900be0d4401e800b0b5a07fc018403d8cda0ed401e866900b1002621380090f66100c248804100be0d441aa80548083109c004840308d20204024803700e617a2004c049010217a421380090ebe035c17c80f701b500260208091084e0a84151815f0052004c004805507560d4407f80590166040c43984e102a1015602485e70bd2015441d807480ab00dc02e853f0146140a004c09100520204024842708fa0be4081805901fe002402e83b5010e023c1258645014a0e2a004c05901fe11f40af8037107601541a184df00ee00243c98543010501de01c804500360c9425b84491165015642880bd007203c436b404181020124048842703b201dc20280f70206035c06e822d03f60d540808055068602f405b803900fa010408f879303620b7206ec5e90ebe036e2df88070b31035e2f38037104102c602e883c80ef00dc2f4846908fa1244014807700e71d7c039407588aa1cd2039c07500e501de1aa805509d603fc2994049884e123c09380b1009201da05fc477087a110203bc01f00c220ec2b2878e80930124213848f03b202c42f38091024e02fc030801f0216137c03b890b003e20ec06b85eb09e21c4a06bc50b028a007c41d848f08060a2c06b833308aa1c7403385e081af130c3894077801e03ec03b893708ee118a058c5210215012606d8427091e05ec20280f7012202fc00f80490bd60f342ce404981b60184213848f024e05ec04880bf0092013c2ca859f0b360dec1e5404981b6109c2478091024e02fc03080490b8a02c42e0404981b60184213848f080a03dc04880bf037a035c2f6804909b606a206bc061084e123c0bd84030516024405f801f01ae199206dc061084e123c093817b08060a2c04880bf003e035c2b385710cca15ba06bc4cb098613c40d185eb0ade0d340e940bf891e1e8c1de84df017d034e41d86ce80ef003c03b40b9890a042a055c84309fd027604e800280a70754296818d085a056409780dd00a502860ff81dd0f8614dc224847d01b6110204fc01d00320e2204cc045000a1d940d6407380e6143203ac05d01dd01ce2878105022101c62a285dc806f02843304027884a0d5c00383231082026c0088169052a0b1c36187dc80470d5c16380230589001e215852b064600dc003801d05e6214a003c03701720d5c215852b09d6001c147807502a6008e13b8286800f00dc1ab842b0a5613ac05c81d106460184361800704ee00b40a985ff015601c403a834507ba035c0138023111d00de05c8357085614ac27583230dbe0fdc03a83df07ba0c3406980370132223c014847d074a0e2400c841910a500de215852b06460d5c27580b907ee01d41ef80d30dbe0f74186807100e60744030802d0bfe0b7405583890032027c42980f50832035c14983ab007200a414b88c3006e04f206bc8cf02760f14394821481a7007417a885281730c8c295842b06ae00440a982c704ee02e414340a180ba17fa02dc0d701a6016a036c83b0d99016e036805b08d2053439181170142049c2e2411781ae092408b414d8bce08ac3114147889a1dc2093c5250217146c428851881a701842f440bf88060a8c1a1851f017e0792036c5e7024e035c036801f00c2042c069822b0d9d049e06b85e700da007c030810b08d2084c090c71b0b59045e11588168217193c3c0837b08d617e2083c6cf03921e02069c5cb0b9211ac2e3405b80b6035c124405b8456016c30780d300c21e0438940d381ae184202dc05b084e034c03080df0b1e161c44e858881bf098c2f340d380b6109c20680d308da1c042c740d380b6109c2c882630c25))) (q (q (ReplayFast.packedGroup 6 0x4ec2ee8019004a017c42087610b150096005801b8b06001c06f85e48033173c0058583000e17941f1841f10861d02006c0610bd208740f440078076001c005802300e6001e01d806100ba17fc001800d0bc600fc2f380070a5e2082003c00d0bc6001c2488493003200a401d85830006017401f85e7083a115403085ff0b3224840db862304ea16fc0fa8186803300ec00685e3000e124c24880290b06000c02e803f0bce107422a80610bfe166400d8921036e188c13a85bf03ea1f6c09840078006017401d800d0bc600fc00c8141027204fc0218007080a00e4012802f087e16ec271885d07be02dc089402f859a0b44014802f00b203fa00cc03b0b06000c02e800d0bc600fc2f3841d00c216642ff8441088e014417481bb05ba18ec2338425081605542e780f7036e188c07685bf00321c542b5403f88fa14ac210819b0806012c202400d80760fc4011803b00c217a446a852b0b06000c1f88599002200142e7856b001a02ea01dc05d0bbe000c2cc84f10076094c0058583007e13644908197036e1f942f38527008217a2025c04305ba111a01fc05d0076178c02b85e9038e000c2cc84d50bbe13c437580030b3201742ef85e10bc600ec02b85e90096065c0058583036e24840cf81f5007e02d409f8043080a137427284210471015e2478212809711f406c84550bcd00fe01d800b00ba177c0018217045e1f6c44d85e903b6042201ec5bf036a04dc01e802b085200fc2a5804a807716fc02e8056805f213c1544007844e100a001c05d0bbe00bc2c189210006001c2df81cd045201dc43f86930bd203dc08780470076177403180870a5e00542e7806f041e026421a834f09ed018e02e80070b7e177c278883b0bc2227428185e703ea14b4037403b812601ec2b585cf038a003420f811c800f000c017892100ba177c278862300c615ac02e85df09e2160c31185e704a6015c00385cf083e00ea031c5e70842074402b835b02b5015e2ef84f101a5000e02e85df09e2000c2df802301a5000e017805d00ee18a429680030105013e0a385e6805f073c0178063001600bc01885e100ba20ec2df85df09e2019c2f185e9038e0e042818205040e14e4268804e80630204011402f805e01840408628805f179c22a805d0bbe13c40f1402b805e00aa012c2ef0349008e01180610bd2178c268802d0bbe16fc276862907c20094018859905720d8c35440318a5601842f487d306920d5c1a885cf0bba04ec03886d0804b018401685df00460df41bf85e90bc616fc276858301f203ac29e84d102da0e6c1c1402380c217a439685be800b0d6c016801503ae10d405780d500fa00940608023000a0222015c02b034d009603f83d907ba027c0548788804714ac1ad80af01aa075c03e8023004a24dc0608271096a228a012c1d701aa14ac032823080470d6c06a81d700fa10d42958025063608c445183df06120c3426280a904fa200c3b2400581aa015c0c4821104e21b84053811902e2038c00288e4802310ac1918031029e1ffc0428011074e0eac01187b4810f053c297835702ba020c2128002810b10ac191805f0ffe026c18684c68047008c01482f30d31000e0e6822900de06b40d5820f0006230c0e5811481070734114806f035a06ac106820f000607cc0b7871880f3147442b819080cf1484033808a809f1a7c0274077842614940e6808b10fe1a4c188882880eb1e9c2f4406d8f4e178202fc14f004d0026004802c809f05b40b28618809b1abc2d6400189b2103c34b80fd010a00040fe404589b21c12021c16f01c100d62908421017100ce0198077008a010c01a85e9003e01b2022c033008a142c2fb805d0b5a07fc29b4045806e14b41c685e9003e01e441d8120806b00d4019c38d006e16d42fb85e9006601742d680450a5a10840504045806e0e342da805e806b010c28585f700ee00d41318074808701343024037808a177c27880430bee148401b8623024901160218037003e14cc2f48045009e1d7c046842d005a201c07b82f90069011604680810065010e1c68045010601dc35585f7012e020c03b8045006e010c1c686ab0bd2086c2fb808700ea005c0e084d30d3617b41e48898810f06540164043806e01141c6808300ee1aac2f485f70086013c3af81b5005a0be407b880a8107020c043808d803e01742d687a5002d021e2198035010713bc219883b015501d62c480550b0901160228075006e1fd42d6404580ea01741c685f70a3a14641218045092a01dc041806d0c09020e3ca85de80ef180c02a85f080eb01d422a860480eb1154026405587260e3c2f4801f0bbd010e02a804300ea013422a804d0bd20e4c2fb840d006e0e3403b81bf084e10942c286e90ba101d602185f7084200b2021c055071a007c2ef84f106f6010c35580aa808700dc02a80750b5a007c2ef837b009a11540214075803e177c1c7838d0a3a146412180450916125402687750be1015601b838d00aa01d403b80798a3a1464121848b008901de02e85f680eb18140d1862280ab00dc1c685ad00aa17dc0df8421102222fa02ac0370b5a07e40d1838d003e177c03b807508b204943e2836503c2041c02a813280ef10341c68421084e18142c4817f0df21dda03ac1f9071a1aac37186028013002401a406f839a1a4c114809d1121019e11f869d1092) (ReplayFast.packedGroup 5 0x1e00180010b5a002c008802d000e053c41d85a8800f001c00888bb000216b400c800f002d0066008842b0c5100460018425001e178400387a50bba17a401a80010b5a03cc00b400f80060d5c0ae400b800e000c00085990016003c0a7802711b1003e2ee85e9000216b435785e0801716640058628801b0a642ee400b800e00b42f48003000216b400885f70e15001e2f48003000216b41a9800700f6132400587d10022005a005c07b0c51001e1a98003039a01ec3598628800700c400185c1001a166400c80010b5a009435785e8800700c42ee8003005617a400f85df065600342cc84db00021d1401a811a800700042d6800d0b3208640da84db0cfe03dc01585e9003e177c195801900aa07dc0018007084e002c0ec873d01ca1024095828b001e0d2c199400b805617a40018049000216b400685990432007c2ef87370032002c2f380230ae900ae0068599003200042d681f7043200c401b802b085215b2015c03900320e5c1ca8037001a166400085ad043206d426a874503ee0684015806902c618ba01cc00d0b32000438585ac806f00342cc80190002013201ac00105ad00c6012800d0b3217a426a80010b5a13e409a83310e8a006429f85bf036a156c056803c805f146449387a2801b00bc00c80010b5a003401885bf0bc607dc0498081019500c600585e6801b0fc4006402f800216b40cc802f005a177c09d84fd0bba178c26b811a805f0004040880c8017003401a80010b5a001c0058017000e17a400680010b5a13542cc85bf0f4a086c04986e4801717a4006802f09aa002a017c0070bd200042d684f3003216fc10d86e50f76088c347838d006e077c1aa861c8053242c09d85dd0ec21b42012c0010b5a007c003883b12a1008e27e81f9089a0dec282401b87d217a200cc0070bc1003600380010b5a16fc2f0802d018e19da003c5bf00c217a4003855d0bcd002e0408598800f00042d680610bd2000c2df80310bb6166442f856b01ce01ac0ab4003901a000600680030b32065c00088b5000e08ac02e813b0e86133a000c001001a178c2c184130016052c2f48001001a001c00180190b31002e00d8001801a002c011800b0b7e00342f1800700ba177c198822b000616642f0802900b6179c3d080250556065c022832d065e0002014c0030b32052c03a4025801a178c2e78411000e016c2f381290ead00662f285e30f56160a006c0070bca01742ef822b001a01842f08035009d003600c85bf00ba177c00185990bd201b40018599003216fc2f4821d09aa01742ef800d004a01c43fb402580061664003822b0c390066012807b0031009602e80030b32)) (q (ReplayFast.packedGroup 3 0xd400085ad107607fc006812d0309003600085ad000a0f1c00585e3000e0aac00185e90c521344010801d00a6030c009400b8bc6001c1558028800b002c2f08351000614bc00382ab001e179c3e880050019003e03084a70c51003600085ad0006179c3e88928801717842f185df00c217a42ee8399065622ec00382ab00060a341e883490672011c1a780d503ae01f400a84af11a9001e2e78003000e0184292800b0b32073411a80790a3a00bc0d581770f45002e003800b085e00340db8582801b0004062400b80061494000800d00160d4c275854903660312006c00303ae1e72005c50b028a018445b80330019) (q (ReplayFast.packedGroup 2 0x3400382ab095e000a004c00900060014210800b015e003600089290b59002e00f85e9000a1084001852d001a13ac007800906aa002c2ee400f800600042d681ff0332001c15580130ad6014c4908583038a067a006c003000216b40e681d50b321354010400b8002006c2d64005805a00141e3800b0006) (ReplayFast.packedGroup 1 0x600044a44003800216b40ff80090bbe000c1b085e08007000c0028421015e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1830173 : (runProg 6 (evenMask 217) (s1830173,get4 s1830173 0) p1830173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h42 h60 h64 h106 h122 h173
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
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
  have u58 := (R u122 Z2946 122)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have u26 := (R (R (R Z4052 u42 42) u90 90) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u62 := (R (R (R Z4121 u42 42) u106 106) u126 126)
  have good : Claims4 f s1830173 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u26 Z1493 26),Z2639,Z4141⟩,⟨Z580,(R u50 Z1696 50),Z2835,Z580⟩,⟨Z926,(R u71 Z1991 71),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z926⟩,⟨(R Z1187 u8 8),(R u62 Z2343 62),Z4036,(R Z1187 u8 8)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1547,(R u124 Z2678 124),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z670 70),Z1786,Z2855,(R u70 Z670 70)⟩,⟨Z984,Z2051,(R u124 Z3295 124),Z984⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),Z2410,Z4071,(R (R (R u26 Z1292 26) u58 58) u154 154)⟩⟩,⟨⟨Z448,Z1575,(R (R Z2748 u113 113) u125 125),Z448⟩,⟨(R u71 Z730 71),Z1848,Z2911,(R u71 Z730 71)⟩,⟨Z1048,(R (R Z2217 u105 105) u123 123),Z3376,Z1048⟩,⟨(R u26 Z1386 26),Z2432,Z4092,(R u26 Z1386 26)⟩⟩,⟨⟨(R Z522 u67 67),Z1621,(R (R Z2800 u114 114) u126 126),(R Z522 u67 67)⟩,⟨(R u65 Z830 65),(R u6 Z1918 6),(R u124 (R u122 Z3091 122) 124),(R u65 Z830 65)⟩,⟨(R u7 Z1127 7),Z2276,Z3854,(R u7 Z1127 7)⟩,⟨(R Z1451 u157 157),(R u57 (R u50 Z2490 50) 57),(R (R Z4115 u42 42) u106 106),(R Z1451 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u62 (R u26 Z1499 26) 62),(R (R Z2644 u113 113) u123 123),Z4153⟩,⟨Z613,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2839,Z613⟩,⟨Z933,(R u71 Z1999 71),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z933⟩,⟨Z1198,(R (R Z2380 u106 106) u126 126),Z4040,Z1198⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1561,Z2683,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z677 70),(R Z1798 u67 67),Z2860,(R u70 Z677 70)⟩,⟨Z1000,(R Z2061 u72 72),Z3300,Z1000⟩,⟨(R Z1346 u155 155),Z2414,Z4077,(R Z1346 u155 155)⟩⟩,⟨⟨Z484,Z1581,Z2753,Z484⟩,⟨Z755,Z1852,(R u57 Z2922 57),Z755⟩,⟨(R u70 Z1086 70),Z2223,Z3390,(R u70 Z1086 70)⟩,⟨Z1406,Z2439,Z4097,Z1406⟩⟩,⟨⟨Z527,Z1634,Z2806,Z527⟩,⟨(R u26 Z856 26),(R u70 Z1941 70),(R u124 Z3096 124),(R u26 Z856 26)⟩,⟨(R u71 Z1142 71),Z2306,Z4020,(R u71 Z1142 71)⟩,⟨Z1468,(R (R (R u50 Z2562 50) u58 58) u178 178),(R (R Z4122 u42 42) u106 106),Z1468⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1529 u90 90) u126 126),(R u50 Z2650 50),Z4161⟩,⟨Z622,Z1773,Z2844,Z622⟩,⟨Z942,(R u71 Z2004 71),(R (R Z3234 u64 64) u191 191),Z942⟩,⟨(R Z1212 u72 72),Z2385,Z4047,(R Z1212 u72 72)⟩⟩,⟨⟨(R u1 Z377 1),Z1565,(R Z2696 u114 114),(R u1 Z377 1)⟩,⟨(R u71 Z714 71),Z1828,Z2890,(R u71 Z714 71)⟩,⟨(R Z1027 u5 5),Z2170,Z3310,(R Z1027 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2419,Z4081,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z504,Z1585,(R u62 Z2761 62),Z504⟩,⟨Z775,Z1884,(R u57 Z3010 57),Z775⟩,⟨(R u70 Z1095 70),(R u124 Z2255 124),Z3425,(R u70 Z1095 70)⟩,⟨(R u124 Z1411 124),Z2474,Z4103,(R u124 Z1411 124)⟩⟩,⟨⟨Z561,Z1638,Z2812,Z561⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u70 Z1949 70),(R u62 (R u57 Z3111 57) 62),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1150 71),(R (R Z2325 u105 105) u125 125),Z4024,(R u71 Z1150 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2594,Z4127,(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1535,Z2657,(R u70 Z277 70)⟩,⟨(R u70 Z661 70),Z1778,Z2849,(R u70 Z661 70)⟩,⟨(R Z949 u67 67),Z2042,(R (R Z3258 u123 123) u125 125),(R Z949 u67 67)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2394,(R (R Z4066 u42 42) u106 106),(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1570,Z2729,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z723 71),Z1837,Z2907,(R u71 Z723 71)⟩,⟨Z1039,(R Z2196 u171 171),Z3320,Z1039⟩,⟨(R u26 Z1378 26),Z2424,Z4086,(R u26 Z1378 26)⟩⟩,⟨⟨Z513,Z1615,(R u62 (R u50 Z2770 50) 62),Z513⟩,⟨(R Z787 u72 72),Z1892,(R u57 Z3014 57),(R Z787 u72 72)⟩,⟨(R u70 Z1102 70),Z2267,Z3644,(R u70 Z1102 70)⟩,⟨(R u124 Z1421 124),Z2483,Z4109,(R u124 Z1421 124)⟩⟩,⟨⟨Z576,(R u65 Z1673 65),Z2823,Z576⟩,⟨Z905,Z1958,(R u57 Z3118 57),Z905⟩,⟨(R u71 Z1156 71),Z2329,Z4031,(R u71 Z1156 71)⟩,⟨(R u62 Z1485 62),(R Z2619 u179 179),Z4134,(R u62 Z1485 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u62 (R u26 Z1494 26) 62),(R (R Z2641 u113 113) u123 123),Z4142⟩,⟨(R Z602 u5 5),Z1720,Z2836,(R Z602 u5 5)⟩,⟨Z928,(R u71 Z1993 71),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z928⟩,⟨Z1191,(R u62 Z2345 62),(R (R Z4037 u42 42) u106 106),Z1191⟩⟩,⟨⟨(R u71 Z311 71),Z1549,Z2680,(R u71 Z311 71)⟩,⟨(R u70 Z673 70),Z1789,Z2856,(R u70 Z673 70)⟩,⟨Z994,Z2054,(R u124 Z3296 124),Z994⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),Z2411,Z4072,(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1576,(R Z2750 u125 125),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨(R u71 Z732 71),Z1849,(R u57 Z2919 57),(R u71 Z732 71)⟩,⟨(R Z1051 u69 69),(R (R Z2219 u105 105) u123 123),Z3382,(R Z1051 u69 69)⟩,⟨(R u26 Z1387 26),Z2433,Z4093,(R u26 Z1387 26)⟩⟩,⟨⟨(R Z524 u67 67),Z1624,(R (R Z2801 u114 114) u126 126),(R Z524 u67 67)⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1935 70),(R u124 (R u122 Z3092 122) 124),(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1129 7),Z2277,Z3866,(R u7 Z1129 7)⟩,⟨(R Z1453 u157 157),(R u57 (R u50 Z2493 50) 57),(R (R Z4117 u42 42) u106 106),(R Z1453 u157 157)⟩⟩⟩,⟨⟨⟨Z141,(R u62 (R u26 Z1500 26) 62),(R (R Z2646 u113 113) u123 123),Z4154⟩,⟨Z616,Z1746,Z2840,Z616⟩,⟨Z935,(R u71 Z2000 71),Z3211,Z935⟩,⟨Z1200,(R (R Z2381 u106 106) u126 126),Z4042,Z1200⟩⟩,⟨⟨(R u1 Z370 1),Z1562,(R u124 Z2690 124),(R u1 Z370 1)⟩,⟨(R u70 Z679 70),Z1799,(R (R Z2880 u64 64) u184 184),(R u70 Z679 70)⟩,⟨Z1001,(R u57 Z2076 57),(R u124 Z3307 124),Z1001⟩,⟨(R (R Z1370 u89 89) u123 123),Z2415,Z4078,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R Z496 u3 3),Z1582,(R u50 Z2754 50),(R Z496 u3 3)⟩,⟨Z758,Z1880,(R u57 Z2924 57),Z758⟩,⟨(R u70 Z1089 70),Z2228,Z3413,(R u70 Z1089 70)⟩,⟨Z1407,(R (R Z2458 u64 64) u176 176),Z4098,Z1407⟩⟩,⟨⟨Z528,Z1635,Z2807,Z528⟩,⟨(R u50 Z858 50),(R u70 Z1944 70),(R u124 (R Z3103 u123 123) 124),(R u50 Z858 50)⟩,⟨(R u71 Z1144 71),Z2317,(R (R Z4021 u42 42) u106 106),(R u71 Z1144 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R (R u50 Z2563 50) u58 58) u178 178),Z4123,(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1530 u90 90) u126 126),(R u50 Z2651 50),Z4164⟩,⟨Z625,Z1774,Z2845,Z625⟩,⟨(R Z945 u67 67),Z2005,Z3245,(R Z945 u67 67)⟩,⟨(R Z1213 u72 72),Z2388,Z4063,(R Z1213 u72 72)⟩⟩,⟨⟨(R u65 Z396 65),Z1566,Z2700,(R u65 Z396 65)⟩,⟨(R u71 Z717 71),Z1830,Z2902,(R u71 Z717 71)⟩,⟨Z1032,(R Z2191 u171 171),(R Z3314 u126 126),Z1032⟩,⟨Z1375,Z2420,Z4082,Z1375⟩⟩,⟨⟨Z506,Z1587,(R u62 Z2762 62),Z506⟩,⟨Z781,Z1886,(R u57 Z3011 57),Z781⟩,⟨(R u70 Z1097 70),(R u124 Z2257 124),Z3446,(R u70 Z1097 70)⟩,⟨Z1418,Z2477,Z4104,Z1418⟩⟩,⟨⟨Z567,Z1639,Z2814,Z567⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u70 Z1950 70),(R u62 (R u57 Z3112 57) 62),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1152 71),(R Z2326 u125 125),Z4026,(R u71 Z1152 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z2615 u179 179),Z4128,(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1538,(R u50 Z2659 50),(R u70 Z278 70)⟩,⟨(R u70 Z664 70),Z1780,Z2850,(R u70 Z664 70)⟩,⟨(R Z973 u148 148),Z2045,(R (R Z3259 u123 123) u125 125),(R Z973 u148 148)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2396,Z4067,(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u26 Z424 26),Z1571,Z2736,(R u26 Z424 26)⟩,⟨(R u71 Z726 71),Z1839,Z2908,(R u71 Z726 71)⟩,⟨Z1041,Z2201,Z3328,Z1041⟩,⟨Z1380,Z2425,Z4089,Z1380⟩⟩,⟨⟨Z516,Z1618,(R u62 (R u50 Z2771 50) 62),Z516⟩,⟨(R Z789 u72 72),Z1895,(R u57 Z3015 57),(R Z789 u72 72)⟩,⟨(R u70 Z1103 70),(R u124 Z2268 124),Z3651,(R u70 Z1103 70)⟩,⟨(R Z1422 u90 90),Z2484,Z4112,(R Z1422 u90 90)⟩⟩,⟨⟨Z577,(R u65 Z1679 65),Z2824,Z577⟩,⟨Z907,(R u7 Z1965 7),(R u57 Z3123 57),Z907⟩,⟨Z1158,(R u62 Z2332 62),Z4033,Z1158⟩,⟨(R u26 Z1486 26),Z2626,Z4135,(R u26 Z1486 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u62 Z1496 62),(R (R Z2642 u113 113) u123 123),Z4143⟩,⟨Z607,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2837,Z607⟩,⟨Z929,(R u71 Z1994 71),(R (R (R u62 Z3182 62) u64 64) u190 190),Z929⟩,⟨Z1194,Z2357,Z4038,Z1194⟩⟩,⟨⟨(R u71 Z312 71),Z1550,(R u124 Z2681 124),(R u71 Z312 71)⟩,⟨(R u70 Z674 70),(R Z1794 u67 67),Z2857,(R u70 Z674 70)⟩,⟨Z996,(R Z2059 u72 72),(R u124 Z3297 124),Z996⟩,⟨(R Z1344 u155 155),Z2412,Z4073,(R Z1344 u155 155)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z1578,(R (R Z2751 u113 113) u125 125),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,⟨Z735,Z1850,(R u57 Z2920 57),Z735⟩,⟨(R Z1053 u69 69),(R (R Z2220 u105 105) u123 123),Z3384,(R Z1053 u69 69)⟩,⟨(R u26 Z1389 26),Z2434,Z4094,(R u26 Z1389 26)⟩⟩,⟨⟨(R Z525 u67 67),Z1628,(R (R Z2804 u114 114) u126 126),(R Z525 u67 67)⟩,⟨Z845,(R u70 Z1938 70),(R u124 (R u122 Z3093 122) 124),Z845⟩,⟨(R u7 Z1130 7),Z2280,Z3868,(R u7 Z1130 7)⟩,⟨Z1457,(R u57 Z2499 57),(R (R Z4118 u42 42) u106 106),Z1457⟩⟩⟩,⟨⟨⟨Z161,Z1509,Z2647,Z4157⟩,⟨Z618,Z1754,Z2841,Z618⟩,⟨Z937,(R u71 Z2002 71),(R (R Z3232 u64 64) u191 191),Z937⟩,⟨Z1207,Z2382,Z4043,Z1207⟩⟩,⟨⟨(R u1 Z373 1),Z1563,(R u124 Z2691 124),(R u1 Z373 1)⟩,⟨(R u7 Z704 7),Z1800,(R (R Z2881 u64 64) u184 184),(R u7 Z704 7)⟩,⟨Z1002,(R u57 Z2081 57),(R u124 Z3308 124),Z1002⟩,⟨(R (R Z1371 u89 89) u123 123),Z2416,(R (R Z4079 u42 42) u106 106),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z501,Z1583,(R u62 Z2755 62),Z501⟩,⟨Z771,Z1881,(R u57 Z2927 57),Z771⟩,⟨(R u70 Z1091 70),Z2230,Z3417,(R u70 Z1091 70)⟩,⟨(R u124 Z1408 124),(R (R Z2460 u64 64) u176 176),Z4101,(R u124 Z1408 124)⟩⟩,⟨⟨(R Z552 u140 140),Z1636,Z2808,(R Z552 u140 140)⟩,⟨(R u50 (R u26 Z860 26) 50),(R u70 Z1946 70),(R u62 (R u57 Z3106 57) 62),(R u50 (R u26 Z860 26) 50)⟩,⟨(R u71 Z1146 71),(R (R Z2323 u105 105) u125 125),Z4022,(R u71 Z1146 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R (R u50 Z2565 50) u58 58) u178 178),Z4124,(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1533 u90 90) u126 126),Z2653,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z627 u69 69),Z1775,Z2846,(R Z627 u69 69)⟩,⟨(R Z947 u67 67),Z2028,Z3246,(R Z947 u67 67)⟩,⟨(R Z1214 u72 72),Z2390,Z4064,(R Z1214 u72 72)⟩⟩,⟨⟨(R u65 Z399 65),Z1567,Z2707,(R u65 Z399 65)⟩,⟨(R u71 Z720 71),Z1833,Z2904,(R u71 Z720 71)⟩,⟨Z1035,(R Z2193 u171 171),Z3317,Z1035⟩,⟨(R u26 Z1376 26),Z2421,Z4084,(R u26 Z1376 26)⟩⟩,⟨⟨Z507,(R (R Z1610 u64 64) u160 160),(R u62 (R u50 Z2764 50) 62),Z507⟩,⟨Z784,Z1889,(R u57 Z3012 57),Z784⟩,⟨(R u70 Z1099 70),(R u124 Z2259 124),Z3517,(R u70 Z1099 70)⟩,⟨(R u124 Z1419 124),Z2479,Z4107,(R u124 Z1419 124)⟩⟩,⟨⟨Z570,(R u1 Z1644 1),Z2817,Z570⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u70 Z1951 70),(R u57 Z3116 57),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1153 71),(R (R Z2327 u105 105) u125 125),Z4027,(R u71 Z1153 71)⟩,⟨Z1481,(R Z2616 u179 179),Z4131,Z1481⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1541,(R u50 Z2660 50),(R u70 Z279 70)⟩,⟨(R u70 Z667 70),Z1783,Z2853,(R u70 Z667 70)⟩,⟨(R Z975 u148 148),Z2048,(R (R Z3260 u123 123) u125 125),(R Z975 u148 148)⟩,⟨(R u57 Z1229 57),Z2398,Z4068,(R u57 Z1229 57)⟩⟩,⟨⟨(R u26 Z433 26),Z1572,Z2742,(R u26 Z433 26)⟩,⟨(R u71 Z727 71),Z1846,Z2909,(R u71 Z727 71)⟩,⟨Z1043,Z2205,Z3372,Z1043⟩,⟨Z1381,Z2427,Z4090,Z1381⟩⟩,⟨⟨Z519,Z1619,Z2782,Z519⟩,⟨(R u65 Z821 65),(R Z1900 u69 69),(R u124 (R u122 Z3089 122) 124),(R u65 Z821 65)⟩,⟨Z1105,(R u124 Z2269 124),Z3689,Z1105⟩,⟨Z1428,Z2486,(R (R Z4113 u42 42) u106 106),Z1428⟩⟩,⟨⟨Z578,(R (R Z1687 u105 105) u113 113),Z2833,Z578⟩,⟨Z913,(R u7 Z1976 7),(R u57 Z3124 57),Z913⟩,⟨Z1163,(R u62 Z2337 62),Z4034,Z1163⟩,⟨(R u26 Z1487 26),Z2627,Z4136,(R u26 Z1487 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u62 Z1497 62),(R Z2643 u113 113),Z4146⟩,⟨Z610,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2838,Z610⟩,⟨Z931,(R u71 Z1997 71),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z931⟩,⟨Z1196,Z2359,Z4039,Z1196⟩⟩,⟨⟨(R u71 Z313 71),Z1553,(R u124 Z2682 124),(R u71 Z313 71)⟩,⟨(R u70 Z676 70),(R Z1795 u67 67),Z2859,(R u70 Z676 70)⟩,⟨Z999,(R Z2060 u72 72),Z3299,Z999⟩,⟨(R Z1345 u155 155),Z2413,Z4076,(R Z1345 u155 155)⟩⟩,⟨⟨Z474,Z1579,(R (R Z2752 u113 113) u125 125),Z474⟩,⟨Z739,Z1851,(R u57 Z2921 57),Z739⟩,⟨(R Z1056 u69 69),(R (R Z2222 u105 105) u123 123),Z3385,(R Z1056 u69 69)⟩,⟨Z1392,Z2435,Z4096,Z1392⟩⟩,⟨⟨(R Z526 u67 67),Z1633,(R (R Z2805 u114 114) u126 126),(R Z526 u67 67)⟩,⟨(R u26 Z847 26),(R u70 Z1940 70),(R u124 Z3095 124),(R u26 Z847 26)⟩,⟨(R u71 Z1139 71),Z2304,Z4019,(R u71 Z1139 71)⟩,⟨Z1462,(R u57 Z2503 57),(R (R Z4119 u42 42) u106 106),Z1462⟩⟩⟩,⟨⟨⟨Z187,Z1510,(R u50 Z2648 50),Z4158⟩,⟨Z619,(R Z1768 u3 3),Z2843,Z619⟩,⟨Z939,(R u71 Z2003 71),(R (R Z3233 u64 64) u191 191),Z939⟩,⟨(R Z1210 u72 72),Z2383,Z4044,(R Z1210 u72 72)⟩⟩,⟨⟨(R u1 Z376 1),Z1564,(R u124 Z2693 124),(R u1 Z376 1)⟩,⟨(R u7 Z706 7),(R Z1820 u164 164),(R (R Z2885 u64 64) u184 184),(R u7 Z706 7)⟩,⟨Z1003,(R u57 Z2083 57),(R u124 Z3309 124),Z1003⟩,⟨(R (R Z1372 u89 89) u123 123),Z2418,Z4080,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z503,Z1584,(R u62 (R u50 Z2758 50) 62),Z503⟩,⟨Z772,Z1883,(R (R (R u57 Z2929 57) u58 58) u185 185),Z772⟩,⟨(R u70 Z1093 70),Z2232,Z3424,(R u70 Z1093 70)⟩,⟨(R u124 Z1410 124),Z2470,(R (R Z4102 u42 42) u106 106),(R u124 Z1410 124)⟩⟩,⟨⟨Z560,Z1637,Z2811,Z560⟩,⟨(R (R Z892 u66 66) u90 90),(R u70 Z1947 70),(R u62 (R u57 Z3110 57) 62),(R (R Z892 u66 66) u90 90)⟩,⟨(R u71 Z1148 71),(R Z2324 u105 105),Z4023,(R u71 Z1148 71)⟩,⟨(R Z1478 u125 125),(R (R (R u50 Z2567 50) u58 58) u178 178),Z4126,(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1534,Z2654,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z628 u69 69),Z1777,Z2847,(R Z628 u69 69)⟩,⟨(R Z948 u67 67),(R Z2033 u8 8),Z3257,(R Z948 u67 67)⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2392,Z4065,(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R u65 Z405 65),Z1569,(R Z2721 u181 181),(R u65 Z405 65)⟩,⟨(R u71 Z721 71),Z1834,Z2906,(R u71 Z721 71)⟩,⟨Z1037,(R Z2194 u171 171),Z3319,Z1037⟩,⟨(R u26 Z1377 26),Z2422,Z4085,(R u26 Z1377 26)⟩⟩,⟨⟨Z510,(R (R Z1613 u64 64) u160 160),(R u62 Z2768 62),Z510⟩,⟨(R Z786 u72 72),Z1890,(R u57 Z3013 57),(R Z786 u72 72)⟩,⟨(R u70 Z1100 70),(R u124 Z2266 124),Z3545,(R u70 Z1100 70)⟩,⟨(R u124 Z1420 124),Z2482,Z4108,(R u124 Z1420 124)⟩⟩,⟨⟨Z574,(R u65 Z1670 65),Z2820,Z574⟩,⟨Z898,Z1952,(R u57 Z3117 57),Z898⟩,⟨(R u71 Z1155 71),(R (R Z2328 u105 105) u125 125),Z4028,(R u71 Z1155 71)⟩,⟨(R u26 Z1482 26),(R Z2618 u179 179),Z4132,(R u26 Z1482 26)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1544,(R u50 Z2663 50),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z668 70),Z1784,Z2854,(R u70 Z668 70)⟩,⟨Z983,Z2049,(R (R Z3263 u123 123) u125 125),Z983⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z2409,Z4069,(R (R (R u26 Z1291 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1573,(R (R Z2747 u113 113) u125 125),(R (R Z443 u2 2) u42 42)⟩,⟨(R u71 Z729 71),Z1847,Z2910,(R u71 Z729 71)⟩,⟨Z1045,Z2214,Z3373,Z1045⟩,⟨Z1383,Z2430,(R (R Z4091 u42 42) u106 106),Z1383⟩⟩,⟨⟨(R Z521 u67 67),Z1620,Z2783,(R Z521 u67 67)⟩,⟨(R u65 Z824 65),(R Z1901 u69 69),(R u124 (R u122 Z3090 122) 124),(R u65 Z824 65)⟩,⟨(R u7 Z1126 7),(R Z2271 u106 106),Z3823,(R u7 Z1126 7)⟩,⟨(R Z1450 u157 157),Z2487,(R (R Z4114 u42 42) u106 106),(R Z1450 u157 157)⟩⟩,⟨⟨Z579,Z1693,Z2834,Z579⟩,⟨Z925,(R u71 Z1988 71),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z925⟩,⟨Z1181,(R u62 Z2339 62),Z4035,Z1181⟩,⟨(R u62 (R u26 Z1488 26) 62),Z2630,Z4139,(R u62 (R u26 Z1488 26) 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1830173 ok1830173)
