import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145800) (lf 138549740404776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12101424440460528091144) (lf 9445746397716005191840)) (node (node (lf 401425) (lf 3162443) (lf 401425) (lf 401425)) (node (lf 12282388643) (lf 139652339056726) (lf 12282388643) (lf 12282388643)) (lf 14295916739) (lf 131407411962027)) (node (node (lf 84628054252200188107194376) (lf 3539327) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280873) (lf 53332287234073) (lf 1657386792662171728)) (node (node (lf 53328528777241) (lf 16644104312) (lf 53328528777241) (lf 53328528777241)) (lf 35737953509409) (lf 139103053766869) (lf 25502392412))) (node (node (node (lf 1122437) (lf 3227925) (lf 1122437) (lf 1122437)) (node (lf 15771984035) (lf 109963377180726) (lf 15771984035) (lf 15771984035)) (lf 129206509461699) (lf 195720318328868)) (node (node (lf 14161240211) (lf 3342687) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 136354743648356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311307530389) (lf 68726792478765)) (node (node (lf 7969822190145161560200) (lf 14362001413) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819259547) (lf 136903762026697) (lf 2056419)) (node (node (lf 11208532131) (lf 13422960712) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 53332690001999) (lf 8523735103))) (node (node (node (lf 110512261243017) (lf 3457321) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (lf 6376005711) (lf 1958055)) (node (node (lf 117110136283283) (lf 3441003) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558581) (lf 12617996333166656798742) (lf 1135039063399416036)) (node (node (lf 6241361941) (lf 17046683653) (lf 6241361941) (lf 6241361941)) (lf 16980123829) (lf 122610379350227) (lf 16443416757)) (node (node (lf 55528894308389) (lf 16644186232) (lf 55528894308389) (lf 55528894308389)) (lf 55531042021443) (lf 140202833862815) (lf 141304359002361))) (node (node (node (lf 647185) (lf 3408193) (lf 647185) (lf 647185)) (node (lf 62126769446959) (lf 117661971955796) (lf 62126769446959) (lf 62126769446959)) (lf 1712209) (lf 16175112361)) (node (node (lf 118209782161559) (lf 3424633) (lf 118209782161559) (lf 118209782161559)) (lf 35737953443865) (lf 48934106603593) (lf 132507192090831)) (node (node (lf 6375858207) (lf 13422878792) (lf 6375858207) (lf 6375858207)) (lf 12953575583) (lf 53332555817037) (lf 141303956054201)) (node (node (lf 100616656707747) (lf 131951596797976) (lf 100616656707747) (lf 100616656707747)) (lf 1630279) (lf 106389051217826615441096736) (lf 141303956250817)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 109963242962996) (lf 12416589993) (lf 12416589993)) (lf 13490512069) (lf 1876195)) (node (node (lf 1450129) (lf 3375445) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 131956025983066) (lf 1482805) (lf 1482805)) (lf 14430134419) (lf 8781713157805590528170)) (node (node (lf 119307280507029) (lf 1187845) (lf 119307280507029) (lf 119307280507029)) (lf 7084382990303170461848) (lf 119311441764553) (lf 1657386792661942320)) (node (node (lf 87046200935750735069642768) (lf 17046757502) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1441187619047604256) (lf 123709890928797) (lf 141304224719085))) (node (node (node (lf 1105927) (lf 3424537) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 123157516910646) (lf 7315267629) (lf 7315267629)) (lf 128656686538946) (lf 15906676963)) (node (node (lf 46730922074131) (lf 3473761) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091751) (lf 136355146301546) (lf 105015777091751) (lf 105015777091751)) (lf 119311307415701) (lf 68727060930605)) (node (node (lf 120407194837147) (lf 15033171973) (lf 120407194837147) (lf 120407194837147)) (lf 1126004372394033306) (lf 136904298930329) (lf 1859763)) (node (node (lf 11476983971) (lf 14362484822) (lf 11476983971) (lf 11476983971)) (lf 14161584323) (lf 69825498701855) (lf 141304358985951))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 11879702695) (lf 138551351017536) (lf 11879702695) (lf 11879702695)) (lf 7449862223) (lf 130857051930790)) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558569) (lf 119311441649815) (lf 1135039063399366828)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 16980025501) (lf 121510733439131) (lf 991287)) (node (node (lf 125905424130211) (lf 17046839422) (lf 125905424130211) (lf 125905424130211)) (lf 55531042086981) (lf 140202699612367) (lf 141304358969585))) (node (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (node (lf 62126769446953) (lf 128657088397396) (lf 62126769446953) (lf 62126769446953)) (lf 62127843418185) (lf 16712081609)) (node (node (lf 118209782210711) (lf 3539321) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719541) (lf 66526963769431) (lf 140203907735759)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 140200686117047) (lf 68725718605901) (lf 16980599019)) (node (node (lf 100617059360931) (lf 98967321215016) (lf 100617059360931) (lf 100617059360931)) (lf 13490512067) (lf 12986944727638820388896) (lf 9482770506747171569856)))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 1342097980676988962) (lf 123157382692916) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14564270277) (lf 1925347)) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112755220) (lf 125359358771296) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1744981) (lf 1941613)) (node (node (lf 119309428007063) (lf 11275378728) (lf 119309428007063) (lf 119309428007063)) (lf 1564851) (lf 136904298930391) (lf 16175194321)) (node (node (lf 106113677893785) (lf 11275477032) (lf 106113677893785) (lf 106113677893785)) (lf 17248559295) (lf 1135030266232520860) (lf 17249050861))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 1417387) (lf 136351656640566) (lf 1417387) (lf 1417387)) (lf 5436448837) (lf 15906676933)) (node (node (lf 46731190542357) (lf 3375461) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 138554572243056) (lf 100617327796375) (lf 100617327796375)) (lf 8117540287063797563540) (lf 132507057873125)) (node (node (lf 120407194820755) (lf 15704342533) (lf 120407194820755) (lf 120407194820755)) (lf 2072769) (lf 9150593986187843240088) (lf 16712114405)) (node (node (lf 15235113123) (lf 15033573472) (lf 15235113123) (lf 15235113123)) (lf 14161633475) (lf 123710025195735) (lf 141304358756543))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 16040452267) (lf 119860189937736) (lf 16040452267) (lf 16040452267)) (lf 16040730831) (lf 1876137)) (node (node (lf 7822230220957885309060) (lf 3441009) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279136297) (lf 122609976533143) (lf 62129856929839)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 35738356211743) (lf 9224371956933029675210) (lf 2039929)) (node (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (lf 125907571876035) (lf 8265145767599913156766) (lf 141304358904001))) (node (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (node (lf 7084346957107568115856) (lf 139652204838996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 101553901350691461298487312) (lf 1925227)) (node (node (lf 7896026205551422750854) (lf 3391869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719529) (lf 66526426882073) (lf 16040943791)) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (lf 12819292319) (lf 53332555767837) (lf 17114816731)) (node (node (lf 6715398561535624495238) (lf 116559507521576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13893165251) (lf 141302345490649) (lf 3187075)))) (node (node (node (node (lf 73733) (lf 3244303) (lf 73733) (lf 73733)) (node (lf 15772000427) (lf 136351522422836) (lf 15772000427) (lf 15772000427)) (lf 58829979639883) (lf 15772442787)) (node (node (lf 14161191059) (lf 3391835) (lf 14161191059) (lf 14161191059)) (node (lf 16443187381) (lf 138553498501216) (lf 16443187381) (lf 16443187381)) (lf 1531272257522401300) (lf 62129722712109)) (node (node (lf 7969714099905612644488) (lf 12214902838) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1466539) (lf 136903762043033) (lf 2056437)) (node (node (lf 8265006124671624773776) (lf 12215001142) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 17248559289) (lf 53332690034775) (lf 16980484317))) (node (node (node (lf 1630343) (lf 3162407) (lf 1630343) (lf 1630343)) (node (lf 15906218149) (lf 116561118134336) (lf 15906218149) (lf 15906218149)) (lf 7315628109) (lf 1958115)) (node (node (lf 83418980840616371454885892) (lf 3506533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 828762948696850582) (lf 139654889193596) (lf 828762948696850582) (lf 828762948696850582)) (lf 9003002018649834291348) (lf 130307900350637)) (node (node (lf 2214830107) (lf 16643981317) (lf 2214830107) (lf 2214830107)) (lf 2072749) (lf 52233044189259) (lf 16980549845)) (node (node (lf 55528088969251) (lf 15704662122) (lf 55528088969251) (lf 55528088969251)) (lf 46734143692867) (lf 123710025162959) (lf 1153061709118554302))) (node (node (node (lf 1417373) (lf 3244351) (lf 1417373) (lf 1417373)) (node (lf 8781505959783715651750) (lf 131954818023496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966972615) (lf 2040009)) (node (node (lf 100615582834835) (lf 3539313) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023605) (lf 999917878962077846) (lf 69826438324271)) (node (node (lf 4228128799) (lf 12214919222) (lf 4228128799) (lf 4228128799)) (lf 96114251527134608588390430) (lf 9224362949183415074970) (lf 16712114393)) (node (node (lf 8412526040113757855876) (lf 119856968712216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1026930679425286276) (lf 1843297) (lf 141304224751809))) (node (node (node (lf 927837191354318982) (lf 3424585) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1482931) (lf 128657222615126) (lf 1482931) (lf 1482931)) (lf 1080987069898670224) (lf 1630363545428901930)) (node (node (lf 48929945329673) (lf 3506557) (lf 48929945329673) (lf 48929945329673)) (lf 136901614297257) (lf 66526426865737) (lf 17114718383)) (node (node (lf 35736342749209) (lf 15704580202) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833775) (lf 68725718556701) (lf 2056411)) (node (node (lf 26940786647049) (lf 125355600674856) (lf 26940786647049) (lf 26940786647049)) (lf 1646665) (lf 141302345474265) (lf 3350935))))) (node (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 139649252048936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12101460469257547055112) (lf 9445746397716005126304)) (node (node (lf 663569) (lf 3342667) (lf 663569) (lf 663569)) (node (lf 12282388627) (lf 123159932829786) (lf 12282388627) (lf 12282388627)) (lf 14295916691) (lf 131407411765419)) (node (node (lf 88520954929301) (lf 1105925) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 66526963769369) (lf 1657386792662171696)) (node (node (lf 53330676293661) (lf 16912449543) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238511067168) (lf 121510733455517) (lf 208915598770268))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438178) (lf 116560447045686) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129207314800843) (lf 195719848296484)) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 138553766936676) (lf 1499191) (lf 1499191)) (lf 121510599237829) (lf 68727060930661)) (node (node (lf 1269787) (lf 14362386518) (lf 1269787) (lf 1269787)) (lf 12819194011) (lf 119311307448473) (lf 2056403)) (node (node (lf 11476967587) (lf 14227767313) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 69825498701911) (lf 8523604031))) (node (node (node (lf 6198790635083801870468) (lf 3506473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4228243495) (lf 128655746220096) (lf 4228243495) (lf 4228243495)) (lf 7449747535) (lf 1630375)) (node (node (lf 99516339658901) (lf 3457387) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813353) (lf 119311441748119) (lf 1080994218402152620)) (node (node (lf 10537361557) (lf 17046741118) (lf 10537361557) (lf 10537361557)) (lf 16980123821) (lf 122610379350219) (lf 9298276040562678857908)) (node (node (lf 55528894341157) (lf 16912449553) (lf 55528894341157) (lf 55528894341157)) (lf 46734412161093) (lf 122610245099727) (lf 141304359002353))) (node (node (node (lf 647199) (lf 3440961) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 119860995244116) (lf 35737416605737) (lf 35737416605737)) (lf 53331750412361) (lf 16711983305)) (node (node (lf 100615985488019) (lf 3449251) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023593) (lf 66526426882133) (lf 17114734831)) (node (node (lf 10805829787) (lf 14227767303) (lf 10805829787) (lf 10805829787)) (lf 17114341567) (lf 68725987057755) (lf 16711884985)) (node (node (lf 11342766243) (lf 136349643374616) (lf 11342766243) (lf 11342766243)) (lf 47833655337027) (lf 12986944728738600517664) (lf 141303956119745)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 116560312827956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564270279) (lf 15772459235)) (node (node (lf 1712273) (lf 3391829) (lf 1712273) (lf 1712273)) (node (lf 169328549208100) (lf 136354072559706) (lf 169328549208100) (lf 169328549208100)) (lf 14698569923) (lf 9224444023324234301610)) (node (node (lf 101715631349911) (lf 1089553) (lf 101715631349911) (lf 101715631349911)) (lf 9150449853405433594024) (lf 136903762043093) (lf 1657386792527724592)) (node (node (lf 106113677910169) (lf 10200743953) (lf 106113677910169) (lf 106113677910169)) (lf 11806208975238511067168) (lf 139103322218653) (lf 141304224719069))) (node (node (node (lf 73735) (lf 3473689) (lf 73735) (lf 73735)) (node (lf 7315234853) (lf 125356540198966) (lf 7315234853) (lf 7315234853)) (lf 128657491869899) (lf 15369789637)) (node (node (lf 29139004465171) (lf 3490145) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 138554169589866) (lf 105015777091735) (lf 105015777091735)) (lf 134705007206597) (lf 68726792429645)) (node (node (lf 10537361555) (lf 15033475168) (lf 10537361555) (lf 10537361555)) (lf 1581237) (lf 136903761928345) (lf 1728691)) (node (node (lf 12013854883) (lf 14630469649) (lf 12013854883) (lf 12013854883)) (lf 15235326147) (lf 69825364451415) (lf 141304358985919))) (node (node (node (lf 368657) (lf 3178801) (lf 368657) (lf 368657)) (node (lf 12819243183) (lf 139650862661696) (lf 12819243183) (lf 12819243183)) (lf 14027448523) (lf 1974501)) (node (node (lf 6641530511650192507012) (lf 3342703) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953558553) (lf 122609976631495) (lf 1957999)) (node (node (lf 1319069) (lf 10200743943) (lf 1319069) (lf 1319069)) (lf 1135012671294636188) (lf 138003542139083) (lf 1040471)) (node (node (lf 99517413499043) (lf 92369177608216) (lf 99517413499043) (lf 99517413499043)) (lf 97926681079912863791333380) (lf 140202699612319) (lf 141304358969569))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 131955623329876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 62128917192781) (lf 16712081577)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974313) (lf 53332287348761) (lf 140203907735727)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 140200686117039) (lf 68725718605853) (lf 16980599003)) (node (node (lf 11745419427) (lf 100066832859176) (lf 11745419427) (lf 11745419427)) (lf 13893181639) (lf 123710025212121) (lf 9482770506746634698944)))) (node (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 125356405981236) (lf 11745468587) (lf 11745468587)) (lf 7969930299079227113608) (lf 1859779)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (node (lf 12416622771) (lf 128657893703776) (lf 12416622771) (lf 12416622771)) (lf 51132995510293) (lf 62129722712165)) (node (node (lf 88520954912905) (lf 12080021509) (lf 88520954912905) (lf 88520954912905)) (lf 1564843) (lf 123709622509721) (lf 17248952557)) (node (node (lf 123708011454617) (lf 12080021521) (lf 123708011454617) (lf 123708011454617)) (lf 106115691389105) (lf 1135028616763703452) (lf 17249050845))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 138550679928886) (lf 15906218155) (lf 15906218155)) (lf 6241787981) (lf 16443547845)) (node (node (lf 46732801155093) (lf 3391845) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 139654083887216) (lf 105015642742935) (lf 105015642742935)) (lf 9003002018649834406036) (lf 139104396091627)) (node (node (lf 14698143899) (lf 15704563818) (lf 14698143899) (lf 14698143899)) (lf 1482925) (lf 9150593986187843141784) (lf 16712114389)) (node (node (lf 8338730055520019054755) (lf 15301640209) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235375299) (lf 123710025195727) (lf 140204578693311))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 12819226791) (lf 123158724870216) (lf 12819226791) (lf 12819226791)) (lf 13893198023) (lf 2040049)) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 999917878962176198) (lf 69826572574799)) (node (node (lf 1810589) (lf 12080021511) (lf 1810589) (lf 1810589)) (lf 69823350956087) (lf 8191345281055680184474) (lf 206716306915384)) (node (node (lf 6641602578041397330052) (lf 109961363914776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377182403) (lf 9371954918371161129118) (lf 141304358772929))) (node (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (node (lf 8855234388183685070992) (lf 119861129461846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 123709085573321) (lf 1630363545496281162)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 106115288719513) (lf 53332287332425) (lf 140203773485263)) (node (node (lf 14966579351) (lf 15301640199) (lf 14966579351) (lf 14966579351)) (lf 17114325175) (lf 68725987057741) (lf 2089211)) (node (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 14430036163) (lf 123710025179297) (lf 3195139)))) (node (node (node (node (lf 172037) (lf 3260687) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 138550545711156) (lf 11745452195) (lf 11745452195)) (lf 58829979607107) (lf 1876069)) (node (node (lf 10403111059) (lf 3440987) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 139653010145376) (lf 101716973625493) (lf 101716973625493)) (lf 1531274456545656852) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 12885991488) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1466523) (lf 123709622493385) (lf 2007267)) (node (node (lf 1335331) (lf 12885426193) (lf 1335331) (lf 1335331)) (lf 17248559265) (lf 53332690034767) (lf 9445872513900345131228))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 1941677) (lf 117660629778496) (lf 1941677) (lf 1941677)) (lf 1695823) (lf 1859783)) (node (node (lf 99516071190675) (lf 3539301) (lf 99516071190675) (lf 99516071190675)) (lf 855785096552431766) (lf 1761367) (lf 139104127639725)) (node (node (lf 1946378261) (lf 16644087928) (lf 1946378261) (lf 1946378261)) (lf 2072733) (lf 1558297154291458122) (lf 16980549813)) (node (node (lf 55528894275619) (lf 16107044881) (lf 55528894275619) (lf 55528894275619)) (lf 55530236715075) (lf 140202833862871) (lf 1153061709118423230))) (node (node (node (lf 94568470151300) (lf 3277119) (lf 94568470151300) (lf 94568470151300)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (lf 16040714439) (lf 2039977)) (node (node (lf 118207768879251) (lf 3252619) (lf 118207768879251) (lf 118207768879251)) (lf 31339638497305) (lf 999917328870719638) (lf 13503584176538449985582)) (node (node (lf 6375612447) (lf 12885426183) (lf 6375612447) (lf 6375612447)) (lf 11732696719070564040734) (lf 9224371956382669815962) (lf 16712114361)) (node (node (lf 1368103) (lf 123155503644696) (lf 1368103) (lf 1368103)) (lf 8412670170696942895236) (lf 53332690051161) (lf 141304224686273))) (node (node (node (lf 1187857) (lf 3457353) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 131955757547606) (lf 12148170915) (lf 12148170915)) (lf 1080987069898621072) (lf 131407546245347)) (node (node (lf 84628054252200188107210772) (lf 3539325) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297241) (lf 48933972287513) (lf 9372026984762365821102)) (node (node (lf 53328528793625) (lf 16107044871) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833759) (lf 123709890978005) (lf 2072701)) (node (node (lf 10920724719606218145828) (lf 128654135607336) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 48933703852101) (lf 141302345474209) (lf 3416479))))) (node (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 100067638165556) (lf 12416524455) (lf 12416524455)) (lf 12101460473106039095304) (lf 9445746397715736690848)) (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (node (lf 1466531) (lf 125358956118106) (lf 1466531) (lf 1466531)) (lf 14698602707) (lf 9224444023324234498250)) (node (node (lf 84122774184073) (lf 1089543) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184537) (lf 66526426767385) (lf 13577312605488510795824)) (node (node (lf 53330676293657) (lf 16912539772) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047669808) (lf 139103053766813) (lf 208915598770268))) (node (node (node (lf 1351813) (lf 3162391) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (lf 129207314768067) (lf 1603340847750348836)) (node (node (lf 1220629) (lf 3408225) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (lf 134705007239381) (lf 62129722662989)) (node (node (lf 50029859676187) (lf 14630469637) (lf 50029859676187) (lf 50029859676187)) (lf 16845889691) (lf 136903762026649) (lf 2056371)) (node (node (lf 12013838499) (lf 14228267092) (lf 12013838499) (lf 12013838499)) (lf 13356277955) (lf 53332690001951) (lf 69826438225983))) (node (node (node (lf 7379382255801213173892) (lf 3522857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 131954281152576) (lf 7449468967) (lf 7449468967)) (lf 7449731147) (lf 15235342503)) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813337) (lf 122610110881991) (lf 1135039063399415980)) (node (node (lf 1286299) (lf 1187847) (lf 1286299) (lf 1286299)) (lf 16980123805) (lf 138003676373211) (lf 1040505)) (node (node (lf 88255274414894044026257412) (lf 16912621692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530505183301) (lf 140202699612375) (lf 141304359002337))) (node (node (node (lf 9961593105864873607174) (lf 3473729) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (lf 62128917192783) (lf 16711983273)) (node (node (lf 118208171532435) (lf 3473785) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023577) (lf 48934106603545) (lf 16175194319)) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (lf 106115691372719) (lf 53332555816989) (lf 1153058410180837560)) (node (node (lf 11745435815) (lf 138548666662936) (lf 11745435815) (lf 11745435815)) (lf 47834058006599) (lf 12986944728738600452128) (lf 141303419248833)))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (lf 13490512009) (lf 15369789635)) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (node (lf 169328549208084) (lf 138553095848026) (lf 169328549208084) (lf 169328549208084)) (lf 14698569875) (lf 9224435015574619766954)) (node (node (lf 119307817394327) (lf 1187973) (lf 119307817394327) (lf 119307817394327)) (lf 9150449853405433495704) (lf 119311441764505) (lf 16175194349)) (node (node (lf 123705863954585) (lf 10201735192) (lf 123705863954585) (lf 123705863954585)) (lf 1441187618644951072) (lf 139103053717661) (lf 17249050869))) (node (node (node (lf 188423) (lf 3490073) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 5436448843) (lf 130307497681093)) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107859607) (lf 139653681234026) (lf 101717107859607) (lf 101717107859607)) (lf 134704470204565) (lf 68726792429613)) (node (node (lf 14698127515) (lf 15301640197) (lf 14698127515) (lf 14698127515)) (lf 1581229) (lf 9150593986187843240136) (lf 1126034062429536434)) (node (node (lf 15235080355) (lf 14630920282) (lf 15235080355) (lf 15235080355)) (lf 13624729795) (lf 69825364451407) (lf 141304358887647))) (node (node (node (lf 630801) (lf 3211569) (lf 630801) (lf 630801)) (node (lf 11745452199) (lf 116561655005256) (lf 11745452199) (lf 11745452199)) (lf 14027448519) (lf 2040037)) (node (node (lf 7822122132367603810436) (lf 3375473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524816023607) (lf 122609976631447) (lf 69826572574827)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 1564735) (lf 122610245066907) (lf 1040439)) (node (node (lf 125905692565667) (lf 98966247473176) (lf 125905692565667) (lf 125905692565667)) (lf 97926681115943859833552900) (lf 140202699579599) (lf 141304358969537))) (node (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 136353669906516) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192777) (lf 16711753897)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974297) (lf 66526426882121) (lf 17114718443)) (node (node (lf 12819095707) (lf 14630838362) (lf 12819095707) (lf 12819095707)) (lf 140200686117023) (lf 53332555767885) (lf 2072827)) (node (node (lf 12282290339) (lf 105564391079976) (lf 12282290339) (lf 12282290339)) (lf 14430052551) (lf 141302345490653) (lf 9482761497348356702400)))) (node (node (node (node (lf 873787397950718084) (lf 3162383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611234467) (lf 128654940913716) (lf 11611234467) (lf 11611234467)) (lf 1663051) (lf 1859747)) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (node (lf 12148170901) (lf 131956428636256) (lf 12148170901) (lf 12148170901)) (lf 1531274456747122756) (lf 68727060930667)) (node (node (lf 119309428007061) (lf 12080685108) (lf 119309428007061) (lf 119309428007061)) (lf 1564827) (lf 136903762043081) (lf 17248952497)) (node (node (lf 7084274890716363292816) (lf 12080783412) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691389089) (lf 1135030266232471708) (lf 139104664527069))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 1450157) (lf 139650191573046) (lf 1450157) (lf 1450157)) (lf 7315529805) (lf 15369543845)) (node (node (lf 46732801187861) (lf 3424613) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552530086) (lf 138555109113976) (lf 855785096552530086) (lf 855785096552530086)) (lf 9002984002601856041108) (lf 132507057873069)) (node (node (lf 14698111123) (lf 16107044869) (lf 14698111123) (lf 14698111123)) (lf 1482909) (lf 9150593986187708924056) (lf 16712114357)) (node (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 8338874188302428700867) (lf 140202833862875) (lf 140203773386943))) (node (node (node (lf 1286277) (lf 3506485) (lf 1286277) (lf 1286277)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (lf 14966972619) (lf 1974473)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542185) (lf 999917878962176150) (lf 69826572574767)) (node (node (lf 1302559) (lf 12080701492) (lf 1302559) (lf 1302559)) (lf 69823350956079) (lf 9224371956933029675162) (lf 17249018101)) (node (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377215173) (lf 9371954918370892693662) (lf 141304224751857))) (node (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 123159664394326) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1008921229322158224) (lf 1630363545496281130)) (node (node (lf 31338296188949) (lf 3441021) (lf 31338296188949) (lf 31338296188949)) (lf 136902151184567) (lf 66526963769429) (lf 140203773485231)) (node (node (lf 14966841503) (lf 15301927012) (lf 14966841503) (lf 14966841503)) (lf 17114325167) (lf 68725987057693) (lf 16846250203)) (node (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 14430101703) (lf 123710025113761) (lf 3219847)))) (node (node (node (node (lf 303109) (lf 3293455) (lf 303109) (lf 303109)) (node (lf 129204361715875) (lf 139650057355316) (lf 129204361715875) (lf 129204361715875)) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 128658162139236) (lf 134702591025317) (lf 134702591025317)) (lf 12544200349672429617172) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 13422862408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1400987) (lf 136904298930389) (lf 2007251)) (node (node (lf 2617548835) (lf 12886089792) (lf 2617548835) (lf 2617548835)) (lf 9445602264933327044768) (lf 69825498701915) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (lf 5436465227) (lf 1859751)) (node (node (lf 117108257235091) (lf 3359083) (lf 117108257235091) (lf 117108257235091)) (lf 855784546461073558) (lf 52232641372183) (lf 139104396091565)) (node (node (lf 2214830101) (lf 16912449541) (lf 2214830101) (lf 2214830101)) (lf 12953493677) (lf 1558297154291458074) (lf 16443547861)) (node (node (lf 29140078370853) (lf 16107315312) (lf 29140078370853) (lf 29140078370853)) (lf 46734412128323) (lf 123710025162911) (lf 1153061708313116862))) (node (node (node (lf 253969) (lf 3309887) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 138551887888456) (lf 35737416622121) (lf 35737416622121)) (lf 16040845519) (lf 1646761)) (node (node (lf 100615985504407) (lf 3375481) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119913) (lf 1777753) (lf 16175194347)) (node (node (lf 4228112411) (lf 12886007872) (lf 4228112411) (lf 4228112411)) (lf 12953575607) (lf 1810525) (lf 17249018073)) (node (node (lf 10846928735012546469894) (lf 125354526933016) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1026937276495052932) (lf 53332555735073) (lf 141304224555201))) (node (node (node (lf 139273) (lf 3490121) (lf 139273) (lf 139273)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (lf 14430150867) (lf 131407546245323)) (node (node (lf 84628054252196339615170568) (lf 3359103) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184565) (lf 66526426865689) (lf 1974385)) (node (node (lf 53330676293663) (lf 16107233392) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588483047582) (lf 139103322218715) (lf 208915598770268)) (node (node (lf 10920688686960707141640) (lf 131952670539816) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 44535120437257) (lf 9445746397716005191888) (lf 3449251))))) (node (node (node (node (node (lf 1597573) (lf 3227913) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 105565196386356) (lf 12416524453) (lf 12416524453)) (lf 12101460473106039078920) (lf 9445746396616225063072)) (node (node (lf 1319057) (lf 3342673) (lf 1319057) (lf 1319057)) (node (lf 1466515) (lf 128657491050586) (lf 1466515) (lf 1466515)) (lf 14430134467) (lf 9224444023324234498218)) (node (node (lf 101715094462613) (lf 1106053) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 123709622509781) (lf 13577312605488510795824)) (node (node (lf 87045020344130017658339344) (lf 17046683655) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1441187619047669792) (lf 139103322218709) (lf 141304224768221))) (node (node (node (lf 1613957) (lf 3408153) (lf 1613957) (lf 1613957)) (node (lf 3288703013) (lf 119858981978166) (lf 3288703013) (lf 3288703013)) (lf 119860593516738) (lf 1603340847750348836)) (node (node (lf 29138736029715) (lf 3440993) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 131957099724906) (lf 101717107957911) (lf 101717107957911)) (lf 121510599237781) (lf 62129722662957)) (node (node (lf 1270031589472165906) (lf 14630821978) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12013887643) (lf 136904298930377) (lf 1859795)) (node (node (lf 15235063971) (lf 14362001425) (lf 15235063971) (lf 15235063971)) (lf 13624713411) (lf 69825498701903) (lf 1720444884026638398))) (node (node (node (lf 7379454313395251101828) (lf 3195179) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (lf 6375989319) (lf 16040648871)) (node (node (lf 117110136316053) (lf 3342701) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136309) (lf 122610110881943) (lf 1135037413930598572)) (node (node (lf 14832345243) (lf 1105937) (lf 14832345243) (lf 14832345243)) (lf 16980025517) (lf 122610379350171) (lf 991319)) (node (node (lf 99517145063587) (lf 17046683665) (lf 99517145063587) (lf 99517145063587)) (lf 55531042054213) (lf 122610245099679) (lf 141304359002305))) (node (node (node (lf 1302673) (lf 3506497) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 125358553464916) (lf 62126769446957) (lf 62126769446957)) (lf 53331750395977) (lf 15369576617)) (node (node (lf 118209782145171) (lf 3506553) (lf 118209782145171) (lf 118209782145171)) (lf 66524279021593) (lf 53332287348809) (lf 16175194287)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 106115691372703) (lf 68725718605909) (lf 17114833147)) (node (node (lf 12282306727) (lf 139648178307096) (lf 12282306727) (lf 12282306727)) (lf 12027664488512300269574) (lf 12986944728738332016672) (lf 9482770506747171700928)))) (node (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 119858847760436) (lf 58827026571307) (lf 58827026571307)) (lf 14027399365) (lf 15369789603)) (node (node (lf 1543675923) (lf 3473749) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 139652607492186) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8043744303020015894674) (lf 9224444022773874507946)) (node (node (lf 101715094462601) (lf 10201636888) (lf 101715094462601) (lf 101715094462601)) (lf 9150449853405299277976) (lf 123709622509769) (lf 17248952559)) (node (node (lf 123708011454623) (lf 11274616849) (lf 123708011454623) (lf 123708011454623)) (lf 12953575609) (lf 1008927827197329564) (lf 141304224653533))) (node (node (node (lf 319495) (lf 3522841) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 131953610063926) (lf 11611234469) (lf 11611234469)) (lf 7315497035) (lf 16443613413)) (node (node (lf 29139004497941) (lf 3539297) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 136355548954736) (lf 105015642841239) (lf 105015642841239)) (lf 9003002018649834406084) (lf 110016824868412175078228012)) (node (node (lf 10671579283) (lf 15301910628) (lf 10671579283) (lf 10671579283)) (lf 1581213) (lf 8265118743802991411352) (lf 16980582645)) (node (node (lf 12013887651) (lf 15033171985) (lf 12013887651) (lf 12013887651)) (lf 14161600707) (lf 105785658223678075989245982) (lf 141304358887615))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (lf 14966989007) (lf 1876169)) (node (node (lf 7822230220957683957892) (lf 3408241) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339772715033) (lf 118211661586583) (lf 62129856929871)) (node (node (lf 1286293) (lf 11274616839) (lf 1286293) (lf 1286293)) (lf 35738356211759) (lf 122610245001371) (lf 712759)) (node (node (lf 125906229436579) (lf 100065759117336) (lf 125906229436579) (lf 125906229436579)) (lf 117111478853827) (lf 140202699579551) (lf 141304358904033))) (node (node (node (lf 1433735) (lf 3227973) (lf 1433735) (lf 1433735)) (node (lf 106114751783081) (lf 138552693194836) (lf 106114751783081) (lf 106114751783081)) (lf 101553310987325458780586000) (lf 1117024664285675688)) (node (node (lf 7896026205551489900678) (lf 3375485) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297269) (lf 48934106505241) (lf 16040943823)) (node (node (lf 14966579355) (lf 15033171975) (lf 14966579355) (lf 14966579355)) (lf 12819292335) (lf 68725987057749) (lf 17114816747)) (node (node (lf 12282355879) (lf 109962437656616) (lf 12282355879) (lf 12282355879)) (lf 118211393151171) (lf 123710025179345) (lf 3162371)))) (node (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 131953475846196) (lf 129204227498147) (lf 129204227498147)) (lf 58829979623499) (lf 15772442819)) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (node (lf 12416622741) (lf 136354475212896) (lf 12416622741) (lf 12416622741)) (lf 1531274456747122708) (lf 62129722712141)) (node (node (lf 6789122479188201341064) (lf 12214255621) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 2056383) (lf 119311441666201) (lf 9445818464107209818288)) (node (node (lf 8264866511433774596240) (lf 12214255633) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744825) (lf 1826911) (lf 16980549853))) (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 1417381) (lf 109964048269376) (lf 1417381) (lf 1417381)) (lf 6241755205) (lf 9003074083391570215076)) (node (node (lf 83417800140907063963435012) (lf 3457381) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855785096552530070) (lf 139654620758136) (lf 855785096552530070) (lf 855785096552530070)) (lf 9003002017000365523092) (lf 139104127639781)) (node (node (lf 981871590655615122) (lf 16107217008) (lf 981871590655615122) (lf 981871590655615122)) (lf 2072757) (lf 1794139) (lf 16980549861)) (node (node (lf 29139809902627) (lf 15704342545) (lf 29139809902627) (lf 29139809902627)) (lf 1613893) (lf 123710025195679) (lf 1153061709118554334))) (node (node (node (lf 1417349) (lf 3522869) (lf 1417349) (lf 1417349)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 16040714443) (lf 1974441)) (node (node (lf 84023517546408279781031942) (lf 3506545) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953542169) (lf 972895731106496662) (lf 69826438324303)) (node (node (lf 2214846491) (lf 12214255623) (lf 2214846491) (lf 2214846491)) (lf 69823350956063) (lf 9224371956933029609626) (lf 141303956283609)) (node (node (lf 8412526040113556504708) (lf 117657945423896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 954873085387358340) (lf 9371950412022486253726) (lf 141304224751841))) (node (node (node (lf 1695919) (lf 3408201) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 125358687682646) (lf 12282405043) (lf 12282405043)) (lf 1080978823360086160) (lf 1630362445917274154)) (node (node (lf 48930482233365) (lf 3473789) (lf 48930482233365) (lf 48930482233365)) (lf 101717107875993) (lf 53332287332377) (lf 17114718415)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 17114325151) (lf 68725718556749) (lf 2056427)) (node (node (lf 31339370061861) (lf 123156577386536) (lf 31339370061861) (lf 31339370061861)) (lf 7896134315035445444742) (lf 141302345490593) (lf 3326211)))) (node (node (node (node (lf 565253) (lf 3326223) (lf 565253) (lf 565253)) (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (lf 120410416439491) (lf 195720318328900)) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 12148056213) (lf 131956697071716) (lf 12148056213) (lf 12148056213)) (lf 121510599237843) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 14228168788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259563) (lf 123709622493337) (lf 2007219)) (node (node (lf 2885984291) (lf 13422362641) (lf 2885984291) (lf 2885984291)) (lf 1597507) (lf 53332690034719) (lf 8523735135))) (node (node (node (lf 79790579942186610048679940) (lf 3424553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (lf 5436465223) (lf 1958087)) (node (node (lf 117108525670547) (lf 3391851) (lf 117108525670547) (lf 117108525670547)) (lf 1515577) (lf 5839052823) (lf 139104127590573)) (node (node (lf 6241394717) (lf 16912523388) (lf 6241394717) (lf 6241394717)) (lf 12953493661) (lf 12765570287955624935450) (lf 16443547829)) (node (node (lf 55528357437477) (lf 16643981329) (lf 55528357437477) (lf 55528357437477)) (lf 55530505150531) (lf 140202833862863) (lf 1148555359906676926))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 62125695688745) (lf 139651399532616) (lf 62125695688745) (lf 62125695688745)) (lf 8781650092566125297862) (lf 16712081637)) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119897) (lf 53332287348821) (lf 140203907735787)) (node (node (lf 6375596055) (lf 13422362631) (lf 6375596055) (lf 6375596055)) (lf 12953575599) (lf 53332555817045) (lf 17249018041)) (node (node (lf 10846928735012479320070) (lf 128653061865496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1026937276696404100) (lf 12986944728738600517712) (lf 141303956250849))) (node (node (node (lf 270353) (lf 3539273) (lf 270353) (lf 270353)) (node (lf 1499315) (lf 138552827412566) (lf 1499315) (lf 1499315)) (lf 14698586323) (lf 131407546245291)) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973658265) (lf 66526963769417) (lf 62129856946225)) (node (node (lf 35736342732825) (lf 16643981319) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 123709890977949) (lf 25502392428)) (node (node (lf 10920724715757726105608) (lf 136350717116456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12101460473106039095364) (lf 8302034753247350751392) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x984367855d096e029406580fb011a057c56947f391da1fca61ec183102f205c0324c3b818e0a344ca4c39844e0e3261bc33113390d460be8351071530d660789c49807022404382d9058e300c4ce4c33815e0a32618c2cd058e30be4ce8341132930b619b899498570dcc3dc47578eae1cec4ca872f138230ac4ce82d90e6e26d439c89a50e3e137461688df0ff6213c3a287470e920a3414589c91352266405981c106e626344c880e103ce0af2616c2d90ea530ae1988756901320240274c2983822c8a613c9c90d9a26f23abc9b9138a1d5c4d2873d136a1a6c6038c0d8e82265439989c109ba306a5b7c50918091d5e4e28757136215bc5b78c0c984b02cc611c781184323d43fe88510519307e28b8c0496df13745b7873f132a1cc460d89c0983b1d244cc4c1b8e3e1d4c16c82c705ba1d144ce8999132227241b48c1783ce2f7a606cc17181930660598496982f27144dc89b50d361d5c4d8856f0efa23c447a87fb0ffa237c45a8bfd134213743a987471352145c4c68c138cba0b9c4c84bfd878e187a3abc9c509ba26e45fe87571382304c4d4850f0a26141c4d0898d134a305c4da869b078e187c45987fb11be1d4c3a282e513921f4c4ce4c178e7e265416f80b30ea61cfc4ca8c1591be1fec427828c98272ff43ab8c118e8e2702607c69b0efd2ff65fe8c0d8eb22702605cb4d0c3d30264d285071809301e46f87f18ff623c43bf47ef8fe21fba5fecbfd0116021c3018747135216ec6004bfd938a01442ae84a5134a16543ac89c117fa26842878c058e8e26a23c1c7fb11e21e0a601cbff13312b36566888c98031d144e44bfd93722ff45fa89b509ba1cc439f89c1132a1e0c47a87fd111a1d1c24b89a90166144c4c64bff86d20e725fec9b90d2a26f44dc8bf517f7192c4da4bf986e626625fbc0b305192fd634d83c717e7187c5f8cacd11692fbe1e38bed8c3e2d2c24a4b758eea12145ba4beb83822f9c5f4cb430c412f9e05981c105b60a3a440c8eb11012f961d383dc97c711fc2aa409d813a03aa5f0c48508fa164a5efc2f105692f76548851114ed1afe043808b135226c4288860486870d0c35f834500b50d0e3cd83430b092f6e16d803d02012f66540850b14e116162c2805a97af0dac37587bc97ab0da43b387ba96cb14345b24bd384f20a825e8c7fb114a178a5e7c1e1057121ee46a887a979b076c3244bcb83da0ae25e4c3e10c912f1e5a288de978b1b7c5834bc391ea1df25e0cb4305212e561818b94977f09a4101481f8ff6222c24c42a5854a0e2a3fcc0650ff2207a5dec46d0bcd2e2e2428b8a9777222c47988a4977323d43c04bb78eea1cb25dac1350651211640188449767238c41f4bb1969a2c8a5d7c36916bd2eb6565885097572b2c4464b7986ba2de25d4c623174f2e1c41e4ba58b9a2e8e37b87b696a7079c5a94ba1971a209a5cfc25300f12e762f48b9b8ffa229a5ccc8910f02200447c4b9785de2e5639a876497272e344304b91865e0cb402d4b8f8e6a0bf43b24b8d91e6213a5c5c5b109a92e2643b8b8791e622ca35ec6bd00b52e164738b83915a20b25c0c7fd11c12dfe1a6838696fb1c8c26a4b2f965e101a5bdc27f07320ada5bcc27f056d2dde13b82ef056d21063ff884096eb170c211855a96e70bc415d4b718dc61ee25aac34516a92dbe3c08b6d91be2dae47988f096d31fec478878096cf142c3b24b6588fa135a5b1c76b0aa92d862cb84d496bf09dc17482b696bb11f428383498b7613521a3c3470692016a5adc50709a92d5e23f8b5696b310942ad4b578af6155242bc80310ad2d561a1805a966b2cd446f4b5384ee0bac15c4b51900222425a7c7d90ec92d3624c8b4b916e23544474b49851e2d1e44888ad10a92d16479888a96872bbc42948fd91fe23f25a0c8e1167f238c4684b3d8b8a136a59dc87b11aa239259cc283166f0a0400a483b91b620ea59ac7fb109e0a42595cb2b10812cce3e3879a96630bd43b24b2787da2c9a597c87d10852cb6473840310fb200443e4b2b8ffe2ca6472875290332064439c8db10e52c9e23e850909ad2bde57b884e964b09dc17782b896470f1c3114b2182a6164258fc7cb0a521d9258ec47d0a16135258dc88111d621b2584c45b16112c6637c845b00f12c5e110868e962b1a4c33a4b138dba1a3a588c7350e592c3e34d8672961b1a6c3bf8673161723bc45ec8ff11792c2612b8078960f1f243db4b058c2a0052581c21b06512c0654c892b13622b7257fc3150aad2bf6395831b0aa92bee39b860f0e592be64598af791e6237a569cad300012bd61bb85cf0f7d16362c6805a95e702941474af1826a1552577c7ff116d2bb6308872c95d71fec445849695bb0cec56e4ae9850a0a1c00a4ae786761aea572c6870476016a571c1b50365205e40b880b809e1fd63fa880a8fdf1fbc0004ae18c2e10943464adf8002013c3f788eb10112b7619c805a8d771aec02d4adb8d461dfa56cc3ed09a52b5e1e38a5295ab107c1da4ad380ca1fcc476881695a3205c0324acf824602940514acd8efa2b2e3fe88f495930eac1d38684958f038426b4ac584fe1cb2561c0c709692b0616c8a1e89db13b453a84ff149d13b627484ed14a52afe55e8a1f05b2281255ec2c7059a281a55dcabb157a29842748a64957b13d42718a74957729b453e84df152d) (ReplayFast.packedGroup 6 0x164267bc30b018e0c3267ac7c319e7022c0448cf18dc61c5a677c3b709690a4e4868293052e1cb425a83ab07b1338e0e086208bd70edc209431f80a20c7c2f585bb0b8a163a2f5c5eb19c626f2676c681065133ae28c8b9499c727243a28c6c8bd717ac4d889c9134a165c2ae8ce313421964674c7451381339e3088ac499cb185c5624ce389e6332c45287fb11161d144e08ce1892a0f1c66248199032019266fc4f719693376059828e999713cc3cbc46d0bbd17ae4e48797134a17ac2f68c011996270266dc2fb13193356110868c99971cbc3b286591342196c4c8864d136a0afc6658ccf83820a2c5a18b22999726545cb8c6899670384179811e9123021c04282bf05be22425a3c6110d0922ce070898c91232634070811e8f2f0c7c02885950b62164a18fc06b00ce26a418f88910ba90c7e028831f0b2a16d42c9431f8f2e019c0358ccf0ba2150c4d48cb319962d1c60887c1135219344da88b30dda1ca43dc831f0d1d2006638880111ad2d1e5a38ccb19aa32ca66cc1150222028a63cc089010e31e266bc3630f71335639689a9180a2704576860919a722cc4da4bd197a2222a668c5e311562004433838c960b252448686131609333e4d488918bd62242666c6090e59332e035806700a215142c987670bad33260438085057e0b9408f898c998f0d741ce4cb3935222464488c1097372e6c470489180d6019c02888910bda17543e08594912326a444880510eca1cbc2ca85930b6a3212448c9a9134a1574448898d05f63152448ccb3132a139405984971122200442a874f13320be44c88be7198b19344da4cc383820a42660c03d03822efa65fc269040132f624b8cbb9122200465cc855051932d60c285e29963021c0428067129203b407882ed02412d1e2a080510b1e17ac2c9806700d6175c3e2871d134a26a42ae8cb1131a32d45a38c2c99671d1c3a789c105de26625a3c4e50166125c5a38cb2996f019c02880a1026d32d63b28c1099670afc1464cb19352021c0428067129232c465681190242027c07882fb182132c64d48b95182132be65589a8995b01444868099019d32ae1b98c5499531dbc39787b90f6e1e6c189806b0d161a1c2a183b3084d329e13c872c994b09a438148b391663212651c55d0c05321e4d88c838ade1df2459c8b3190522de2da860291670f8c4dc88b3190e1882459c653116e1ffc44787670eba186c3ab84dd00a61b0c3cd855d116626c4293851d134232864d28c9d878e1252459c7670eae1d74029861b0d861e6c2ae89bd11661fec45284dd193a26942908581134226b42368c9f8b32177a64ec55d116e1ffc44784dd092a0f1c64dc659134132662c0855097630c6c396429f87c61374052829f131a325c4d28c990a562ec264cc3e3053e263464b89a5014a137460889a90a2e2ec64d083c71761325e292850d192b30144e04c938ffa223424b4c918ea62be43104c8f83da1922646c4290aa11896214855a853f26e414f869b138a0cdc3124c8b8ece1f0c3cd46258c4a270405283e309ba265416f8c898522319e42787fb186b237c3a94be98ece1e6a14fc625138202941f184dd053e265416f8be905210a7e14f8621116622d43fd87fd11be23d461a834118ce267263bcbfd078e2d32312c0a507c6137463b89a90a16311c4d28625190e26e263bc9b918ee321e3498c7a98ef02941f18c8718ee26c2401c80310d1321e64180f3190e176464184bb0c361d5c02986590a5e129c32986c30f361d9c6424c878f8232163a589c899070f8c4dc89c519031a6c6078c7f91ea31f63fe88b50c4131ee32989bc98f30d8c1ce4c7789ba149c28e89a1134a0f1c312cb4d0c4931d63b987b898df2b2c60743e398c227044dc83e3133a31bc4ca81c118a531be17e8c3f135214442858c47136226941a089c50d3615bc5f94acb959622d261fc089010e1d3c3a5899913920da43e6839c87c731844e08c3f0ff6233c43b8827137231bc1f189bc98e70614170838c87c71a4c32c89a107c6314e32d8990897f11b438043e3837e06e413484dd18e226c4288851d0a5226a44d2898d078e00f4201840707c612fc2348c5305c203f2638c46d0e1531be6308c6d8ca62702635c9c918d31d344cc4c6189ba30fc3fd88df18c226740da8c678ea631963a48999057e0b8c4c88c63811202140f3820a98c306d43a389a918c226440e089950e8a1d244e48999175e03844c682e70ea5318604480850e9226640f382f10415317e1e2861e87c70eec1f1840298bb1dac2eb4c35986a26e262dc61f18af15741db84b68d3b09ec13e801487931a741e4861e987f30fc4c881c1132a23c462b4c59814a0a8262bc9b9066e30d262ac74f1331314e4a2890900f602a40588ade98a30cac4ce4c4d85fa31340c2899c989f1f043cd4c4d857e0bbc17e8999133a035413480ff0e162cfe59f8828987f30fc625c65b138131263a789a8988f145428589a1078e2692621c74d139130fe45989b9187e310a622c6930c3d310e32b861f0d2626f261fc8b3036a26e43ab84dd011202141db861d0cae26f43a4899903ce082c32e82bf05e20bac17b89a10ea626744ca8bfd0776238447381bb134a1ff440088a711a220b461f8c04988305fc05780fa987f263426e8945121201ec028890d0a0e11f44d8846d030a1c2c38085e90bce)) (q (ReplayFast.packedGroup 6 0x11f4149808b173a021c02885910c0a271465589b50aba34fc4e087df0f962c744de89c909a61a8c3be88f511c622d46a3c47d00a224344a4874d0c3e26641db83f301c2039c25a8015160a032c14081ed0e5a0bbc18b82b49a7f0a4c0458b9d010e01442c886050e8a34fa5b6cb6d0ea532ae5ce8cab00a216446a385929a9b0e4415a4d4b8c1635263bb872c9a8f351c4e487451a69351e149808b010e181439e86809a8b14143a94d43935235063a3874b13821f2c4e44d3f8d022722655c7930c9a270465582930e8a272469ec7670f6d34ee46a88d29a731f5c3024d3788da0ffa655ccab1a6b19344e04d338c9e2682655ccab18012f1e5e3849499572e74028808701160a4c655858f0c7e30bc6024d318c7e134a658ccb1132932ae3e28604985f11f42694b9d852601445ce85d90bf232ac4d486bf0a0e27042c9855d0a2626346178507134a137419b8995016632f2655cc85173a17e40288747138214742c98767052632ac3dd448f801e004c2474c6193721a4c6308620827704ec0934c2f85ca0b7c6174d2f931a0b944ce4c9786e61eea5cec9ad00a2163c2c88c97173932be2868c04973b0a4c5ce89c10a1626a464287670f821eec2858cae9a5b0d8c3dd4bd58e9222ac4cc4b9d8e8a27244c689b10526157469789bd1a5a1d9c26e88e117aa238c4d488a70a12268467f846d173a17a43dd818506c62672697c74513921d9c14987c30dc61eda5eac8e111c6229c2cc874f0bc626640c28bd49a5b2dbc3a884dd0a6633fc3a94d278e9626a2692cc01138134563b6872c973b1f0c3e38753137a2674470846d030a2e725cdc1850bc62e6c3a94cff99fe33d44cc8bd5933a22ae3e38bd48ff722b445546818d020dcc4cc80510ff634542c84d1b88fa2b623fdc68106e626643fd8d158f96127a688c7fd1372182c4da8d0f8d461e123fec6950ef91fee4e2868106e626641b1899d069a1dcc149855d1292014448689b10b2a11fc687872d15d209e419089950ab60b041d3878111e223d43fd87fd10c221441c3828d030a02944c684b50a4a127a687c68106e626641b187af069a1dcc1498d0f160e127a687c0510b2a26c44e2899d0aba014c4de87ed1a1e182c4da86a306961e1469488f1131a1fec165818510c20e1a687c47f052601ac5828c55802204d43124be18d261882341cb0b0ce91a0602980510f261a0413f827913320d2c3e6849e8d031e4c3b9829300d6014c028868106961f4c34146818f2631542fc87cb0f9e27043b9829300d601443df8d0f0b261a040288be09a1f27144e0855d00a21e0447a87fd116a343c5f0cbe11809343e4de872d160a030425a83b70dda26e46228c6d8c1226d262ac7930ee60a4c03580510d0716542c8847f0f7e1a063968b05002204d42ad83290d0610a2253c999093f1d244e0431f8dc61fb2149c55d0b2e0c7c14989a918da26f468d89c118aa26746888d29131a127c2f689b109d6349c45287fb11e2349224fcd151332344413b8d1b13820bbc687831f0e660a4c035806900ce014c5cb851d094e127c2e882a10ee2151c396837318ea069c19486810445344662a8d111a3134ae0e089909a53021c04283030a4a1e62693c087010a177c2f1846d030a26844c6852106061e6262ac2931352343c68d89c11a3e3152692cd11138a348e2ae87809a430c643464d1f8f9a022404383691a3b0bd41ce4d1b85263012658c2cd05ca33244cc898d01b2031c6584d1980a601441a54c6d852626a43a38c6c9a2f1dbc36f8c2a9a2b0a4c6244d1393721b7c38b4d1185260c7c03580670b02161c2e84d0f85260c7c03580670baa15ec2eb4b678e662d9a686c6910e2d342e0338949020e024c0754d098f020704683c8fb10ae0a2a67fc087010a0afc16382d3132a26342868799818e0482149c2930f3227144e4831f0b2e15743a2874d13822664399850b0cb2268459b898d19fe17b45cb8765132a0afc17a82f90ca619344ce8991137a26d4134803d15b6070447d8845040533fe4d885010ca633fa682c5e31a071e04680cb6b114933fe4e289b1137a11b42ef88a50ff623c43be86a319892cde043808501c20bec08f4799863e01ac03385810b0e174a149c31f08fa157404380851292014448685bb0b8a164439c87670f3234044cc8293131a14340708119017a135c58283f3166e1cb2149cd01133226f43b387390b7626c42cb82931382140c67f89a119b6229c3fe88e10ea60afc1728bff13390a4e39c87c10a161d9417c8293132134063a489c10526314a5ffc089010e1f1c5ff4cff8a1211f40458085129224341f68b270826039c1e78015160a0a043964cfb95d21cb266dc46d09fe177a149c7c10e72142c3b282bf137a16ec4d8847d0b2e014448686590c9a26844da846d052626745c78305132a26340e08501007a0a2c42787fb10ee101c20283b707c212d426b809301951ffe0528cee8527268423689b50f821ce43b2876704d233ec46788d30ff61ffc42788a90bca0a4c0c28cda852726d40f987390eca0afc149898d172a265467ec1c1051533ee3e0870b0e121a4434986cb19f50a4e1bf873901e60a4c1844801900222aa67cc34d19f21c0a67dcca9137133e636587b899eb021c04282bf059a0b944cc898d01c2143408f479980a216ec2e2859119ea01442dd85c50f32) (q (ReplayFast.packedGroup 6 0x19644d086810c2203e43ba8051121a25242ae85d908da165423f87330f161b2c43cc7010f071e0c46748298cb2268432689b50ca61a040d280f9052615742be85811362269427383c7092a222c47988a510521f043768d3c905326f44e485a319951a060d280f90aba26e4340864d0cb6194c32c89b5132226f44d08693105215f42c089b1134a139c5f748298d260694149808b010e01442ae89c5105218144d8859509ce2ba4236873303821d944ca8d29131a00f46264829834a03e42ae87550efa23d447b88f111c6235447988b5105221e446988a50c3e18841db83c7038226944ca857b08fe34a44d884b5131a139c236879718e2029401e81f701fa12f42024ae998fe1df2340c68103491afe47188b48d03193466941a59292019c14980f913521afc3b581a513821cbc2428ae90e5a1a0426d8bd50a3209fc04e4ae993520a4c07c84850d02136c35f876b00d62fd45824681935206944e08bd50a2a268426e80f90d7e15f44d883e115d21a043088609137a26e44da846d188e1a4c1ff8b899712187a574c1a513821afc39780f90ed626a424282930e5a2e7407c89a9090a1afc3b581a513821cbc396890d12920eb45744bd58d7e06944e08bd50f8203e43b589a90526121469887b697ab03e44d48485052606944e084d50d7e1cbc3b58c6b01ce09fc5ea4c6391c620a235fc6bf034a27044d480510a1614442ca46bf98c61afa650c7cd0ec9318e07c8293135212143bc84d3121a252457483ad173b0c6c2ad46bf81f206944e086bf052626a424284d5173a1ccc3bc8c6301b62f52631c9990e66121426a8067129201ac0758c43090a13543b8872d17eb18444484b9d852606944e086bf1332022c04380510b2a18143e58c428d7f26a40d289c101f21214149855d173a17642bd85110d7e269426a8b370fc6039c4c68755133a27145fa899504ee1de45ea4bf581660b5c6114b9d935206944e080f9090a0a4c02885950a162c7426980e717392f56582872c973b1ccc24283f3160a21a43bc872c9677101447a8b3991c621e20d2c9a9034a3002575c5091a3523864d8857b13491e5604580890d221c5c36e864b13721a6c4da478b8e5a1a142128ae88d0303e43b58485121a25241f9863b19f6022c044878b0f2a18fc38b41a5834a26f437186809123004404d86248d030a4c07c87710f7e0abe1b98c1c839303844cc41a581f212142ae81a509ba0abc2c0850d138a263434089b90ffa23d43a2874911c627244cc88b511c21dc46308753136a0b7c30481c913291a0660080f90eea06941578581094a0a4c34087e4855f0abc60e483f8d9a1d5e30889b8855f03e441f857d13621dac4d281a509ba1214149806b055e145c07089a109b611b41f083f310d222443ab872d0ab6184421448918e6e1cec4da8995078e306c59d83fe90d324344a48b388eaf121413f872d026a2c12157c83f0f260a4c07c8485034a1d4441f857d0a6a0fb426d80e7160a1dac37e886900d201ac3ab872d05620abc32487bb0df520fe4d281a509ba03e4242829300a215744e285950bf2143c28989a1131a307441f8771180120fe41f8995109e26d45fa89b910d31f94600484f8c12072241fc2df01661d4c57588de905b00441f980eb09b51f9637687b68b27121439641c984ee1cfc39641a5983a0a4c07c848509aa03844c680e701a6134c0d289c50dfa1d44029890d129215741f683f3160a268400a850503da0a043f2875311be239447388f311aa22b444588f111a620b43fe89b90eea1cb42c982210366072439e857b136a1b244d886a30d0e11b43658700839326544d287430166072407e803d1321164e2c98741194226d23f2c2bf11220b9c4ca8991038e318a34ec3c70939164e48689490e7e1a7439641a58aba0a4c07c84850afa26c42c089a509ea069447088e3114e1d143a484d509a627244cc83ed17aa03844d0899d131a11b40c285e8834b13d43a987450e9213544e4899917aa038469740f98526022c0438051173a03e42c785930f26181207cc0f9138230143f28293173a32ac4da8587136203e44e0874513921d9c39c8089010a24344a4847d19fe134c26a8d1b07e626841ec84ff096a1d4c052809311be2c1400a88f30e5a213c0d5828104f606946858995041634ac14742918f861b8c69e40f98fca161c4d88cab173a0a4c65880f9139234f43718d3d0e721d9c3dd8765137a1b2c1a689b50cb21bb44d089b908da1a4c1c7899d05221c0469d886481f31f942c389b1196232ac5ce855d18f61ce461b89ad0b3a26d407c8c6885230afc1c38385030a09a44c68307132103e65cb8765132a0afc17d82f9131a26440c2826903820e34431886911c621ac41f8851115e080c14880f90bc532c63c987e48f2f139c3cb47e5995626d45ce82930116021c028855d138a16443028d3f0fca26f4351877d11ea238c45a8cb113821ccc3e58d41139226a423e8b1d1a8e134a658c29301162e7404380510b22181469f8cb1135233d44ce87d3180132c65ce80510b220a4c04580871a8218123f2c7e50fbe26744e082d919ea32c269fc29301162e7404380510b2218146a1829301162e7404380510b2218144e28cab136a11f469f873309a613544e087450e9227244cc87cf01c20fb44de898d1342354656d850516d9353e5c087529a7f) (ReplayFast.packedGroup 6 0x375e2ce85a314e5375654d8a810b322a3a6e9ca970ac62a2a6e8c5cd0b9e00326e7c2211ac111ae2358465102d37366e689eb05ce273a6e6c2d305a2272a6e5ca2d0d3628aa6e4c16f026d371e54d8563151d371612882550365370e0f586489b83116422a83b49b7f01b403885d09b7b00e401a84d69b7705cc0774db99526158c5434db79b6e2ab434d8aa49b6f187c5524db5853e26d26d9c69b0c3d36c630f889e9acb3594553869b153d36be236803d080936b603985d49b57009401182a09b5309ec3964da780e201b42ea4da58e1e1c4c3424da38902185c3964da182e603b26b8c3cf082525864ba8960808f021402342cb9ae227ac16589ca9ae30b8416489ce9acb1a543518a9c92eb25d453a84f113b5315600981af1313109c34749858c2e186400a4981896a0544257497d84fa120c396497981ce0ada4bac4e90a06275a4b8c8ff09d2249a4b6c8990ac623fa4b4c3a71b1d25563a0800f04fa25524b2c649081619ba4b0ca9714fa13ac4f1495d807200dc32441d38346074a4acc9cd05f628124aac0c112a30a8411b81d4929b0f64257494985aa33f24a3ca2105020a0c46d4233884a0ed2117c68504661a3a0e9c22f03a520b6243882c927f1de462a4015926e0052493c92312a1243648f894c920f246c4a449059232251a481c93f120523fe49588fe91e724ec47948ed928623b2475c93311d5236e48e88da9193245446448ad921e22b244fc92f113d2276488889c9133249c44c4079921a01e244bc90d112d21ae485886a806700840194029920a00a242fc01710bd011e01080468087008402140458042011200cc07d0056006203cc90700f1003600680788017002c03c4009801201e200ac97d002925464b48014929b259400a494992ba00524a3c9590029240e4c2801491ff25c400a48f393020052476c989002923ae4bc801491b7258400a48c992aa0052456c94d0029227e4ba8014913b254400a489992da005244bc949002921ae4a3801480df01bc00a406d80da005201cc039002900de01b8014806700cc00a40298052005242fc903002901c60388014806b00d400a404f90be013a000c85f0001019644f8064901f232440747f791921fda41bc8db106d208646d8820900f236c403484791da211a41cc8eb107120964758824905f23cc44c481d91fe225a40dc86b105d204e456889c80cb2074032480f90360192027c813009d2036406804e8fef203c02740018fee000258bc6190eee2c5a6b0c7771ae12ba63518ae891231234448482d801a20b262ac48d18a9310616b8c4099531f046544b7b86e62dea6acc0391ac1300e1408d6497af0bcc6ac47e58ede1f9258cc7d117ad2c4e15f8c0288df00e458c41898c222c4a0c3c07f030d02e603f81888037006c05c426b810209aa0e2c01d0389035e01680d683bb00bc0ee41df805e077a1f3c03107cd0f2e00f83ca807f020c2374019803200fa238c08308e102de00d80b695fb1c9457e4d9f8ede2bb259bc519166d2f163b78bc49a7f1ccc69f409d806a02721fbc03907ed0f6e01383da808f00cc0234af58ee62bd223dc08b08f511d6045847488f3022c23c4477811611da065c0230195033601180cc819f008c0674273811209ca138c08904e106560438194808700cc0214045806601120cbc087032d2c2601c8b0881d700d407540ed806a03b2077c03501dd07c601b81f081e300d407843d7804e0f5a068c02301a109d6044827483b300940ec4199810e0662570c77515c10f7601383dc87b3009c1ec43df804e0f7a0ebc02503ad075601281d483a700940e94d81804636026abc7791aad2f960138be49b3b1c742694d9b84fe35aa6ccc18505ae0e1a6cbc1530b2936561fa86489b27096c3814d918846184437786849b1f1a3c34282190d9123563718c749187235446148e380820482428c8e310a122fe47988be9b1b084c12c4d8b8d6a016a40ac81500c936262dd87ba879b101420383a10799361e46f86a30fe12046027889f1021361634a877e9b07158c53148d391a6235445443438e6e0d0a3f9c7f3000121362b187fc8feb09ac02787f5109921be46d886e9b0302540a180ce9aff158c3be4d7d8dda1efa6bdc6cb0f7d35e62e287be9aef1c0c6bac77f1ae72dac4674b91934a247c5c84d71865205145724d6f8ede1a1a6b6c7750d0d35ae0f382b49ad335a43a6874f150135a6512874b1469359e3a38749144935960f682bc9ac715d43c04d6186e22c226afc25104452bde57b828a8b17162c02d4d4d873235326aec4df0929356e150814f019935661b380dd056d355e3b98a8e97db13cc5f64b9f806e2e7a6aac6eb06ea1ee26a9c023004e12d26a3c4f319392e865d0828c9a7f11f428584b29a5f22ec42b828c9a57260403c4d1b82e2136a685c5550aae0ec42144cff8c422e9e5d381fe902b23ac40a4cfb96860a2a67ac3a70851334e011814f0d7932c60118027096d32ae3df87b706c61fb2635c68113821d1c0d24bff97fe26625a5c4951696188a626c27f188f0dcc15e4bf58ab62fbe190872c97ab1f0469e48f18d361df245ac2690e15223635183c711171df4414cbab09291e2e471888c8d0303e40d2855d0c9a194c32c89b5137a268441489c50d461a044d8857b134a13845f746818c9a26d432989bd1052271435180530d92)))) (q (q (ReplayFast.packedGroup 6 0x17741474b619dea3bbc48f8003000a001c781890319761f5c49584f701661f6448d81850faa005416b8659123a11b465c872b17061fec07d8b610bcd32ee7948cbb000600140038f031a5f0cc44814cbb923634bc65d4e279e3624da697cef50e3e0afc16b8e270ec932ee32c891d1dea3bbc48f83c7000600140038f0312061c9438f8f311e6a22b405984fb1a5e187c348879b0aba127665d849c9e6b1c7c28c8f33860e1d92798c659123a3bd4777891f000600140038ccf11393c0e003800500063c0c797c65911b53cb6003800500061f7c00a8f2b8d461dfc47a865b1e0f3b5444e4f039dea3bbc48f864d125e0f1c7838007000a000c78180150d46196c44e81c119f6387a794c64d125d3c1e78382bf1dea3c944878f2712320b0c7914f27804600847244f2585b63c8e32d89109e0f3bd400380050006146478388ac9e4316c42aa8ebf17153c7e1468f1d90a23b9278dc65f1e0624ba783c2c51e0d3c660e0826918fa218c1c24f178e9a250a78ac121023a05940cc4f13830a2f4460c4f11878e3c3e0e08b4a9e1b2e341454f0b8c9219641fb4f0986c61f343dd4f0784fe2412782c6a300293c0e0038005000619ac334889d199e2472780c6910d4618dc4974eff8e9e248a77ec1771a093bee3a589229df311542ac4ef7804600840c580dd022d3bd613f89231de71d3c48c4ef184f22452777c72b0e3e142c6a94eed822e3bae0b481989dd3141c7434ee783861882772c8f50efd3b8e27280b319761262770c0d513cd3b7e0e08a029dbb08c41944edb896a29c276cc73309713b5e13487089dab070463e4eb18e4e3ac430f4ed38d9a187c768cca51d9f2e1c4674ecd82fe0e32207c5870e661e6c11d840f00b53b2e0b48194881f052c0a7840e9d9326c4005800911fd1ab6356877e9d8f0bbc15a44478062202c2234ec58b9a1bdc3df4ec38f9a386a760c7d31b113afe0b580ea9d7b184c30a88ea888f111c75dc16115a13ae6053828c9d6f002c00680349d6b064c0904eb38046009c25c4e4b8a3a392a758c3b7095d3abe041807d080e267a756c5870afa03e448f8b5514713aae04980ca9d531f8c6f14ea78e661cc45334ea58fc62cc2751c23504e53a8635187009d3f23bc40e853a97ef0b5c5fb440f8e5e1f5c2c384b90c0e1804227840f08ed3a7625a8e9b88123a661d283d89d2f11fc2bd84b29d2b07045f04e938b7a16e433c4e91805600bc4b981c103fd3a3e04180810e113a36043808b034a180a744ce31038226ca35bc60b0d6e009401386369d0b3a247424e8b8046009c48f858709713a26043808b0526181a743c47d096532ce0c9851319653a16043808b0c090d0e49189a914e61dac1a1403f807e3a0e02788869cdb0b7416a8a46874314041d0446788da140470884670bce15d47364e8184ca1c2a354c6a90efd39fe680877c9cfb0b840c2838a9cf70e9c1ec4807900e203273cc47d0a1212ba437c80d10de0f3272fce5f017139de23689ee9ceb1cc431b866307ad39ce16d8bf69ce311f423f8dd488d7020c2354e6f807a388420283b907cd2b6628a8ad89cdb05ec40b4e619cc215421dec0ad077939ae24682830e5939a623486970e01399e1408e658c321cb2731c1db179139860b78558830f061c72fc80f106910ce2f384330bc537a60f786488287050c04a80ca874300f420283a1080d118e018802b1bd2257a1f2c46307ca101272ec185070d396e4ca8009001a002c4644d838ade360a6f8c4dd1be1396623e84b49caf27745158a771c7229526f7c7331bdd3956005889c9ca7002c4794e518ff6178a233c57308cd393e565877e9c9b118c2f34e4b85ea1ccc3b24e4981c20472723c73d07aa12ba722c3d3095d390e24285191c0d02b60568496877b20541de8ad09c8318443244e3f942a1b3450b4e3d816204021dec809077a1fca429ca950d9a2a4a2eec85517062d44429887b016613dc01e83c7193a2f6c2ee840696c3034c5b04e3b85020a0c4764e3981c238d271bc4851c6607b426d85c30cf138d628b83ed09ad38ce0f683f50cf138c603e808104050916120824503f50ef61de8494966f26644c68b37135138be1e386269c5b29ec715c6cd14f138a654f86cd1539389e28c890e9c370c1470d4e258e061c0412f846a972702cc6cc8b930519388e05a828c8cf300340048036885f19d421786789c4300f42034e1f8382189a70ec45519e9386e28c87649c3315c42b6880a9c2f15b42334e1599962782709c64d1481384623685010bbd383e27b8c1887430e841f34e0d81c22c9a705c46d0d9a1c023ffcb87171a188c3ff828e9c1311f42868e0781c21352436c17b102a21b2702c50d095d380e2b0846788ce177a700c269070937fe07082b683bf080c100819d03bd37f61348c729bf72a9c2368a569bf3115c2134df797761252418c83114ca1384529483189be139c5264821904220c26fac26918e137ce24083d3076937c63b282f505f627426f7c5251bdb0bec3b24de38e6614946f14deb904220326f4c46d0809379e041807f0bcd37965488a770b322a124d6c9ad001a002400588989bc70c143b24de18e9628326efca710e9629826eecaa51bb71d2c53b43458ed21e6c1a286ba9bb31a443cd4dd78dda29e2168cdd705a20b745024dd793d20b1c4f54dd59baa375c54185ab14e9) (ReplayFast.packedGroup 6 0x2d847c5872c8d6f1c8c35b4e7f82c62d8432482bd099e3ca235bcf89004e009430486370c9e192c328875116c2015c003800506521adc362822306620cdc03b824d0c923d341fb46b79f122d841948027004a182431b86910c9e247400380050006192c00a86b7043e240c3a289430f7e165c79a892b1c9a39fc66d4f89804e009430486370c962d847c5872d1f121efc79b4f8b80ae1ddc3b686c49f130154001854d1b913e1e407885b90b60d6a7bec37302c53d46144875102c6076c1b98f4d82c62d8415a82bd01c20c3a7a3c373128524663e889189e2f058c5b08023004a0ba41504f0196c20afc16e8f4c9de703845bc491986d21ee20b1c007000a000c48c81631e8d394621f84709b570ee456f4d3d8ee62d8402a85910a8e172c2e48d3900f1219e003800500061e1468787fd1e01058e7be84dd1b56058c48a8f51123624645b08023000e001400180250e6a0a8418083030ec222744568653002a09a4779834d06a634f44a1892b066e1dcc0c289030f760e3472685971ca2219a779c007000a000c329801502c624545b08023004a1cd41508303115a0c0444e8f7d09ba36ac7a8891b1de6249c61285110a2a247c495891d030a00f4236838710c6219c6318b390ff6040478b84069efb24643a4893b1efa3e1632989369efb058c48a8b610046009448c874912761cd4003800500060a84180889d060622b47a8891b0e9e249c3a689431f0a24ac1348c731ec6247c6d586591efa24727c2cf63123e001c00280030f9616ec32986590c9a1f9400a891d125e24cc01e84fb078e1a4c6d888b916a221f424a8f85080d3c0678088eb0c1624ba7c2c4610aba17f269ec9191ea2246c1a989430ee61f2c69e4f358b7e3cd26d5c163122a3d4448d891916c20afc1668dab0e6a24ea7c1c5670f013e0619b89149efb00f427d88670ff6218c59c8c63000e0014001892b030a0404329801508da388478bc4930bd13bfe2b38496997309a423687088b1f1dcc63a87bb1e961dcc5b0805700aa001403985cb02de163c194879b0cfe088a0b1c91902c63bfa24ec1bd05150636113838482c724640038005000612744878f7d1e2e127448780df0042008c08c816700aa3d440c68eeb16fa32e44a187bf02c601cc5b08057000a0ca437682229e43015401180210a1a11f408c8eeb09a93c5e48c8f211e2d3dfe2b787809efb14647a34f219ea23c842e6807912320a243a4893b1e96015c02a837518ea3dee3e0834a9ef3201c00c4f2192323c843a4893b1e962f520c6c05700aa0a247a8818d06953dce5b48860831b24640c68f169e37095c1be418d893a243c0018007000a3bcc49385bb031a3c6c4794d3d96c20154001834d0f761ee42df85c10b6a3dca69cc21f06ea0ca20c6c5290f961d9c69e87bb04ae194c37b865900f211dc0c68d389ebf009c0118f5e893b24640038005000612747a34f77804e008c283847d09613dd602b80551e731dec1a5449d92323d4448d82c1000e0014001849d12563dd44818cbd1e72243265ec0b30ade13dc65e4f399eee2462726c92b000e00140018f3912d916862d08e4c9eef309477f4f758006001c0028ef3124e3dd424e892b184a247c7a8891b12320b045c94f759ea2246c48c8b6100aa000c1a6835312861db43e087b90f7617142e685cf1ee7372403c8251065130962858c24893b246424e8efe9e433d4402b805505120d2a42ac66b061112760798007000a000c2888c25123e12742ae88550e321c7439789030ace3c8444c48558a22309448f80b301e624647a8891b05820a241468855125e3dcc3e58f169ee71d94332830890ab1444612891f016603cc1448007000a000c42888f510aa240c7b987df15b6005242ac85516a203cc7a887d70eca0c24336891d09f639661e38498984b009c01187331cb112767a8891b00060014003849d120624641608c248d3b13ec34e4f739ea20a243b2865b0611127628880f312323d4448d82c105121cbc3eb8f610eca02cc18486650cda24bc48e83c709f612722eec0b30bb93dc60e08ae89d6701540138023096a3acc23f85909d6b14a475a4f6f83e219227b6c92f000e001400189330d3636c27a8c9191ea23c5a7b5c6910efd3da622986489ecf1ce401380230b023d9623f84b69ec711f46a94eb5860a3ad27b0c72f000e0014001890d0a3a3a2a7afceb30e3a12c275ac02300423ad27aec5291d693ce60038005000615bc79c847f12193d461b18003000a001c7a889191e8e1f3463a4f5b8ee215521cac3950c013d6639187b69eaf1dcc3df4f558f7e0e443db4f519232001c00280031e961dcc7a88f469ea7172c2a84f5186da1f343dd85cf1dfd3d2e37c8f4a9e9f137427c84ff1d1624aa7a6cdab122934b63e687731a593d2e37b80789e930cac48a4f478e9223ca7a2c7c51a793d0e40183849e83060c1c34b61800e00140018b6111e609fc78d4f3f8b6a1eea79ec5990f2d3c0601380251e013cee10f86869e73001c00280030aba15bc658890c9e6f1d144a14f358b8201e2798c74711e53ca63a389229e371d2448c4f039e4e249a778c6eb0dd201e25b0cb611de13bd62888cbb8fc62e3a5b0cef5000e00140018f03120632ec3ec87d716c2243c28c875f00aa008c0108121023a3bbe06f819899731d3448c4b6199761d745b045dd8382)) (q (ReplayFast.packedGroup 6 0x3c8a658c56f11192da62868f268e1b1a8c5fe458f830a03ea086c56f16d100960038005000609d408688f30ea6237c5b5802516c2008c2c789150d6e24bc150873b1206303c475870d123e1adc49782750ea6237c5b5877f0d4624dc3c0856f1256001c00280030e8e1d1449389430b761f3c3f2458f84ea001c0028003021a23cc3a988df170e1c3448f858f126e3e2c0038005000622bc5edc65511b522be35b8c29125d163e13a8007000a000c08688f30ea6239442086b7125e246c0b18b610b1e22740e0826903f6076c74582b48b1f1bf40b18b6100ae00840128f88821b1adc497870d123e246c13a8007000a000c7a488c9021a24ac2c789030e5e1f5c3b285290a4e22b448e80b3078e126444788411a2d163e13a870d123e001400180071e92232471386b7125e001c00280031e5504360028003000e058c35b892f0e1a247c01180210bb222bc4a18bdb121e3c5c796852b021a248c48e8117078e03742c789030ade35743c588f51a1e24dc3e48ef11f31163e3e0872f02c60dcc2c74bdb915e250c2ec80050006001c7a488c902c61c3448f827516c203cc7be82b7197a240c39787c10ece2f6c3b287bb098e14ba5edc72f0ece1d9428a8da10f7522be0028003000e3d2446481630e1a247c48d8b611962240c39788af0eca3bec4568dd9056e0d34797818501663e7c5ed8f229f3f318c4318d989bb30614059872f0d6e24bc13a8007000a000c06980fb104e2e1c5a2874b124e14543b6891d078e1a742ae8dd90c3d3bee78b8efa9f1b05f440b4f2d80aa008c0108f14915f3bec0038005000632c448187d5002a3d2446481630e1a247c48d827516c23c5c45680b3030a3cb445388af18c6200c07d80d3056e0d341c582691e453cb648d80070006001478b88ad030a32c448187d5002a3e347cf8f2d0bcd3e7e5b08003000a001c65889030e5e1c3448f855f113212143b5872d0b2e1d7431d84d29f1b001c00280030bd23cb62368f2e9963001400180071e922324386891f04ea1d2c4938f17197a22b2433c0050006001c7c988c909221adc4978f611e5a240a386ccb10e1a250c6128efa8e1b001c001800519623c944568c2512461ccc7c988c9123609d47bb892b030a219c48187c11ece1d9c3b288990a42166448e8f8d114e178c2f3855d08da1e6c49b8f7d0e1a31d27c6c6b7125e001c00280031766345e32d8653113a330400a486792563094491873302c61adc4978007000a000c3bd8e4d1d66148448e8f8d10ce303c49b88eb0f92345a7ccc37318e93e360c288f911f61fec4018d990bc617a41a6846d1f1a1f2449b4f778e6614743e5876499630014001800704ea23cc6588f991eee15742c389031f3b2db43c04f99800e000c0028f759e5223ca658c007000600144798f99115a246c4958cb1000a000c0038f93119209d40b18b611eea0ada658c92b000e000c0028f99115a3e4c464891b04ea32c47bac34d1b32354e6a788629963000c00380051f263e644958747124e11f4456891b030a3e6c47387fb1eea240c39c8f671aa632c444c8509098e157448e85e30bd216742368943126e1d9c3e187ba9f3709d43a94f999f321434794410d82c62d8402a810d0332059c15b4f9982c63c9c7944f978f02240a7c9cb61004600943a082a09f231ccc0b18b310fb23aca792c73302c6015401180211bde1494090811d1ebe05942fd8eb30fb2066278bcf9302c509d615f8007000a000c78b893b1e92232413a8f2511593bde1ae82b484eb3bdc4a18f171276058c7c8835d04e93e4e28c8f2684eb00140018007057e3d24464816300aa008c010891b05aa24447c982749f230afc0b18b61056e038477d4ef7800a000c00382bf1e2e24ec7a488c91dee246c16a8f2284eb015c0108025041619ac13a4ef7857e3c5c49d816306d21f347c88ef71e9631d27c8c163057e0da40028003000e3d2446488ad05b63e444884f95878e15bc24a4f938566045c08e81670a5206627c8cb61057e35ac0b14f8f8e321eea7c6c007000a000c2cb85990f761dc444c4f4996c2008c012873505413c5e78b89371e92246c1718f8b8cae24427a4cf4902c60da479b4f4982c60afc5b08007000a000c7a44f17857e058c5b08007000a000c37e8f8b1e2e3d266b5889d05ba3d2278bc6fd1e2e3e2e15f816316c2015c010802512360b8c4888f8983ce35ac13a820a9e9b154422e86849e8f1bcc2e487be8d6f3d1c003800500061adc39888f30e321c6c0b18b610e8e1d1449389431e9a0af40748f4b1e9f192426887be9e9b000c00380050d6e1cc44798747124e1c647a3874512863b1438e816303de01e42e780e90f7e191c26d4f47800e001400186b70e6223cc38e871b02c61d1c3a2892712860de41bd80791e960fd42e686490566136a13ac24b04e93cd63df870f0f753c5e1ae81629e030bcc77946b78d6e193449d4ead84d235da35bc1630d6e3a2e3a28f468fbb0e143bf86c596d6218235bcf35004e009430486370d22193c48e8007000a000c325801502c6194444e8b6100ae1adc3658641056a0af43ee86c50e8a1bb44a147dd81a63c040b18007000a000c7a7875311ca239c69d8b830e061c04134846108da241c4958f1705e61f7446488ad007a03fc07e8177016624347458ead0a0e36843014f35804e009430486370c96) (q (ReplayFast.packedGroup 6 0x15448187d5004a1df447a8079127609d417c8f0684eb1ccc433876480f3000c0028007002e24343ea81630e8a250c3a389270b76382457588ad0a0a2472012c003000a001c00b890d00aa240c01288eb09ba3d7c03c827512851f5602a84dd02c6001c002800312563acc39988f312e2140c4878b6901c20bcc790405589ba3d7c003800500061ce42c38f6312e2248c3ea8055127501e603c86b7125e1dec35189370dbe058c1b98c750f7e1f3c69e47d589ba001c002800312e23e4449d4275800e001400187450e9624ec612892680ab13740b1892b09d6243c17d8f2c804b13747af86b7125e058c003800500061a6c3498903126e1ce42c38f631256248c4b884eb1276243c3ea8dec802f058c00380050006009400b890f05f623cc02a8f3680af1ddc30886f11e7501560b18025002e243c17682f300ae01541b98275126e23543e1834a84eb000c00380050d6e24bc0b18025002e243c17688c905ee22740e082f312360bec47982750ea62394420826903f63d4479440179222245419b8016887f1bb43dc42738f861ee200bc003000a001c481893304ea00940b18911122a0bbc47986b7125e0bac44e875311d2200c472887b11be2dac174891b1216005c644843f1d9a31cc3bf86a30d561874139880b123a221401e8e211ca2100a139c6b7125e1a8c139443f800e00140018903004a058c488891505d2246c13a82ef11e60bac44e875311be2dac13489370efe2f6c00380050006240c012816312222454174891b04ea0bbc47986b7125e0bac44e875311be2dac60788eb04d232240fc88e510f618747108403087e3304486877716c1330635b892f0d5624cc13a8007000a000c01281631222245417788f30ea6237c5b5890b002e1e0469185791d0611c25b0c007000a000c01281631222245413a82ef11e61adc497875311be2dac60788eb0c222d843a0872d08fa3ca2644c007000a000c481802502c6244448a827505de23cc35b892f05d622743a988df16d6303c475861111ca21045c38b610efe1a4435189370dba188c32a891d078e00f448681ff0e82076c3bb872d0d0e0c4c73f493384ea001c0028003004a058c488891505de23cc35b892f0ea6237c5b5893312223e02499c6ad120524460018007000a09d4644891117662e04499875311e524ce0018007000a1adc497865b113a194c00a8cc11e5d2446644893310c6000c00380051222243472689030e72058c5b086110ed21cb423e89231c4e3ad415e834d1b3224ac7b08f309d6b000c002800701e62444726890306fe0a24012816303ce0c3c7788f849c4f000c0038005122224345b080f31c9a240c39c87690c221cb423e89231ece03b403a84270e8e24ec77889370d661b743424d5d82d603b2499c6b7125e24cc47a88630006001c0028911121a03cc6448e4d12061ce41bf8289004a09d40118eb5002a3bc4479830f0ea6237c4738b8717063114713892b1aba3ba47944e2782c6079c45388630006001c0028911121a39344818f67113209d45b081851b320d3415e80d30e8e197407f8927123a0ff423e8e270bd13bc600380050006196c7b0889d1bfa24aa75acc890ca603cc1bf8289004a195c1874e4d80ae0154144837f1e7132260018007000a1adc4978163004a09d448382f505e223cc44e81c115ef2bdc3a94b498e721cb2488c6b7125e009413a8163000e001400180b31222241c17a82f111e622740e08c88922302cc35b892f04ea24440e08b490166393424c4e8b878e2d346144e4d8d6e24bc488837f004a0a2407981f3061e001c0018005078e3cba488c9111d16393446f4e8b800e00140018163004a0be47cd88f29c9b244405986b7125e001c0028003103e0f1c32e88da9c4f009c0118007000a000c2ae8563096e1ce44814dd98b8e13526aec007000a000c2ae85871f2d34be13181bf03f5348e2ec8007000a000c726856f0e82243268bc8e51a763292457c5f90aa9043607482bc80f31adc4978007000a000c3b7876712661a6c4814025800e00140018079004a19644798f9b11be2dac08682738caa24da086c6b715b624ba012c007000a000c4818331004901e60038005000609cc4798f29123a01e448f8275000e0014001827311e61d4c46f80251e6e001c00180050d6e24bc1e38b8702c62d841b482b701d222bc495810d12061f1c3b38f4b0f7122be0b183690d6e001c00280030b763b04455876f1eda240a03cc275000e0014001827311e61d4c46f8b6b004a058c68b835d1a46141c0038003000a058c5b082b7056a03a42638d2f000e001400187810aba25b403c88ae9a47000c0028007004e008c23e84b50e72240c6918f5e96d32da40b140798ef2000c00280071ece240c23f86b7125e009c011831d181e1e043bf88eb0aba1a442a884b708461c6c03c82551ad9345e0038005000609cc7ba48af804e008c23f8be30e3212da139c91d004a058c00380050006345c457890d184a3c947c8875d0cb635745bc816300ae000c07682b300e605941ce865304e535760b18b6100060ad415c836701d922be49586b7125e001400180071e9223241e3865b113a22bc45c8b51092a15bc6974d178d6e24bc0028003000e3d24464891d02c63ad43f188ad1c96247c1e380b3169a001c00180051e9223240b187e31c96247c35b892f1852) (ReplayFast.packedGroup 6 0x19c0358af9131a3ad467881170e921d1c4cc89a905ee0bb471c89911cb6333c4d04cf199e22c1275acb0501ea271414b89c1010e021415f8c31022e03644cc4af989ba1844304829f136a0a5c4e080f30a6a19744c8865505ce26f43a98af918c1344e1508093121533ce0bd85e296df08a41c246ff8dfe0e1214fc71b0e4e18246358b6f09660a7c749829713821d1c4d48b0501262c9a5b7c609053e3a4c14b8b6f13810a7e38d860918d61c9c25b89b5095e184414f48e182f20e1a07ac0f5034a0a5c60844e381f2069427484e311c12e4e34d862081eb0a5c4e08c05052e270407a8b930e4e13543a4899901ce2c12678c2971382036c6024b938c122e4a627cb6b1f052e4e3088b9297e71a8c4de4b93936a26e41f18c808d8f23dc60740f5852e2704600877b01ea014c30886090d8d03d614b89c1172603d44de8bf3189e33c44d884ff19e61f444ce86110c12195c4dc89b513221a6c1718d1196da1df2678c08b01121f3c6784c4f852e313c4e04bf3972603d44de8655134103d6393871b0116021407a84af134a2fcc68989a097e72fcc636c06900ce01ac2b78567136216d44d640f5852e270407a89a117e6313e602806900ce01ac2e285bb135a158c4d84bf3852e27042cb8d1111f21fec66d8747136216ec4d440f5852e270460284dd0b2e0a5c4e0871b00d2019c0358e790b8a16ec28b89a5135a26c44c6856f0c1226d4351877d11ea23e43c58b810ff63bfc3a980f50bc52f863518bf297272f842dd89b100ce01a403585c5135a158c1d583b70e4e1c6c31589b517260f6428484090966135c04988970c3226e434d8bf11b652f8664a8297852e31b2445c695111520fe2b3877c852f31ec41f89a90dfa186c14b86810e421c6c029861113721b0c6428be115de23dc6078c4e907f1bf430d82970d021c8438d80530a2a142c28889a1134a26c430889b90d862f843498aef0c5223dc41f8c0f1392313e62789c497c326e41f18be0852f1a04393871b052e269425783ab0c123ace32c83d88eaf2bbc47b8ada852f31ec30489b5052e1d5c75989a1078e187c57788f70c2226e475a89b10c5220fc4e487c1138a3ade2b787fc9d6b0a5c30489b50eae3acc4d083c70c3e2bbc47b87d70efe2712759c4910c123a365c9808b010a344e31d841297270eac1ee47578c1226d434987568cf704d42ac42978c121c6c32986810e420a5c4e2879b00a61844361462988da0f1c3808ecf0c3d0a5e14b89c90ca626f441f89b51d0a26c438d86810e4e1a8c30886130cb226e41ec89a1095e11b44d287011d9e358214bc29718f50e3e04580890d221a6c68942978c521c8414b86390f710a5e4e28e8513621c6c3b286810e4e014c028834d071e26741a5830106060a5c4c8898d096609a44d28e7d0ade21845b58d108c530cdc38d86810e421d943cd80530dfa18a4361867b0f720e3c4ce834d136a1a4474289b1057e1c9c034806700d6396c78c8991060e19b44c68e9317263a32749c3ab07b13a3625789a49d1714447424e838662271273fc9a90b763a32726c6951371392e043808500d2019c035811f02320bfc0528f1f1cb5392613f87771b461cb424188969c6f156418e868c9c67048408f809301e1389e3a08dcf818e12ca21fc76f087d372634986729b7f2b241ec4cd58eee33526dec333066a016a465c7f91195369e14282871209366e2728c189b170ca40a28dc89ac31a4c5fe4d5b88fa356a098c48d0b8e04c42aa4d5b8e66142c2574d3d8ede01dc12682530d1e1efc691c5c5084d33060a9805a86771db43cd833b0d791aae3558c5e99131d9c3e38ba517b62da42e78c2586da1eea5edc7c70ece2f3637c8b7386d61ee25b4c99900160024006890496c3007c00e862696ab1b2c5e64ae788fe3be45f14ae5813e368256fc98d0016003400488ac95bb060c2b885e292e31cac15a82b902e203b24aec14f0195250e3dd8da1057924ee20883d6926f099c40b400380063a4a499c0031d6d103e001840e925f000c7194679800619e2495c0031c6d0d1600183449247000c6e7406f800601ba48fc0031b7d24760018da680db000c0364035800600d2038c00300e100de00180369237000c6de4039800600e248ac00312b91636001858c8b17000c2c5491180063582487c0031b15242e0018d5a8d7b000c35e45858006161202dc00300b522de0018ae48d77000c35d488580062b9a433c08b010e22da149c3ad0bb20a4c033806b0e4a1cac1f985d1063615623eac3d9096d1ade11d86c28beb200c1c644f180062d521a3c89704eb000c56e416380060d1a02ac00300a901e62208eba80ab1b2c4ae40258f8a2fa2011c1bf03722b7a010c2f106ba366a00bc36916e5001e06a80fa800b02cc745400382c6001c0028003002e1374012891500420bbc17688f3115a13f4278890d124e1d047b14021804a245400b84dd02c6008c0108007000a000c7a48f9311e6247c27e84e3121e392449340278fc6392a012c01709ba058c01380230042001c0028003004a015447984f909fa13d427188db121e24ac49380e102320fb426c85f5082501560128017000e001400180551e5e13740b18007000a000c27d84e11e06243a02ac025002e058c003800500060bec45684fb1e5d009635b892f002e13740b18007000a000c4868f5f0aba))))) (q (q (q (ReplayFast.packedGroup 6 0xaf406980ff18823a2c12181dd107621641fe816106b50ff601289b100f624242f3843307fa20340e186229d17009472e89b09c1b25344e481db05d6349e1b982b499f30afc17382e505be26444ce899506d209dc6b54ce983b6304e32c89c1182600944d886591382314446f8b8718aa17ae07a894d139219544de808b010a192437689b918c217ac6224c5587da3012628c5030ea5312e16782d31783312c4c8457d8e9215f24a6cce90cb233e44d287330d0231544ce861b00a2349c4a68e851c1a1f6462889c518761d2c5e04e858e663b64259848107b12f06035806900ce396c30d86810e66253402889a91a7e356c05280cb076e03cc59b865b1322070470f82c31781314662a8c509a4f33e44d2850b1a4d38366f18b8f019525360088483129935f6399868100a234fc2858d5b1c362e3c1ec8d438022032a67cc025136233e44e28c3b0ade1df447a878b193600946a389b099f3315461b4cc9807a0b840c2826908da179c45388a917662ce469d82031c4218746384c69804a26c427a850309fe26944c68e0d1341315663482a3004a26c41bf879d00d2019c03587450e96270463589a9166e196c32c818513222684170850104fe332467c89950e6a350c4d28d7d18aa121445389ad0f1639fe2af8c9c9afb03d418b872c9a871cd401280f508fa142c6368b971a83194c3f54cf9804a26c4280803d038217744d2873308fa34fc28587ff014a209c0804cc9804a26c463482a3166e26a432c89a10a02196c4c8803d05c2061467c80d301fe209c6318b6b114e332462a8c2699f300f401289b100d2019c0358b77057a396c0ed81c10bba07fc4d2883d0e6611f428587fe99e307640d94c55804a26c44d48b37030a315265ec2d71979338623f89ac999300944d8872f0e66271464acf7f1349309e07a8c6d158a309c4e24c7b84ee3b1a636c76d1589315601289b100d2019c035848508fa26b44d2859d09ee157c2f14c3b8d4631ea613c025136201a4033806b0eee1de44dc89ad0ac623c2608c48d0916225a359c6b30f3515f632c89c08883029461d40f98a7219ca012c0251392110462a40259822350c2be89a50e8a270423e8c110fbe26f43998025138a03e464a80f50e9a2664562865b0eee26444dc8c098d2a3ab207ccc1101f21dcc3bb89c913721b3466489bc81f3304407c89b9181227043e587df184d3026604844118da3002604c57d181103e660880f90f9e2724664c7df19d103e664a837f182203e44e48d4118ab15f44d289a90a0e31b22ebc06b08fe120c2408427162e225a220cd41182103e63658c1101f215f44d2802501ea022c043806700d61e743f3851d0e6617fc62a85d708fe3a5c257872d012e25a42204c55810e03e404585ff0afa269407a847d0b6231543964c95982226743e987e31a4931563bb80f90afa269401280f500d61c7c62a8287095e225c4b4c3d312d130462be89a51d0a14742838c9481f315f44d2857b01f115de2bb83c3092915f660889c919d230444e4857d01e614a4742874d1a822cda63bc087010a0144090811f0126033a608c57d1822350463b493784c224da63bc9a90a2631b60458087135206942dd85fe982315f47428e7f0a523042433c4150d221a12301c3690f7515f62be898d004a2714045808700d2019c0358c771d0a33244e4874713821a04293860310ce268463689ad19c21e2c47a8f8299c313946704cc98e9615f2663c37d191706a41944c779a8215f262ec48b0e5930c624681350ef215523edc03d05c22efa2bec98d004a2714045808700d2019c03589a9034a15f44e085110bfe16c44d685670fb633125ffc78117563bfa3edc025138a3a2c3ef89bd0cb2268427d888c8afb26343ed89b50afa0b944ce8c010fa639fa582c6a3107d15f627e857d0ea6237c5b58c01004a27143e78adb13791f6e2be898d09fa26a424887db160a00944e287490e8a26644e485bb0f9e26f434a877306e635f44dc4b05804a271457ccb6d0efd1f6e4c682bf05be0b9c17282d3132a26444ce89990e7e07441c8827712f2242a2bece7f180111061428896870311042248700804b00943eb87c51a490a5e2128550804b00944e0829718010a7e1348cf907090a5e012829f138100960128e8509ba14742938529131a0cdc4d289a10d2201a4033806b1cb602cc3268c77136900960458087052e180c742806700d60e044e0872f0a221e6c0128c5c8703300414fc7471cfd081608b8649040a19ba14bc57d01f103d614b89c101ea271457c829f1d0a1f14600429f853e269430489b51d1a26841e38297138203d44e28c6b0e3626c427a8381137a1f6c3a988df170e187c3488c8b18011f6e57c8b0501ea271414b89c1186226643ed899d19920b9406c898c8fb70a5c4e089b1070226f407a89c51862266415f8089010e1f6c6634381852e270414f89a509ea18244da8e8d134233c430889b901ea27143498bfd08da22e45778b870ff6239446785e70ea60e043a28749057e26745ff89c887030e046384e8d95f2182414f8e8c99e32be403586110c2610a45828c6b052e270439387210116021c03480670b2e17fc2a889b1135a16644d484d501ce307257ccaf9052e270460280f5138a0a5c4e084bb0e8a27243e28e7e95f318243088db5053e26944da829713821c9c043808500d2) (ReplayFast.packedGroup 6 0xd6c4d2838f1cb62c4c3a988df11ca2e1c5c68d3b0e021b2c30f83b70bae110425b438f86b62694044898d010e021417f80c7195e04821adc94d13921d9c63582af0f361a446168025136213fc4a689c916261d4c46f8b8717f90abe01289b109fe07d44de846d011201ec0348067121201ac39c873b134a396c1e38c1b11be23945c38b4510f6101c5fe86a71646070400c88051c3212520fac94d13921b8c3b382af0f7107764a689c90d460e3c4de41d7804a26c4034806700d615bc2b18ce11349022e36f876f0fa2335a044c0f3004a26c404489a103ae07d44ca81dd1382197432a899105ce314446f8b8706b617ac4e28531137a03d432483a9011514c60ee89c1011231544d0408b9382009407a808b010a192420985310afa31822f5c025136207744e08089134219744c882e70caa26f462888df16d6075c4d2856f1a1d15f64a689c900d21cec198857d061a07c400781ab0342242a2bec1ed04ee367c1f4c489090e225a1d4c9bd129a272430d80f500d20edc1ee8be5188a004c1d489b903e21dbc6c7873b19c90d6e320863f0bd50a4e00983dc83eb0d6c4e08c53129a27240fa86ed06b6270414981d717d626921adc1d7134a02cc01289b10112268416f865d1322070459a8c5083eb02244d089b903ea19744c841f583ae269404489a107d222ec42b8be683af02244d08c6b129a272401289b100d2019c03581dd1382140c0fa89b903ae304c67c81ed03ce26441ad8e5b10760fa674a865513790d6e4a689c90c3603d43a0835b112e1dcc4be435b89020f3c46541d78112075c4d041f583ba270404489a100d2019c03581f50e82396c1ad83b703ae00944d885030112268460981e71836264446f81c1170e188a1adc1dd138207d404489a118aa1ce44e2808b010a195420989bd1b0e30320fac94d13921bb43b78089134231ac079806900a207d4008801309020f3c1f48da3096e3904065865d04ee07c20fac94d13921bb404489a1123e21a40eb41dd8112326a0ebc57d133102260ee81f5137a075c4e08089133a0d6c62948cb895e36d425b43e3878e15bc5f0435b804a26c4170803d04d20804420886518e502260eb89c103ea26f40ee894d1392347c4cc8c4b0cb6264401e83630cb626444a689c90f9a0224043806900ce01ac21f839d13720bf472d81c1174e3a520ebc1d7186e25344e481d70ece00944d881f5137a11b4280818505ca351447388e90ff6200c2f3859707c61a4c4dc86ed06b50f8e01289b103ea26f423681850a020b946a288e70ff6179c2cb88e91006239469d894d1392075c3b387010d960d6a0ebc025136207d44de875108da14044a689c900d2019c03589c50d46075c4ce87ed030a0b946a288e511ce34ec3fd87010bd2179c36585630b2e26b43b887b683af186c3a883f903ea19bc4a689c90112021402987491332079c1b482f1182e082c13b828103ad07d60fa8657132107d60fa894d1392194c4e087d1133a0b946a288e71706239442088df16d62d1401289b1030a1f0c4e286e30a02077401e8d2f01fe04040ff808f038226541f189a50e82232c47889b904f2247e2eb8d9e919700944d8807b121215cc2ba88598fee208c00d43e3804a26c42808f9483eb25344e4865313821b8c01289b10a0203d404580890e2e195c4c882e707c6192441d8c1d0112022c4a689c90dc6195c4c887170d2200940f686210c3e2ff40e083b7134a265413b81f508fa11fc2418481123e3d6241dcaef1651127e1b9843e87c700f41738691004a26c428081dd07c21d244cc83e31712100a1f1c691076e0f1c4d28747135211f41f9886919fe07d6635894d139207044ca8741095e367c1f141dd83ba26640fa8653093d07d60ee899903ea127a36dc8cb0db50d6e5bf87be83eb26f441d88d1004a26c467489a108da076c07a835b0c920f84280865b132200f42028877170e21640fa8293929a27243488c3b195227120fac94d13921dbc0ed80f50cb6264401289b1134211b4324861b00d61c2c45a81f5133a38bc3e689a51afa1edc39983f70526368a42cc025136226f42368501007a101443b8b8713721a4c38581f50c4120ee01289b119d2268423681db01ea0d6c32483e103ba2664625850116722e042028c51007a2f021adc94d139207744cc8c4b19d22684635802513621b2c37186ed137a26e423686930e0223445c0835b18a22f021fec9c50e5e2fa21adc025136211b428086bf16722e046b08e2118a226941db89c11ab631220eec025136233a44d085010c3631ac4a689c903ba270468f865b133a26440c282e1007a0d6c36586e30dda26f44dc846d04d21c2446886bf18c62ecc6b081010406269405283e31d090d6e67489a103ba270432d8991007a25344e48d1f133a00944d8850103b603d432483e10ca626f42368cc9080a165c59c8bd511a2271435188b483bb09fc4a689c919d2268467c80251362140461a81dd00d601a4033835b133a076c4a689c906d20ad41748e5b03822e1c1cc833111aa27145f9862086b733a44d081dd007a25344e48cf9004a26c428081db030a35144738b8301fe034c62641dd84fe26440ed894d139207744ce824386d22f7a0eec06b00d2019c4c88e0d1cb625344e48cf919d226841518025136214040ed81851a8a237c47388e9170e2e0c3fd880306e6)) (q (ReplayFast.packedGroup 6 0x944d880f500d2019c035829f13220b841648b3709be125c0528663054226840e7874b13921dcc3968c11135a194c2cc8ccb13791286250806b00d2019c72d8019136a138c4e0856d85ba13a6328899089c701ac03480671cb6025c4d28025136215bc274898d09c6383a274c06b00d2019c72d84e9133a0b5462944a1803226d42508d3489d30c1463b8c3f0a3226a2271c097134a00944d8856f1599129e04b89a5004a321a250c097134a00944d884f50ade344224fc053138209fc60e43fd81660b14146438f850e225a14fc0190cca26d20eec0190ca226d20e4c7730e59025e02989c1003226d439e809703ba09fc0e441dd88fa30120e4c9c101ea1cb43b98c00812f014c2534089835607c2042c0a517060402029c019198901463e68de2803301a4033806b0112263402881dd010a34a472d801911ea025c029401980a225344e480190f8227140ee877e810b01446298051129a272400c87c1138a1f244de8025136226942b78085119e2dac687408580a225344e480190f9a26743e489bd04d2077401289b118e2326a029ced513210066028865300d601a403380531cb600644e281dd00a21a04044898d137a02140e487331bde1d941c782bf014a3c7a0e4c019138a26f4028808500d601a403380531cb60774044898d004a26c44d28c770ade0c1c4c88785010f070463f408580a202244c6802513621374292852b134a32c44d04053803227140ee80510112263401289b11a522e544d284dd0a5615bc4d083c708821254329865b10ee233c44789bd13222bbc638846d1c5e07e4203401980a2194c028872f129a27243b381c901ea1cb40ee8089131a0094034806700d626f400c8e5b00a632b4250847f08fa378c3b285d1133a0afc18387bb13220d3478c405380d601a403389bd0032396c028894d13921d9c0ee8089131a025c4c881c100a60afc1828c7d133a218c468829e80a7014c4a689c90ece0144340872f0f36186c36181c901ea1cb4044898d010e02140338765022e146404f849f01e100660e480510e5e0774044898d004a26c403d8909060634a45ca8341134a1374295899d13420f1c23683fd054206d471788b9170e2d4443e88cf092a101c45a8c710ada15c400c8267100d0ff601289b100a202244c68b950a5626842368d29134a0f1c1a0899d09ba077405284990cb6223c102c9911a7622d20eec0510d0225344e48691040a07741fe42958e5e1e6a102c051129a27243e087c917e627120e4c1c9052a02244c6805103920c0c13e827f010e021403381170242146407841c98e3e1c940e480510d0225344e487c10f36186c02983110ca610fc36141c980a225344e489c5040a1f243e689bd133a1a8c0e44205938a0144044898d129a27240ee81c9133a0c1463c41c980d601a40338e5b04fe266416080971322070478e828a812f196c028c089131a25344e4861b01ea021c04280511382025c0e487c30e921d1c4cc89a901c2138c395886904ee0a0c71c83f316ca136c06787ad0409138e044898d13821d244cc874713520384634894d1392025c0e487c7133a1f0c4de806900ce01ac27182bf05da0bdc3a98e5b132223940e08269108207ec0ed8c4689c702244c689c10e9226643a389a901c225344e48373056d12862508cac871f021c0428067096615f408c41c9812e00940e486fd0fda0e6404b802503921bf43f689c1011226343a4874713323bcc4d4435b86561fb20e4c097138225344e489bd0fa2267427181c9057e0b8c166835b1321072627189bd138a270404b8089131a0e3c3a988df129a27240e4869b13721dbc38787130c3600944d885d70bd615742b781d709d226946df87410a4612ca2f5c089131a27041c78f9c8baf2d14044898d004a26c405280c7134a15bc24b44e9804a26c42ae856f03ae26940638741096d138e04b89bd129a27243e88d18855f088434341c9929a272404b87d1133a27043a48747133226a4634865709c5025e4e08097138a07241958089131a0e3c0ee899d055e138e4c882e315f10e3e01289b109ba13d427484e3134a26a406387411d0d0bfe2428b3c855f02244c682ff055e0b341adc99904ee02244c687471352079c07082b8855f02244c6835b055e1d4a1adc025136213fc1ad89a0855f077460341c9938a07744a689c900d2019c0358e5b1626301c0fa8991011226343a9874709ba1d244d481c91c9507d676a8ee4812f270415789a1066e025c4c8838f134a01ac03480671cb607d44de8025136225344e48b1309ea1d4c46f8b871d2a26e43a4849f13310e3e035806900ce0cdc72d8097132207044a689c9004a26c43b38c6b0e721e6c3488c7d071e1d2447a84e9133226a423e8c26812f02244c6809705ee30722bec48308fa03c2220cb450929025e19b81f50882307404b894d13921d9c30d8c6b01ea014c39c879b0d860dcc13f8e4903c20ad204bc089131a014463b80cf0212025c298c1e705711106044898d010e021460f812086b70bfc01289b1010e137427a88e3018e2692157c025136227040fa89bd129a27243b38c6b08da13fc157879b0d220d6c4c8838f132a0d044ce82e3116a0ea65a08752871f25344e48b13038232421adc94d13921d9c30d8c6b13820abc02981f50f361b0c3488025136213fc4de846d01122634034806700d6) (q (ReplayFast.packedGroup 6 0x396a59bc7550e320e3e1c787ba966b0fb46ce4b3389be327a595c2c105aa27aa594c0590b2925e600c87bb12f21eda589c453075a109a57cc3c709e634da4e4c019001224ca4e2cd8314ca159c54149c1937211e62258478937b2f944dcc55b0aa2051c2ca49b589ee3c4a4d8c14b0331163e05982d70b1d26a600c871f0e36087c48849a5829e0d2a4d0c17304a926761bc899493331bcc3db49958dea1ee24c8c01900160034004890292fb1f2c38c897d1b11263634886851ac925f600c871d0e3214442dd84d50f6e36744bcc1711611095612a81ae92d303a426a41af803206ba4a6c69b0d4629e436f8a7a928b00642e78dd1001600245b48037006a0af248fcd830ef9177616d85dc92131a4c769486985c621a2410c50310411a7e34f8ee691c70a0c4bc48cb89f639ba459c2d51e31225e3518d768047007401148698a062e6a0c3c07f030d20a61d5896890430b945cd45a189ce168224ec2d50939201e2798e1687cb139c1f248058eea3d1a3cac7771a7101e604180788f1b18546e146c38e8225f2340c7731aa919e630c8cd48c631dd46c8462d8dda39022f5c60d1be5175e3168e928b27026c75f45718c223af21c7c74f06e60e3c37b86f906ee2da21c7c7350e9e0dcc502873314461cc4515871b071e0ddc220836b143e196c32c89eb14420b54667438f8e661d3c3988a2b071e1c643298a2f0ae215f63aa87b68ae31d3c51185bf0b9228a46c184df0cb2138e4468a20894f00640058009001a241a1c7c74f0e8e0e3c25384e306e60064397873514361ccc537873115461c7c15b82b51ad607bc0f68a010ae21bdc37686e30cf22aac55880dd0d262fac4f245718e321d543dc44e38e8e1d3c1c7837309c513a6376868689c71d1c3a7838f094e2ad4271873b14321c7c15a83171cda13a22b6c09b1ab9138e00c871f0e322f6c1b487c711560adc15a87b902e607b437b8678894f1d1c3a7838f0eb62ad439b87390e762a845368a1909c6129c52d44e3857e138c1b984e98e8e1cdc39d8a190f1a2a840e087190f7210fc3718aa9155e33ec74a44e38e8e19744ff44a7857e1d1c25d83c7199e3b8c10289e288830064004800d001624521c7ca330e5e28c218bc1e713fd081617d82f713e61d1c4ff41dd80322e7a0d7c00b0cf106965e38752804b2ae43a58a7e803300644da80251a6503d62b78440816f1dac2c940978e7e003c0e7890a80f70b04145406b8ac63412012c0b70049019e142872c804b00644da8d35004a3002029c8291f0500961c7802513721dbc03383f9003226d407a806b0dda0c5c342868707ae109c39e847f035e367a012c9bd071e025c4e284a71382081434b8699004a26c427f805308da00944d8899d128a01ec48481a511ca23a469d880303ba26441348ed705c60e3436886cf02fa30f2253c767003226d434087c10345081601289b109fe26f4029899d08da00644da81a50ca20814472438f80ce006431889b4812f1a5404b41af835e0e3a18bc7771591014e0298316894311f4396449f8b3a158c2ef43179d06270404b8d25062e26f43e88794862f025c34880670d2a0c5c4dc43e98632367a18bc76f01ea01ac3a48747133226a41b486ed0f7e1a145648d22853f00f4170820280cf00644da8d3500ce301212ec27f1a4d075e13b80e105da0ae20e8cb2b03fd019e03389bd016f00645fd4069801e032a033c019136a34d400c89b5004a26c4034806700d613fc05b8b810ea607442b68e5a83a300944d884ff034a26743a987450e9227244cc8cf911662eba0d2c753003226d416c82e303a2265205bc0b71801068e39b879a816f02dc14f8691003226d407a81a50e6e18dc0eb872b090a0fa465b81a30e922fe419441d7803226d439b80f50e9231b44cc41a5804a26c423684ff016e09744ce88a70ea21bf425d81a5003226d44e287ed0d2a26e418b8cdb0bce15bc0eb8185134a263439e8e04862f165c3f2429f8e8a27243b3876f1c9a271212ec0b70662271434a89b904ba1dbc600425d816e1a4419889c50d2a26e447a8025136200644da825d0e7a325212ec019136a03d431b874513921bb434381a307d20c646a541278ece2cca05bc8d1004a26c423680970e1627141988019136a267413484e8812f00944d88097134a15bc05b8bc3004a26c400c89b50e62270427a806b00d2019c39f8e5b1702306a05bc4a10656025c4d280251362138c25388f5170202dc4e084f50ea502de25388fb100623e43fd88ef103a23d4631878b09c600944d8899d09420a2424f8097134a15bc00c89b501ea01a4033806b04ba073c2b8829f1352137c24b83170e5a30444d6859915ba178c29e818502fa024405b8821024d0c5e3b98c84853f266414f8991133a00644da8025136203d425d83e90cc62cdc39689a109ee061401e80ff01a60c5c5bb4571803226d42508097004a26c44d2856f093e138c25388f50f1623e43fd88fb100609740e780f50e9e26a41f4872d0ee6310a12ec29f132226744d280251362251403d89090ae20a84181898d09ee06146398497092a17a42f1838704ba098c0588431101601e22b8c9a5003226d401289b1014a125c27986631341138e01289b10942127c04b89a50ade1e144ce8019136a138c4e082e303a326440e88c6489c723e43fd88f50f160afc4ce8019136a) (ReplayFast.packedGroup 6 0x305c174834113e633e453f82e7139216fc2e4896114ea29cc2b18f9c9a2b298447a84fd1a9d34466748cd29a0b1c84324451f8a3e30042594cff8e7e073c1504cf983de0de415a4ce98dee1be44e44ce582a612da670c64f08e6117c5f2841283af319424384da834b0bb413b87450e8e1d446728a811bfe075c07081ef03ce07b41b881dd125624bc6708a8f16ca29c467488ed0c26121c26b84db09ba144c6e08a9b076e157c0d24ce983ae0bb413b8dff06e207bc497835d03ce038424480bb1c72135c26d80a3008e144c0958eec99cb0bb413b83730ee6097415b80dd01b207bc0f681af006a1bdc3098cd318ea17242df845506660cac19a8337026e1fb41948da50445338615f8a81140637fc171835d1495335651485071acd334e1b98f56998b0bcc5bc433f86da1ee219ec33f067a304a660cd3f029e304a657ccaf0aa932de5f18caf825a304a656c50b185d32a63b387c51b110b3616989d1059a273a169c2e505a6287a64fc6071d9617f2599c55f078e37dc5994c9b8e5e345264ac2691cf9324610e800a929b1924213c64f07ed0b1e37c87b883c311f44a68a770c9611f40f088df16d609d453f8f6b0e4611fc241847d0902249c0f088df16d629ec163827514fe1c9c2138d8514f1109e1108426865f0cbc1968c12858f11f41634c87882e205a4a6c47d129a0b1a642c7230e4e1a1c4428c7f84761b2263cc3390b19109e34386790de6109a4a6c47d129a09d453f494d98f2078446f8b6b08fa120c240892708fe253456d8a7a929b31fc4a6877e98ff29cc3918727181e29e43438b170d22109c22a8d7f1eb21f3c53a4c7983c2237c5b5847d09061204493822114f231e46078a7e98f311f43a28a8109061204493822114f206a410a820d03c2237c45f8b870e561c8c38e858d067629ec58a86cb1ace0dcc63f8c7913e50cee3e1833a98ff0dcc12e87bf057a0bdc6d04c798d9631d43e18a7b1d2a0cdc5064c4b981e1a6c3414943866e29fa163c745150107860f0875108fa120c240892708fe1cac39187530e8a359c5408373180607b44a189711392037416349718e461c9c37b87bf08b219224a1c3730436362c5f442c786e625844a18da101da1f143e787bf02d629fc53d86cb1bae0ca434a820d0d061dfa0f0c47d03c228941638c791419078615f847d09061204493872b12e2283416e82d913e628ec0f08ef692e30afc23e84830902249c3958c7f05720ad44b8835d018e28ec62582e313e531fe0f0832b13e60b8c51d4c79859a31de1958a3a98d70ce46094c69857e0a8416840198032330219dc0190675000e00c800292670064499440f8032103a497c019125d24ae00c892a868b00641a249238032248a005c0190015002600c8008801b00640064c65803237422c6c0190b19318600c8d588b1700642c5491180322442487c019121d315600c8cd28d7b006435e458580321612237c01908dd010e00c80429613006458448b7803222da35dc0190d75221600c888498a7314c551872f1541314e39b87311569016e00c858300b5313623e850d0969312e3a0872b0902120c15081c70069011600c820b0cba0112624c329028a04da621c6150c2623ca620c019001a394a61fc7750d0930f600c85c90b9634aa61dc5970f7530de3dc8255057930d623b8604985b00646de4c278ade23c260fc6130c2a227260ec0190d761a1a60dc4d309b6145c0754c138032016a13ac01904e9304600c800d1ca9303634a87fd1ae61c02436c09301d50f361e6886d0bcd301667d8622869314441a44c018032162402d4bfb8506003c59282ef012625420b1c01902c52fe607382bc97e700440764be98df21efa5d3c38f14322e9c38f87190e361d243a38745140a283450e81e7057a3b140748e5b0df23d3a5e1c14903292f0610c8686974f0e3c50c8ba70e8a28725d3c373071e28643a48a04973f1ba43db4b3d87c218b2278c01909e115f60b880a2871f1cd41c7857c88eb112c23a4b3782d605c4194497d89c22232293c7590eaa17f21c7c6fd0a4e1cd41c78a150e5e286c3998a0b0eaa25f42ae856f0ace2e7c5088a0f08461d6432c8b3588ee17f24bec7350e5e286c3988a130e66282c32c897d14112b661bb87ba84e31c7c0b98175056d08b611682708a4f149c39a872f14361ccc5058731142619643298a09142e25f61e38be08d8f1444269438f8e6a0e3c2bec653142d149e39a872f14361ccc505856f0d8d0e3e59e87350e322b64293897d0f960e3c50645278afa1b2c398873514261cbc50d87331416149c50483c71ac222c45f088bd173e105458745278e6a287456c8527166a378256cc7310e6a284c3978a1b0e66282c38e8a1107c6282459b8a1d0e962b645064b378e6a1cbc50d8a110e62284c3998a0b07c628245d38b3714192e9e28a8b348afb15f459ec7310e6a284c3978a1b0e66282c32c8a09078e0f8c5f086c79422159c59e8a0f0b6228322bec7350e321b1c2be8a1c8d8f1cd43978a1b0e66282c3988a130d9a1b1c5878415173e23c447b8aef1ac219645044b9f8e6a1cbc50d873314161c7438c855d0ace154450746c78e6a1cbc50d87311426230c3634b9b96d6303a59ec7350e322cf43a58a1d0f9616fc2e087b906ea396a5c4c4151b1d2cf639a8b3d0e9628725bfcd650efd2cf622e85c10df2)))) (q (q (ReplayFast.packedGroup 6 0x239c474887b1706200c2018405086234445388535078e1764552884f01ae018c3d980a5064a028a06bc17f1c79018e1c2826904c620240278825110e035c03184709a23141c72e8a9a8e1f03341a6874509261d1c54081a513ce353c6a98a4b05ca1c3c4768613090e136c26981710566191426e86491566095c0e28d1113922ab43a98aa51947115c46f83b5170e1c461db8c448e1f1d140d2849313ce354c52582e5019a0d343a38a8103da18543248d5516a6136c26c8a0308fa13743a988e910061c3c3258e0115651c3e3a289e705ca13743a988df168a29c412b834d0e8e2a043a88aa51a2e2acc38786550dca1c4452f853500160f1c0b38ca30929345e50182e50ea21bf468c8d170cdd35563a284930c2a07b432486cb034a279c6a98a4b05ca03341a68747150209dc0b882ab0c8a07145598aad1a222a9469c8693119e237c6528d451406197452f4d118ca2193c5018d1114bd354e1ae80cc9a9f039c24484da9a7322fc5c381ed0c2a0ae432486cb038a2ab43498b150c4208345714d178a1e2a6a63bc36718ed2d6e0f08b5a98ef077413b82e906ca272415c4837801634ba322c0e705661e1c0cec8690c9103363a284930e8e2a040d289e704ee34cc50182e7019a191441b80d301d2039c434819d109e1cb426987410e7613745388ab9165a076c0f781ed139223b41cf84dd09261d1455281a513ce0b9c4c389c70e8e2a043a988df16d62efc52f850f1536309c2b78aad0efa1954377842113192efe173875311be2e1c3d981d10d5602c40548022965b2ae46998a0304ee0ad432482e90d961e1c0e28a4b1566359468b8752833b039c43480e901a634cc50182e704ee0a2423e848714e223b427e81ed056a192417486cb0f0e07145258ab3155a09a43a988e51a763b5c3818435033920de60184db0fcf122424388ec8c8b34cc50182e704ee0f841f983ed14be141401e8837057a300c32288ed09121b0c4278a710fce2a9241bcd3314060fb452f803d0a0a0f84173827701ce133c434884f0e5a2a943a08a710fcf0f1c5968d44819b1d140d2849313ce34cc50182e70e8e2a0413b87210e321c8c41b80cd0fce0fd41f983ed0c8e297c15e8bf9056a00f46a28787139223b417488e5156637145258841036a2efa3f3c6cb13ce34cc50182e70512136c26980d301ce1e1c26e8ab30ea6239469d87e705d2292c1348ed70e0610d40e28aad0d2606745528a710c9e141c52f894388da2a6a0e2c6f10dde27220cec26905ce1d4c4728841138e250434c8693154a193c52f803d0f660a7c10080b1033a07123f3c9e71a66280c173878715661d4c46f8b8704ee0ad40ed825503da01c43778457155a0ed41db8c45154a0f442f58a5f1a2606d40e847878dca1b9c4e440cd8e8a124c0d289e70e8e2a043908d33140609dc06682bd056a192406982e907c213241f68a5f007a141452587230e320b9c3a887530f66239447380a510f62e0c202840301fe11841db8177030a12d454d8a710bfe18141e387870fce192c55240cd93ce20dc39187191a66280c13b81db1a4a0ab40f781ed01ce24bc26984dd019a2544150864f036a074452f40cd89ba034c50189e7014a1ecc52f85090c9e033468948378e4609dc07482bd0c86136a249c27709260dec4a180e9057a173c3b98a730f7d07160e28837101929ce2e780e906f601cc601864703ae136c244806c92871d1c4a1874714e631da69bc6e30fa21ef2539c74709260dec69989f3034a275c3a88d3719a6165c2e085cb12c229d4539806b830a01aa69bc7470d961b8c6eb8c0914f534d67a188fa9a6709dc1758d6a89270dcc2494d2f87e60fd400480389a5707b430a800b0dee3652694c00d0012002c4934d23888218ec39384da8beb1edc7ac872109b60fd4220449384ee124c15e85f503de06bc37b85bf19a517d613b8493056e0bac15f82bd175e06943a38d230b2e1d440f781af0dee17342e489d7147627cc4b08a7514e6061469587b91a521f0c53d82690ea617d44744d2994ea34a451d4d2b8ece34a653f8d278ac62082691c27709260af45d78d229a4b07bc49784da9a471d4419b87730f761efc3f686e904a9347e3b88d789a33140c6a98c949a2b100c72884069a230b946a288e90fab200c70044938926039c67487d510d234163248b8589a2334a434c6150c2600d23eac49301ce0acc0f789330ee63b120eac90b019b033402c81d48f670b9c01e8753170a03f20e8c2e7007a0742249cd110b2e0694076809f01260044007874719d2275c13b8d191476124c1bc82ab05661ecc4e4884f0b7e11642e48a750c9229cc410871b0aba157c4a88a610cba1f52249c1a50e8e275c68c8a3b05ca34442cb80ed013e026c049801119d2034c13b8d1f05d60ab44f9849314fe21a453a8d050ee61ee442785f10f9e17b453b8a7b17c21a8c1db877d09623452682c5b514e616fc2ae856714c21d04259851b0be20fdc68287b890d3165c410855d0ac615bc5398a610ee217242ac8741096e367c67a449393ae0b9413b87510e761d9c6cf87b9109e29e43e187c514ee29ec4b08a7510d231440c2855d11be239c5c38b83188a03ec1db8493096e298268fc597013e09dc67c8d6b139216fc2e48a7514e620842b1855f14fe29843b3884f12a9346668881a50e8e275c13b875106d2) (q (ReplayFast.packedGroup 6 0x34ec43d87090cea10bc1d08229085b21cc406403f8e8a280c50e82df1566271c4a081b50c460fe43278aa503b23a543498225116222ec5778b87117a215c47288cf1b920a3c6288701087a02bc216803e8c47280c559875114be19bc28287b31a8a1cf40e68635014a237c25b8b6b0aba16343fe8ab88bdf01143a28a1d0e8e2a04254847113ce0b7c55983e107ea0fcc1f688ed14be07b430a85050ea6237c4728b6b10f617bc5ef82bd1406034c264803d0f66100c05283b7096a12c439e87390aba2a946878ab88bdf0d9c1b28b09088111c60708b6505e611c2254c745156629c4254827f0799140e55288df078e207a1e6c0450e8a28743a38a810a060384074886913ce13f41e68a0303ce305c32e836514be24cc32883f5154a077c32445038e8a0aa450183cd198a279a1e6c0450e8a287416e83cc89531d140228a1d0e8e2a0407382830552280c16e84a913ce0f3627e83cc8953039c6624493982a1d4a238c3f31c762f2c476443387e619221e6c75311be2e3473942e9850607bc1b28bf885cb053c06742a985e214c2131c14f01a1092e15c82b501d20d9432283f51391077e1e380e101d207144f38aad01662d346b041a595d614242278d70816f1a4c5f54085876e0f4c55281c1175207fa022c7450e8e069424989e71502011413180b7010a05d40bfc36f1a5d02162688b5314060b9c1f68a5f007a14141f987e7098a246c13b82bd16be07bc0018a4b125e2a6c0c2816f1a8a028c04288e6816f1d1424987471502098c3f380450b2e06944f382770512092c6998a03016e23b40738bf909ae2d7c0ed81ef000613745258a9b030a0b945938a7102fe00240b785c701462a3c052855f17a2125a0bfc5970b862a3c2af8820816f124c3a287471502098c3f3824b1a66280c0228987138e06944f382770e920e7c30982a901a605cc05b8a5f0a0a05fc4e4845508ba370432481db055a077c55282e912a21d0439d8a71177e2ae2174c9e70a0a02943d941df8e7e17ac31a8d1282ff34cc501803d0a0a034c17389c7128209dc11e81ef056a192417486cb0f0e07145258ab3155a09a46a288e511ce34ec4208b831cd21c0c0ef80ff0d3220e40bf8808816f011415481730e8a124c30987471502098c3f3824b1a66280c13b80b70b7200340f782b50c920ba43658787038a193c5258ab3155a2a943498ca511a2233c35f88bf188a3724192c3b7082a0ed205bc0450e8e1d142498a810552131c0b98613034a279c13187e7049634cc50182e7008609dc54d850305d600342e981ef0c9e2cb439d80b685d7140c3a286130e8e2a0422785c31b8235c454783b714e2157c5e38c5085531d1424987471502098c3f3824b1a66280c02281a504ee0a2415e84d716be07bc525800305510b964f38a9b030a13741738a5f007a35140e888e711d22e0c401810101fe30e417242a993ce2a6c0c284dd03b60b9c2cb864110421d4c47288e710822e0c1548a5f007a0744100810101fe089c172c08f05d50aa63098b27082229c46e0855f0882171c547424b8e8a06942498747150201140ba824b03ba0acc0f7892b151e079c154826304ee135c3a289e70e8e2a042dc8a9b0a06280c173843b03b6165c3a8863d05ca1d4c46f88e511ce2d14417884110f61fec1928b27082229c46e0855f11da125c567853c864b2acc54d8a03130e271c4a089e714be19bc29a803d08da380c30d84910402097c1e642e58c96195429a874112aa254447684a91b81092e3a28493008a098c14e8175069a165c3a38a81034a279c13b82890c921c9c309860911da2a9404680e716a6135c15c8a03057e0ba45258d171566195452f8d45007a237c47288e9170e2104401818d05d616e4172824b00110bae52f89e71a8a239c3fd8b8309ba271c4a08751153614d40c2882109220404219814110b10b9628385f10bde29c438b869117f90a760ba845d04ae0a6e004800d11d9098e022874509261d1c54081ed0c2a098c5a98d3309a2018c32442638e8a124c30a81ed008a1d1c54081a513ce09dc3a88a0304c6297c282803d05ca0f841fa84c509a2132c15e82b902ea002c12781b3036a073c14e829b154a0bac45c887d08060edc1e38eda85d7188c59183b71db50b9630a81ed04ee192422e8063180605cc4e487871b8a073c33742638e8a124c3a38a810c2a07b4022827707da192432786550d9611745528ab300c6300c15a8173139207141748dc5155a292c0da80cd8d263b44310406388ba05d412b800a808b124c3a2874715021c3c1f68a5f034a279c06683f500c60114501803d03da066c63b8a4b05ca14141f0834d04ee1d4c46f88e5170e21ec1318403080a034c23082b906e20edc3a286150e8e2a041f68a5f07ea1d44584800b0496093c0d981b5039e0a740e5829b154a19bc1e3862114e21a440f08b5b096e1c5c2c687e8808b07b41758b53038e05c44e4824b0089098e17285050ea623a440188e71706239443d8841130e271c4a08a81051200f43d98403080a03fc05283b7086205fc0c28a9b031a20243fb882304c602a453881e10e82141c25a42638fde0ee400d418d831a098c10140638e8a069424989e7019a1d1c540870f07ea31dc52582e507da297c28283f307c20d344e3894104ee1d243a888ed011a039c2448b5309aa280c01e875311ca) (ReplayFast.packedGroup 6 0x11f45388045143a03cc059804314be021432885030ea502163a880f30e8e1d14540803f00061f9c0f6872b057a011415c835d061d010e3a38745150200fc00187e703da1cac15c847d14e2122402287510cba195418783cd156500fe3a287471502000c3f381ed08fa29c43938045143a038407484cf13ce192414781c515662ab401f8a5f0cba193c50180b7154900fe3a28747150203a400187e703da133c1478ab30e4e011450e847d14e203844f380b309fa192406981df154a19443d98a02800701143a28a1d0e8e2a0401f8a4b05b2067400180e101d2039c4f3886902fe076c0f781e703da24bc0d78a03008623b426985c30b7237042cb8a8f15362084175855f14be29c401e808482ff000c3a287471502039c43480e1033a00fc022875102fe297c1f6865d09a6192418781b7040f09fc15a417f80061d143a38a8101ce03844f380e9033a011401f87510a0a05fc10383f507e6272471d88ed056a0c3c31f820904360962103c7450e8e2a040228a1d007e292c0ce800302fe0b643a988df170e22fc13f87450e8e2a0400180e901ce21a4324878715660674269845d1392071455686cb01c200fc0228751056a0c3c3288207154a37146228dc9064a23b20bfc0e710d203a40bf84d3036e19220bfc3f507e6074447640038e8e1d14540819d09aa135c1f98e3b00060af40ba83f502fe07461b7800a80071d143a38a81033a135c1f68a5f07e638ec26a8045143a00fc52582d903de07b4497800311da05bc54d80a309fe1d4c0528c14833b01143a2803f0e8e2a043a8819d07e613242628e3b049607440f781ed125e23b40d282b7061e04bc66c41d187e638ec26284c903a1092e3a28747150206741f98e3b098a13240f381d1857a06961fa8c6106de0dc4691419d89ba01143a28a1d007e292c16c87471502067406980e101d2039c26389e710d2069450181e70cba19443248a5f154a195c36581c50ea62acc55688e503be1a4c69d8a710e02141c4a141a589ba0b643a387451502069452f803d0ea61ecc47380b3170629c407f8507030a2a6a0d2c4dd05b21d143a38a8115d6143c5388a9b0b1e2e0c4738752833b13740228745143a00fc52582d90e8e2a040ce8aa5034a297c28b8b2713ce29c432e8a0318ce2f9a0d2c27f0e8a13740ce8aa5034a280c3a38a8109b6195c55981e7008a287401f8a4b05b21d4c474880311be2e1c15c82bd05ee0d344f381b71c822ab46b08a710a0e366454d41b780c60a720d2c0450e8a287401f8a4b05b21d4c46f8b870e8e2a043a881f3038206dc59181db14e209fc5b2830f057106763a387451502136c2cb84dd008a287401f8a4b05b2261c4e389410c361944501819d1c722d942898a5f14e22a6c3a988df11ca239c5c68d3b0ff6127471188071012204446281a50c962aca0d2c80704d211b466d8c711dae179c2b786af0d9e1b440be8814833b1d1432886090e8e2a0426d84dd008a287401f8a4b05b21d443258ab30ea62394420819d0c9e297a0cec9e71496280c1878269007a08040ed82b90c920aec140829c807f1d140ce81e71406076c01f81a50e8e2a0432a864b14be2a940db84dd0a0a135c07089e6836f01143a28a1d03820b743a38a810ea6074446f89e7170e03845b28b2314e1067601f81a5008a1d1450e87471502067439482810c92195c32586e50dce1b745018aa505362ab416e80e909ae13743a988df09e22dac6078ab8833b06943a28747150206dc147824b05360d9437382e9033a0af2125c745034a1d1c54081b7051e092c17989e705e2280c15f8045143a1b9432a864914be192c3098d45154a01c446f81c117f2353c5c38393072e113c6868620851f185432486e50dce002a0dbc0e906ce0af20d2c745008a28743a38a8107e60fb471d8a5f014e305c50182dd0c86092c17989e71a8a192c46f8aa5171a33f2053c3f506ce0d9441b403f8e8a1d1c54084a9007e003c073828305d20aa40538d2f06ce190c15e40a7808a1d1450e8a0305ba2acc3a38a8101ce2c9c52f8283001e12444e389410ea2353c5b284d70b2e279c26e85071a8a00f454d88df11ca239c2368b8d10f61fec20385e70bbe0edc0c0855d086e029c0e8828f03b602945fc84b7053a1c6c39e8964807f09fc0228745143a1d1c54084a908e2279c16f84911566271c4a085ef007e2c9c26b84db0552297c26e85070b2e280c6a2803d1536237c47288e708da2e3443d87fb1c42179c2ef8181086e0a2c053c1bd038221ba01fc5ef008a1d1450e8747150212a423889e705be2acc4c389c71282034c074803f11da0e7c21781db03de079c0d78a03008610ec0d28a5f0a0a1ecc6a2803d03a202bc05388e5036e06f43f787f310f62024438846907ce1012217c86901d2034c23889e7156619240e2842f0086152c5758509079e06946b883b508f216c4215454b94061d4452f866f0a0a1ecc39e83d30bd6029439684b70a96115c215442f81d221a432481c5155a305c32e865106ca297c55289331946351201fc7450e8e2a0407485ef008a2874254847113ce0b7c55981ed007e0bc432e865114be2a946a28d3911bd00fe3a288690c92071455686cb01a6287416f8ab3138e25043a38a81140600fc6e281b31266083421d845d09a62bac26e850714be1d4c54d87b311be239423680af117e))) (q (ReplayFast.packedGroup 6 0xc2cb83ef14fe0f343a988df170e338c53b832511a2229c07b8a75021a07841a1410d83461d1c0228a0d002e27cc53d82dd0006165c1f78a7f079a1d4c46f8b8719c629dc19288d1114e03dc53a810d068729843278a4f08da332c45a855f14761f1c1a1410d8e8e005c0d189f3008a283416e800304e60fbc53f83cd0ea6237c5c382f1021a188453b860904fe0672086c73913e628340da81c114ee18240ce828305020d1c1e98dc10c6e04343c887b887df0c9477243cd8e8e01140d18a0d002e27cc07b84ed0c9e29dc0e082dd19f61882192c0f70e8e005c0d189f3008a283416e86bf17021d4c276864f19c629da07bc2f10e8e005c0d189f314f6000c1398045141a0b744b389a70bb20c9466985bf1a5208f40f783790f721f143e98a7f147609a41c9877f1d5a3c7c47a88f711f62e0469d88030ea622d41c2838d088604f407b81591cbd0e4e34886950d4629e453b86110c5a1a141d68426864b0dec2e087be85e31d1c00b81a313e629ec13980030d961bdc37c8dd71a520dec17887bb064a1f143e98a7f181228ea192c1a30e8e29ec17880030df21bdc69481551bae1b2c00b89f3008a283416e8967134e248453a8325115629fc34a83930ea625d413f8bd68727237c4728b6b1a76358c3548e24864b000c3a381a314f6375c365801713e6011450682dd14760bac179864f14ed0bce74a86931da10bc6001874703461be437b8d2906f61bb4139817318060ba2175ca75149e13b4236875316823b5a174c16f04fe0aa6194823104450a7633a820d04fe0ca2139c7730005068e0018749008a005c3b981a2849728040efc9e5156236bc54c41a383be173c2e681a30f621eb410289450e521102102c5cf0b9a08140f7824b0e520a041048648849707bc15e80b709a21e32102c283001207bc5fc41a383be17342e781a301ce0a0c0048379186d068e61581df0b8a17342e785bb0b2e1b2c37c86e30dda1ed463289451a56396c60880151d921cac47582dd123613743a988df11ca239c5c38d3b0ff63a5444f864f11b6336c236855d12da1c044c886910345077e10281df192d08160078d4f040a0de41bd8d2e840b353c14187bf0c8e2fe20efc1df0f7e2fa40db8c030412136c0eb872b006e0af20efc37906f61ebc6958d2f03be01c430982a9056619220efc9331a45055e2af8e0e82730b743a988df11ce2e3441787fb093a14f42f185df0272055c235417f8ece1bac139410d86f20dec00640cb896a2604065401784fe005a079c4b7021212ba071c5bf1e89005e0bf8003021a005c3a381e7048628ec53081df0e361c843088a7901e6184c493860914ee0dcc00180e305b21d1c0f08751057a03640498ce913ae1efc3dc8597040a29fc3e287c312c229d453d87531042237c2ae8b870e2212da102c2d9181e1a6c47a86bf17021d1c0f087530c3e137467741df800604340bf80170e8e29840f0819d14fe195c53d81f3053a35ac10289d705b2194432e8a771aa2293a079c00303ce311c00183730006043400b874714c2078430a819d14fe079c32b8a7b03be1944316864914ee29e436580f283bf003c001810d002e07cc6b5820501da01d4009865d07ed06763b38b4881e71a4c56d8c4b11ea08345718c7c802f079c00b803f01e6185469583790df2341460140f383ce03cc00bc1e70e520a0c14082090c921be414082830e561ca40f386490dee06dc00b82ff03ae136c26b8907113201b448685970b76143456f83471d92349c4c8417f83ce000c0228747141a05fc3948283050223241f986490df206dc0eb417f808a000c3a38a0d021a282c0f08ba703ce072401f86150c2602dc46483791a5e05fa086c003008a1d1c3a884910496283432e81e703be067430a810d016d06763a8800309221d1c022824b141a077c17482bf03ce00fc32e8a0909f22e9c32b8a17033a1d4c69588df06f21be45c38c030c9219442678a131b3e358450a42e983ce00fc32e85311ad633e40db810d1a5634bc32441df808a092c3a480030e8e283432e8283050223241f981de8497000c12582bf03ce09720bfcd4f0b9e05fa154c00d07de075a125c65d0495038e1bd80e3057904361bd83791a5634bc0bf87290219092e1258747149e09fc27c81e703e60a7415a820513ae02cc249429d86e6000a147c37b01ba0aea125c003033a079c140803f1a560de430a86f90c922e1415e419d80061d240ce828303be08261f9803883bf0a0c395872903ce194431686490cae1b2c37b86f9036e075c26d894700da227c47580150b761a4c3148ec8836f03a4674419d83ce12440018751007e02dc1bc8d2f0ca218b40bf810d0c92195c37b8ce90f6a003426c88db113e23ac00a84dd107635820bfcd4f0b9a0022086c6130e4e079c01f80b706f234bc434891b0572136c17b85bb0a6903ce1b980b7807e0af45fc8ce9010b21a42198034808713f427c89d2807f0dec08640038e8a1d1c54080030e561f9c0f6803f057a010c26581a480871d143a38a8100061f9c0f6872b007e0ae415f82bd03361214547847d14e21c9c4c389c7008a28744a08649036e136426e804313ce145c17982f70a26297c5258a031536157c3a988df168a2e3424a80ad093a388c1e18daa80871d1c3a28a81007e000c3f381ed0e560af43938649036e136426e82b9057e) (q (ReplayFast.packedGroup 6 0x281427a89cf0356288a0adc749000606743a28a350df20bc46b34139833a1d143a48003146a1be46b38139143e056c0c3c5bb0fa61ef20adc7490006005c5178d670e8a28d409c8a1f191228cc4f586f9033a347c513823d12ae1d1c5148563064a18243278a21008e11b427f83430ea60afc1738dcd05a2064451183930ede28b434a87fd11ea23dc47c878b1a761fec77f870119b617a4367815b027a061a1c9c0030e921d1451a8d670df2067468f8a270ac6005c51787bf0b2e336c4528b6b105e1ff43be853b10ce28b20c8c1e10e7a14340638121096606442c8434380061d243a28a351ace1be40ce8d1f144e158c00b8a2f11be239c5b587fb0ffa336c5168597067f1dbc3df43258e92000c6b38745146a32245198017145e27ac51586a31afe23d435f8ce3065628120d5c741072504e63a48003002e28bc4f58745146a359c37c819d1a3e289c11e8957122e1d1c19f81ab064a1d9c3e287bf1452165c1a183a9144613d42af8139066e28121d4c2e304d203d451083ed0f1a34644e7851700ee078439c80f705d6241432483cf049a26041da8c1d08550e4e0638c4c868728ac51786910d26015c5164325864a0cfe3a48003033a1d1451a86f918e906ae3a480031ace1d1451a86f90c9e288400b8a2f04d20b8c0ce81ab064a1f1407a8a28864b1d24001801706fe06743a28a350df2359c3a887ed05e316ec7ab41ab86fe28bc3a881ab0fda28cc2dd86950f7e1dbc51641ab85c61f14514846d09fe1d4c47288e91a76200c37f8ed6833b1d143a4800306ea28d2093ca1f05b20b3450283b7078e288c0f080c70a1a1d0425a40f785c609a468c89cf01b638d451080f589fe0ea463840178e8a1d240018a351ace1b8c00b8a1f0fa203d43908ba50f720cfc1b58b6881eb1d240018d670e8a28d400b8a1f191228cc3e886e30caa288407a8d3716321edc3f28f5906da2da438c8725145a17d41fa864909a6195c32581f11456372c00781a101d6144c084850d145231a451181a311ea309a07ac7490006359c3a28a35002e287c3e885cf0b9a1a045b440178e8a1d240018a350dc6359c32580f701ea005c2cb85bb0b9e17342e280451452077451381e5049a05fc4f58a33024e19540ce8a21035635fa093c56300061d24515861105d628b46e588f103ea23bc502881d024d005e07a87450e92000c51a86e30cae005c39086150f7e09ce12981f0802f195c3a480030e8a28d407a86e3002e07c41298f56835713fc5b640178e92000c6b38745146a1b8c32a8a21002e195c4f58291146603d407b864b145607ac0d581a9001606741fa81f5140a068c47a877d0ee61edc3e78a290ade288c3a084a08347000c6b387490d7e2e045fe875314461374617419d8d2235bc6e540458b9e0112081caeb164e173c2e689c881eb1d2400180f5140a03dc3258a2b1ace1d1451a86550cae28844f581c1020628a427f8af6820728ac2dd87cf05221f945198dcb03e903d63a28749000628d43718d6701ea06742ae81a3145216ec3e782910f6e1ef451987190ee2289c2b38a2319aa2d74774860102e2040c436419d8006359c07a87450e9228d437180f70c96067451485bb0f9e1dcc3db419d80061d241758649145609cc0ce8a2685d718543098904833b000c3a48a2b0e8a28d46b3874707da0824510861504f613fc3a988df168a2dac64e8a2303c21d040ce8d9f1466372c6bf42738e8a1d240018a351ace1dc4242821d07da0824510861504f613fc39687530e82237c5118b451939068e37181a3144e1dc42e28291146615bc5118741043a082430a827b09410876324886905fd03d607b87490006359c3a28a350caa288407a85970b7617145148a2709fe1d4c46f882f024e068e2b1813f82c628ca093c27d0006359c2448749104214f44e781230176043606d80a281eb000c3a4864b145603dc3a28a35052228cc07a89cf0a0a351446f8b87168a2dac0868a23078e2ff424a8dcb0fca15bc3e78a28821b09f40018d6709121d245158745146a1d040608d9f145a372c62d88f081eb000c6b384890e92036c26a84dd0a1a144c3a98a231452237c1e380f481ef1d2400182e30cae27aa022c5cd035d005e3a480030e8a28d43718af51acd000e3a381a301ee000c3258a7680071d1c02281a3141a000c13980f70dc6246451d801713e60dcc3dc87cf05ba25245c688df0ea6195427640f780060bc466980f705e2068c3a38a7b04e6005c00180450ea20434348812714ee1a8c3498a7f14f21844343868508aa04fc2e88d29084a07bc1bc8bdb043a01bc14182bd056a091e06c830e827f068c3a3810d14f6049c53b869314f2184417882730d221a143518a7f008a283400b89f303820b74001837b02e61ee460187c7147609a409f81fb03b6192415e83ad0506245209fc1a30e8e049c53b8045141a005c4f981c105ba3c3441e4127821a1a443a381a301ee0bc453d800304e61d44304812714fe1a5453c868508aa0e4c0f781af06f605cc3dc8b7b0fd9049e30d87370c9e1dec08686910b2e1d1c0d180f714ea005c4f98a7b0006011450682dd12ce269c4908a4f09da11b43a988df11ce23a45c687fb1006336c2f3855d027e10e40938a3b04d20bac24e817d070a20240278247118e205436786ae821b068c3a38045141a005c4f98a7b05ba) (ReplayFast.packedGroup 6 0x288c27c80451ace1d1451a8a290b76287c1e380f511722bbc5a888e509321d4c05282bf05b20b8c1668a0513d6144c6ce84d30e56121c15081c7120903de0018d670e8a1d2451a8a290b76335461740f58006359c3a28749146a16ec00b8a2f1ac22ff451686a30dda3d1451940458006359c3a28749146a008c51485bb002e28bc032800f0912011426d84d316d233a406d850f19aa038c4e782cd1442288c5198d4511be2e1c046864903e219443868a2a811b1d240018017145e18443048079945a358451540238e92000c07a8a210cba008a022c48901ca136a011c7490006359c3a28a3500ca03d4510810314460fb400b8a2f143e27ac3278a2b004607c40d48615008a1a443518693146628b43b384e8808b1d240018017145e27ac50f8d670e8a28d403280f51442040c51184f505c61d4c472884104d20fb469d864f1456008c0ed82010076011446f8b870bb21d4445a87030c3e118436583b702c2104c1a685171a32273a011c7490006005c51784f505c61d4c47387fb11ca34ec46f8b8704d2255c4cb89170e8a28d46b3862d145a1a4c62283c90c4222d438183c103721b2c36886490e4e0bac04680f700461fcc03c8adc81eb17643a48003002e28bc50f8957132e245c3a28a351ace1d4423684ff024e28ac30480fb0e3a11f42448485090e288c4828a270336157c32889eb05c603d43a9869111be239447388e9168a34ec42087fb1006125424b8ed70bd2336c1db813d0d9605f42cb84490c6e05840da81cf069a09145028b6f077903ee0018749024e28ac27f8017145e17640328745146a359c3a880fb07ea2da42e7814114661fb43f28a2d0d2a301c09c875281eb0b8c13480f482830fcc30487670e6e369c396413f84fa09ec1044139943e0b8c098c65113d503ee27f8a2f08da176450f8957132e245c3a8813116d205542e784db01a6037c0b58171139e0b340b081850ea61b2c37688e511ce28b469d8b830ff639a4384870101f617a42f3826704c21a540a0855d101628cc5b18ad10b36289a098c6090dee173432486510ee632ac0f8808915f5049e0018749143e019400b8a2f0e8a28d46b3874702720b6417182cd024e28144f5813f0aba056c51183e30abe28cc51387670e7612142e285550aa204c426d80df1392026c674841f043a078c4824131890a0fd41f98b6902620bac6d4890482b707842868e26827f000c3a48017145e2f8409f413989fe1d240018017145e11b450f80650e8a359c3a3875311be23944738b6b1a762e0c3fd8139076e0f1c1e28a2303c2056c66d85e90b2e06144e7850d030f134c26a83f501be27220adc46d146a056c638826704c2061c39c877f1465061e2ae8957132e245c25784b70a1a02944e7818501f6179c0af8381102a1fe440488a10aca16ba0adc6910d461a4c5198a2d0ece1ce430886ed07d21a1a09cc7490006005c5178a1f09fe1d4c474880311ca21ec46f8b870c3611b41fc8065132e245c3a28a351ace1d4430f8c4507fe101c35286a7145a0f843b786ed0c5a011433787bf03e60d341c38183030a3de2032c7490006005c5178745146a359c3a387510df2067468f8a2700ca07943288a2b0cba288409c8a1f02b628a423684ff02c2165c0c38a3303221d4c47288e710f61fec2ef85e70aba157c0c28a23139e078439c850d096612bc05e83b705d62f241ff419189fe11b450f82d9059a049c502873b0322229c2ef855d0abe288c0f0850d1b9d064635f8b39188a0ffc59e8a2c830f1d240018d670e8a28d437c80650cba28840ad8a2909fe005c51781390ca228ac0ce8d1f144e1d1c2b1834317c2049c3a941618f7a1efc3b387ec827306743a28749000628d437c8d670272061c5144139800601940f287450e9228d437c81390e4219241f08017145e19445158d67191228cc351826f0cba28840ce8d1f144e158c6bf846d09fe0d0c57488f50ea606d459c82bf080a00ec10541398e92000c00b8a2f0e8a28d437c80650ca228ac6b38c8914661a8c32e8a21033a347c51387bf1d82165c51485631afe340466d40658e8a1d240018a35002e28bc6b3815b1452064450f8c89146601943518695145628b4304864f0ede0e4c510406580061d243a28a351ace1be40ce8d1f144e056c5148191143e32245198563002e28bc09c823d12ae265c6bf88f711de23e469d881d0ff6019429d8cdb05ce10545108a2d07da1dbc308862d049a1a3a032c16107020192173c0030e921d1451a8d670df2067468f8a2702b628a40c88a1f191228cc2b18139047a255c4cb853b0a7a10640ae806580ca21741ac41918e92000c0ce8745146a1be463a87490006005c51789eb04d20b8c1bf815b14521d1451a8d670df2067468f8a270ea21fb43b387bf0b2e0644516861100ae1a443c4878f01ea28841f6862d049a34f434783a7082a39e451184f50abe1d4c29d881d11b906463a28749000628d437c819d0ece1efc2cb8017145e27ac13482e302b628a46b38d1f144e08f44ab8997122e0644515864f144211b427f80f50ea61a5c34c88e511ce34ec3fd8ed719b6179c36785651f1906463a287490006005c51789eb04d20b8c0ad8a29027208f44ab89970d26064443188d1116a0b9c0be838c85cf11947c341918e92000c00b8a2f0d26359c35f8b810c3e3a543a98c51076e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f42d18a9682bf1de4081829282b7168c548414195721d1455a4139827205044ea84eb14c9050626f84e513b504e653a8a6109ee275a098c8031175045e53a8a6114f629e4087c56f111504163bc8afe82070c5457340fb8c9e004c1eb40f7800628c43a78a7c81eb000c50c405580aa1b342b840e584a60df2056c68b0e421a2204ec1210cca011a046c1c105aa07fa032c77509160a5a022c48d15e101060bd85e302be03fa01dc5bd0b72008e005829a802f11fc5738cf50ab1000e00187490e8a28d43b98017145e02b45198745146a01946b38041008a0394011836d01c628b434a803b14462bac510874703c2027404687bf1afe1ff446786cb144e157445f8673082a3d4a072c0651ace1d1451a80410076288c00b8a2f015a28cc022807515d628843a381e1145233545ae818702e205944e78c350a0a1f4c166875311be2dac3bf8695145a038e376833e815b01140328d670e8a28d4020803b14463224071802302e22d74514409d808a005c5178d6700ca1d1451a80410076288c5758a210e8e078447a88f7170234ec0468a2919aa03dc5ae818712f2273c3e982d31a890236011846d06da35ec3804045802e28bc6b380650e8a28d4020803b14462bac510874703c22da41fa80f7185e136c011850d1912273c2c980fb146628ac35180450e3212943a08be3140a289c16f8d7f034623d2022c017145e359c3a28a3500ca010401d8a2316d20fd407b8023191228cc3a381e109b630bc28680fb14561a8c04e85931b3e28b402288f511e235fc2ae8a270ee22b9a022c017145e359c3a28a3500ca010401d8a2316d20fd407b8023191228cc3a381e109b630bc28680fb14561a8c436809d139e2bac51086bf0346188415f82df036a0a8450240418b9a173c5b4403b8e8a28d46b3806500820fd45b48377015a359c02083ed144213e400b8a2f00ca0fd45b483e109221d1451a875101c628cc022808d09aa03943b78771145a289c34a85670efa23d447b878b16722e0469d8eff0ea6029415f803b0fa6063c3de839d0d96364a01dca21145214d4236818b022e00ec20240e58f7e3b0436586ed145228b42b7846d18190236391863f0f7d011600b8a2f01c628cc0568d6700820fb451084f90e8a28d450f8023145201142898b8b16fa289c3df85670d961bb44468a2d14561a543288ead13d501160118a29002e28bc0718a331ace01041f68a2109f201941fa8b6907e61d1451a8751139e0b343a988df170e2dac04680f5145603940598045140a00e439f848904fa3e0c3968771144d039645f8b45092e3bfc2ae8a27090a347c3b88f530d961bb420a8a2d0d2a19ca071c745146a038c6b340ad80ca359c02083f516d21d1451a8171015a28cc071cca91912008c51440ad80ca359c02083f516d2037c4e780e507e61324267891b02d605c406983ed144213e400b8a2f0e8a28d43a880ad111a28ac02287b3026101164e780a50166281413d865119fe18fc18683990f7901063a28a351ace010402284d309b21c8c07180df19d23d52071cd670e8a28d40208c89146601142698485144e159c24484d9090e00d40cd8723002e28bc4ab8997122e273c07584fd02aa0db43df86cb0dda28b434a87fd11ea23dc3c588c3092e19d433980a90162106420b841b0fe61fbc568820f1011011600b8a2f1ace1d1451a8041191228cc24884dd008a28ac3518103139e038c17f84db144e1c7439584890ace1df447a86bf1702324c3108753016606d415f890b1409040e289851714520f8c51040e39ace130c00b8a2f0e8a28d40208c891466011451586a309ba164c056888d0efa288447a8b810ea619746e640ad8aba159c7ad8a26808b137400b8a2f1ace1d1451a8041191228cc24880650ea2011426180ad0b2603ec1b686511b9a1d4c46f8b6b117e040c32780e30f79040e36586ed145a1a543fe86730aba159c20a8553144d03ee30480eb19d2003c324865103e102b630484dd002e28bc3a28a351ace01944ab8997122e044406f81090a26145c6748a29144219242b7865103e202240cd8cff140a0b443a988df168a2dac24a8577015a358c3548daa808b005c5178d670e8a28d40208c89146601943a882ff09b6289c3918567008a144c28b8a29144211b407d8b6906da1efc36586ed181a28b207dcd6709b61d1451a87230082322400b87510dee32aa022c4db0e461244022836d16d22e9432780e38fa614d2022c4911d82193c29a404189221d1451a8d6700ca1d4401180451452010428785131442273c16680fb1a8a28ac46f8b8d01c6136c0eb872b120a19444f5830d012e39cc50240e3804628a46b3850f1442144c16689cf1a8a237c5b58745146a130c075859302e232a45198f83144e1dc445787ba8083011417580231452005c51784910e8a28d46b3806509a6367426c872b090e121401a8a270206193c515813901be24cc6748ce101c61924082810f008228cc0d082a1027b27ac35181f5140904e60118a29002e28bc3a28a351ace273c16680eb09fa1d4c0b888df19522dac5828a32824f159c4454103808a00d406984911ace1d4451084f901f628ac32889eb0206037c4e7830d0f66025c0598a048207288450f84f913d60b8c3a988df16d6008c51480450e8a28d4032893319d2038c7c18a3281f71d24001802301ee) (ReplayFast.packedGroup 6 0x2a3a4ce0b15391a2e34580ec8e8b01dc6d6473b8e9a28ca39bc1ef05691c963af82fb193d1c462948cba87b72b2c30f41a784ee0bbc1ed872d034e2542387c269112d10ae4188a4f08562982323c64714fd1c36558856f15291bfe3b887cb1e7d1b9606e89c88d5f0ad408382bc8d5306bc4e482ba8d4f026c01a468b82e61a2a34bc231036505860b08ab68d1705ac0e746898eea108c7a6425584aa0aea0f4c72b057a06bc0f4803684531c2411487008cf727544f88dfd147107a639581e9057919d63958dc5061919ce6f389ae8c8f29d42b78a6085a70b4c4fc464588821e3448a4637812600d231ac68504a21a32311c4b30e3e028a300c0e30c2218c421f85cb0f5a18b46b6824d0881079637c81e50c9117d638f82d88bdf1efc2a98550821f0edc5f285510b6a2aec08745af8b6230ba2a9c45719e90cfe26b809312350cb63a68b68848f0af415a824700690b9e73d86dd0c2230fa16cc1ef05790b365528aad15720b3456588f08323141c5c5416d8382286a07dc33f09160eac07d863305cd04166658a3681f71de419f82d9091605b41d583a5074e03ec0c884ab00b62b142a981050659163e12986488aa7122c3bc857717e906460c8854b8cb20f7a196c32d06f914d623f8cad0a96135a19fc191067e18cc31586350a6a39d219fceb30323064419f82d987560e9c24587790d1a082c56483230ab605d416c433f8ef20644245816d07560e941d3833f09161de42a9433f867e15de1ba85c90019155e10c868c8aa70c542ad433f82ea0cfc082800c8323064407d84fd065a016a2a5c5c3139105b60ba816c8a071cb414382851235064607d84fd0956140c263844908fe1de413f81910c561cb20c8c36f1d36064419245358c5611fc173c77906221cb20c8c19106fa05c40ba84d883230dc40c885c300160b9a284c5c509fe2c243db450389fa142431580fb095611fc281451794fe143e3a78a328a1303ec2638e9b06e613fc07b45038622072227fc5c5032113f614d83dc89f305c44e444f584ea365a276cd9709d30ce42c244c7894624ea261c62b0c6618c43288d9f0dda0914044864889531a341188c1288e315fc609442f93fe2abc6048a4687a30bb41ed42d988ba003210ec003187905b603a816d19ea156a107c7d91661045e3ec8e1a820b094c12b864881f703ec0828775043a18ac105811707a60b641e8849d00e211c208bc21d0c9e045c0ba81050eea0874315820b085e083c22e84718c9a0fb208bc105043a045c327842e882f00e4316421d8952087416c841708e2127423f810501f6130c20883cf098e1326493874b11d9131e24e891a898711fc3ba8e7b0ab20c8c308868c8953087416c841708e21274082877501f60dcc3da85c50b922da4564847b8e9e249a238c0570209105e10e810507a31dd4189c31517c50876082877517ca0874189868c841f1dd461f80ad0e4e0c8c2ac41178eea15440e7872706461a32082c1170ef218ac319810508fe2fbc00b4105822e193407d8117041e11c4082835d0891075e3bc8045082e1542082c47103ae04141be420f8ef201dc1868cf5041d0416238810503ae0dbc23d83d109261276004845508f1124e479874511d911ee319862b04fe1de462e862b085e11e4038864b087111e63bc848d0cf511c61b981050b8a03da082c779008a105c082446189b6134c28c85928893000c1688ab6888711ec22f44398df611021cbce3f14390e561cb8394885f0e9c1eb42f194be1384540424b849629720ebc07519ea075a087c003021d045e1788116884f1d2c694441799ea0e9c03843db84ee0a821e6c7e116610b9e2e1800d0012246a122c40904890b6603a82d8848b0e941fb411781f62f943bc8117020a0b9c3d882450fae0f32122cbe5022e041417387b1048a0c921e6c3cd0916083a1e6cbe507b610441e68485091a24721e6c7790ab204d41e0c91b12390b9e3bc879b0e3a083a08bc3c101f6105c08b42938cb63dba08bc293079a109c5f281d7076e106c00685c30b6600941738ddf0e96045c32c8a4f085713cc53a44278ef22f942a8848b083719641ed441781f60f041e6866907bd0fbe2428d68879b0a4c5f281d707de1de41e643ef867e0fb600483e9800631021e6c551090a0c92149c77917ca075c149837307262da44e482ff07931d3c69443c18ef22f9407d830d041d0ef61de8a310582291a1decabd15810ea63aa872c872717242a883598916123403841178e96045a1a1caa514e2297c55c8ab307c62a6a19fc5c3064b000c55b874b14f9043e0878ab4861b122c246806e859b36dc55c429388120e941ed40fb81f60a4c16c800b0ef20b3414982f18ef20c5400b42e7954a2acc3ab8db685bf28bc3a78a7a85b305d40b68be3039e1dd467a42d384d22902133cd6504ce2a8a168c0030e9a28c2166c61904150a4e00982930537193c1eb4297843606ca137c37506ee002a133caab0d262ac2122c779090a083a10ec7790e4e083e18a85588417095c127868683c3200c64a41d782ea05b40e7c5530e46155a0e3c37b06f2002a0d1c4ed14b629f42738a96833b047408f8149019d064624284d28317000c55b415b82b629da0bdcab314f6168c54a41038c2a1cb207dc779020603ea0afc1ed1ad1043e0878aae81f703ec0af410f955229b40878a9682c3)) (q (ReplayFast.packedGroup 6 0x1a5a359c76b0b021ce4359879b0d7a31540a288df802e3d9246ec00d1d91228623f8739095d10463a084108d3f228434f410d817a0432463c0710851231630b8425045d22663ba88988afb24342b788fe808b0a1c022857d001122f60998edd10b122c630c8285124522be143804491570dc41b7863291432b2c356489980b632da439c07f01020e2a438c009182121be19e8a1a8467185c11948698432304a433c48506721dd42c28cae89fb11fc28d84fc8f2307045c94505917e2dac4788791161d010e02189d50a0a2932431caa7152637ec38040d981b200d242ec47f1585216602d8be2883f107c52e4839885211e2418c54f076a01ba20fca4d0ade294a1eec3dd07250c86190841f0ab507461b881d0904b122c65747918aba10542a84045826a011476e805b08e2365a3a4c14518251b8638e871f0aaa3b7400c463380123102315c72b0651180613f8da68aa704cc2a0cd970aa914ce21186e1187d13f62bd84ae898f0dbc00444ab985a2872208c4af096e031c29943e99dba016a1eec41f00e10f5e11b8c12848b107c006410f846e0d2a07dc77901f6043c418847f0956193432c8e930e5a39ec1228b9c81f703ec122841101c61dc43df85530dee2fa41eb893f09da0f7423f855b02660fa21ebc0fb048a104407187710f7e154c31c86f70c7e2fa4087864f0c6613b426383d7185e11fc56280f689db122c00681330ab510463bc810f09da3a6c122841108fe128c27e441189da3a6c12283df07ba104424584fd89a60c92276c10f0c6618ac276847f09460f4c281832489db193c315863307ae122c3c8441b8ef21cac2a48edc878329942368a4c854f00e401a84d8848b0a9c12285b109da043a153c2450b8a16c408785470a8a150407d84a300b60a9c1e78edd109e0a1c1e042a7821e160425184fd0e6609142e285b110ba150c2a285410aba0edc4318e9b1d2620e426b872d08360a9c19787ea89d329543a48a90854f1d9415382cd089e1d345178be11465091608784e90489152e4f88a6914ce28e41798a0a848b152c2e482450b9603ec27e86ff10ba043c2cb855d076e218c32c860107b23a4c00686f91bd2099c412861f14ee1d3c515482591722bbc3fd88f70f0a21a22a5c10f09d2043c2a58d970a961d14087885d09fa15142a0805b10ce216441b882490b3152c087805b10b2219a434ca9914ba29fc3cb8ab090cf043c2a3854501f6219a2a5c86309fa043c2bd854a90cf213c76e82871239218e32684fc90bb194c27e485984322b8241dc2510dcf093432444ff8b92172c163800c89fb043c27484fd021e365c2da86e689fb043c27e805b09460e942a3854501f63b7413f80f709fe112227ec10f01f613f42a384c70a8a150402d857b109e3b74143883a909f0a1410a8328907701bc10e83c08d170bec345429b8536286a0f2c26703ca2ac241cc5c70a6b142c29a483788ba1bea403c5b30b6e003214dca5d14de28045518a990bba2792087c29b074e122c3bc8559021e201c418c64d0a9520961d583a500261ccc562829283cb2aac52e8a6f1546079454c478f8f1e2a4a40fcac51ad1201e1d5873317611ece57788f716fd139652b89fb14f2285453489df000a138427289d28c47295453384fb13b9106e3ba8634821f0a6c245810f002601940eb42358d26079636686288283282c0e089f0821f0a6c3bc83a7091615640968c6b05360e9c1d587790836122c2ac8e61074a05042e485c5001a08d4311810f079e079433746238536122c3bc83a7075605042e28e610b9200341d286eb0c9207bc07b4235875618cc403414185360e9c1d58779083608d41db87b30282099c001862315411ece3bc83ab091618cc3c8cac5089108d611a832f0fd21b9e2d88324889f1d3451542358536122c1d387791cc2156409680fb089e0034373831d182608d412c81ef08911a260b68aa2889f113c11a8c12889f113c22e871689271d34516441b89163984344863500190a6e14d87b30ef2124c3c881d715fa106a3c8c4930f661de470e8559025a31ac3bc87b3092638742ac831b0536106c3c8480d8f921a0220dc41b0e66040a3c8c6531c3a11e41db88eb1206005434a864d1c9e36c23c4c6a30c47393c30f44938f66188c30884928c47188c14d86591cf5188e326829a89271de471b4409850a1e42173caa9156a1e24550429b8ef203ec14d863100ae124c1738409050a088400584c382660ca2173c65505cd12b63bc8339195d102624988250536124c02b86110f6619bc208840909861de43c38287026a11e424e872d17ca05cc256862289871de402284d311e61d1c49344938f660a6c02b87790c2218cc562844901f61bb468f84c285371ecc3bc80fb0536005c0998135101a207c24948258cba0f62410c45908ba192240fc615050a1de400b812d182608dc34b81ed089120362f785c50b920914406861500161be4322480d80de087214dc29b07b90a5e1428615052e07ac005429b8f661de4319862b0c960a6c00b8135100e1f9c3964807863607223f3c2850fc91a0e34a86831b09106e326841a8f6711fc3d983dc82db05b450047e580de01c403684388f6b2ac43668ab88f6711fc14d470d8e1a29aa3c8c22106511e3e2b78a688f1331bc6d94787800623ca3b3c74d14491d5e18682228ea71b345174297852e) (q (ReplayFast.packedGroup 6 0x1de42428c310aaa161426187350e5e04b4099810f052e08243ac84d28b0b184c30a803489871cb4562828504121182221c7790986110c39486130c2a01c409a88af18623b742c244438cb2110c3978d9708861cd439786748887130c3268c8f1b2e324c03b80750ef216141ef841b0e5a0a1414387e7128e0fc41228442992718c413a8ba8991f09d46168675898619d43bc8c85186201c43f38c8f08a6073c0968c13021e057c34b4c8f8d1635a2644ce2f14ad321603b8075091609142a84b0394e2297c50e8a0313ce0014552468b83da2c9c60182b508ae1a2a33acc310dde019445880708987130c3978d9709861c7c397871d0aa61c6c64284390eb61cdc6b444c38c9a09d45b184c30a93196463344c38cb2193413a8c8917522d8c3bc8c8f098619d41fb44c38ef219d43bc87e70fca1cb4261854916061bea647cb630c9a314402b800d18dd322632c877919120fdc1d6848b0aa1322613a8c8516c61de42f986758916207a2f9c7790fce1f9439684c30df617cc33a812d07ad32165b1864d18a2019432c8c6e98ef22c4378800a98df10ac1fb86450de2002c5b78b7b11ba264448b8cb1002931a63668a6890a7214c54d44c38ef2192432281a9098530ae6158a3e95fb2bf43964c678c2a184c2b888ed002a23fc486889f046a236a630c8d111ea32943fe89fa98bb0ddc1ba8c5b879218025dac44d0c091b8609981710dc11d5e3bc8756971b28ec3a78a1e961b16dc628431d88e210a418e4757850e2ed218ec77904360c743ab855889cb139454e482594de2a8c52e8a1b140200144f246a995be21c448b8b7b16de001472d462b94f229dc5868a7e8be71de42f9862b0aa917ce618821b04262094037439d860a064c5c642498fc63a941ae82f50be60e7410382490d51046e18281930a52046a5a0c471168131561608c2298a3311c0998b63081201b2623c07300ea2efa622c0590d91310628c84d2987f24c44bb89b7102d2f7e49689731366205a01ac039006a136a464c90d113a236c44f88ff115a1774464460f81c20bec5ef8dfe80cf183c0334c398e9a2882615ca3713a227b452085dd140d309e06d84d6983b03a44e4469d8d3a290260bc2851cc930564ee8cbd142530466088a4d09ee274a608c4f30a022752606ca91152a294c6b08a92980f2c940ee8b7697fb2a5454c8d8515252fee5558a1b14922ac41798a008a97152c5354bf985820b244f44bf7940a28b450f8a2f05e627aa448c48509a6135444884530ab52fd611c81d897df365c618434f869e292a5f5c23b06952f3e0708bce97cb08dc0ec4bdf83ba0ae201bc035006e0ae20cbc14b032d2f5e3bc8bd695ff32945cd88ce8d8b1b14639473b8e762ae2300c1af001a27245b48601188d0d3e57f8ab884c30d3c130838a97b7198c52f4bd78b962b625e8c5750ae624da5e4c1810bc52f1e235818307192486130870292170ddc490479592160a1c09a8794924304cc20480730b9624845dfc42509d9242e3bc86f5043e242c30b8bb1884a1a3a1c9c7790b92201421186f3162e0d641c9855b16521b2419180ac97532ca43644ba7850e3b744d280a2973b185c62e45538ef2154a5c6c5291c652e166808cca970329045fb89dc932b0dac4ca4b7d8e9e2da25b7c009001a2dba5bdc009001a002c46d4b6f80162432022c77900892cce26f8b328e4b1d8c3924b6d8a023322207c7d7081d1f9e14387e6840b0de410242e982ea0ba2412c77910492d8e3bc88ae965b0064596499d8ede26725adc28317f123a637688e90c221dbc21f8ba50f6e173c5ad4b5d8dda1dbc3e587b70b6a18442df87b902ea2d6e0ee86490882093c589868e808b04d4022472585ea1c920d3c735034d2d4e3b98caa969b1c6c758440f8a3a103a3f3c7290fcd081637c820496932724691492b84423212174c07305d10276331809c8a8b003449543e98a8a0fa2276c77909d913fe3b884fe8a131dc4284400589f600125a0c777195d2cf639a8bfa92771dd449d490b8dea242a370c7190dc121763a0885c8aaf1ddc2ab43dd8ee20f721c9c771072516be28385ae893b1274618457782ea15da596c23b19812c9e30a8c8e95cb1da460e492f83de24ba4bcc5b112f122862c088a095931ccc56444098eee10221dec289077919d63938674807716ec01d44cd899a2b9200cc23b00311ac60be85e28a671ac42994af195e22a92314c6930c5125e6242851109aa1b1c3b887cb12f12c162d28ad095ff32f44f3469d946e2744059869c95f729dc5068a3b13e60bcc53c4af793d232945034af1943a297c50185dd13cd2b8e50e8a5f1e22280a56ec7e30a52064c1828c3500ea38ca567c73505fa3282564c47f0af61474257409784f6025a561c0ef01452b0631b8950957b0f1c52f49178012245a301c7cd0c0525d62948dec92db068401b496587b6309a4b0c01101d5251e22d8457076a01c24a2c7d30c05250e28980ea9277108c117493382ce05c408f492b8012002c782889e92470dac1b6899092431dc41bb88af00d914ce305853291cb108c4724919921e14ca48bc00b001a227a1f4c54707d1072e3a08f6512a20a840e5805a92170dd4458806e91d31dc42e287b68467122c11948e7826a01c2472c22f1131043623f8135050e04323b5c23b00b51af611081b280f72e3403d4697850a) (ReplayFast.packedGroup 6 0x6a437d8f0a8367002c10d832904ae19641fb878c819f0344246848b122a240c00a865b0c9a033a068c0450ef2034414281030eb606cc2e382711ad106ce03287790cea034414281030e6213d2068c7790cea0194022865b0c9a0fbc06884c3036604cc0e7806d084a39845d4868501f618fc11941b38012003422540d187de19643268779008a1b041a180fb0366196432d80470c9a1de433a8065008a175421c841b098a08241f984d10a060a1c09a80a30eb626c40a7811f01a1106e3bc867500ca011441d841b0eae01bc1da854f065209fc238c74d09261d4c22743ef8c9a196c032804507de11c4261cc7f00ad11c62db88070012112e2538441132221c400a86cb0a8a3ab21f7c0450b6e16c43bc806508720fbc3218d69158a1d6c1b7820687df193436080fb0ef20194022883b08361d5c41883ee88372c442c743ef89860ca20e7c17302ea2e9a0d9c5c702bf0ba46b44089808a16c46b44065808a1de403b88210cb6057c032872f19362b14044415f80ee01d43bc872b06b215340f68cc680cb01142e1882102be1de4022845d0c9a11546c785c30b6601dc03a86c101f60fc448e8d97093901163298065008a184430a86130e521c9c0d9865b039e24fc2c2806f00da109c47641cf84ea1de403a85f300e204d44578c3106ba15fc1958659008e2b740688ac283670114308860904ea099c30a86130e4e1de40d9893f0ae201bc0368015120623b444f890700aa141432d88cf194a21c20d9c06504ea0114308860904ce185430987270ef201d403b85f300e204d44578c310ab60df42ae84150cb618f459e862b039e06cc3be8688839f18ac1cb82390b2a3b7a0d9c8f71a76099c2a940458ca60cbc022411b8d52285a022c065008a01d403b811b0896106c3268485050a150413a83ef03da0c840e7812d08e20c8c0d981b50c5718ac01246978e962ae2315c2670efe23d435f862a8d172fec551447183da0a1400782070d16113439243ef87de112a20dc47108360df411b81ed0d2d1aa65358647953e27844fe800514b1149e6348a6a88971de408d82850206011403286470aa2112c2934647808a196c03285f30ef2046c14281030e6219d4238821502be2f940d9462b8c4237722f9c3f50d8d046e1978779008a0d6433a80650a8209d432686c101f60fc43f2811b0fce1cb208dc1350cb2193432d82750ef21d443ac88910ef204d4618855b0aba10546ef811b047216545408ab3157225f452f45958e9638b208dc26702361df447b8d3b0aa716542a98a4a8b2b1d2c31545539566329450145499702299a2a0c7790886108c377893b06b211c42a840458ca60112105c2190d6a1a1a022c541090a082c009865907ee01142a4829700e61bec5938d688a931504242820b002619641fb8065008a1c7400781a1046e19242388b110be515061058285002601143bc867502061cc4312813309eb0a5c32d8be488bf2e4c644420b808a082c0328045127e117c10486c688bf117c261c27f1ad1117e32c80650ef211dc022872d07521d643ad8527186a11c41188d690ef2117c19482b50e6e04cc0d7445f96220dbc0b38440847338a4552411b97f6314a022c065008a08e42428275023607446b442398cb209d408d82850ef22d0408183a90eb230d40b3800b052e08e402b411b98a231da022c2750cb61934022848b091a245400a8903019f1b2c245848d113a227c387832f120d011632c864d0cb6019413a8779168219d423b8059008a13d4067845f09861bc40e2811b0d5113d661880090032015a261c45f0d961bc44c884a7001a21c42a28ead0029117e48a84251b1d01165a080590ef219d413a8073188e2c34036804502ce0a1c06883a90a521812032c65300c9043e3bc8d971a150196032810f0c26185403884f5186105463a58a7b1c562bea087c10f09860d741f781508887108c2a04151821e130c1ae827502a20a140328779020627043ac844308a6134c6b444438cb61de414281030e62110c321864108bd130e13a815100ca01dc03a810f06fa07b4190865b0c9a196422184850856150413383431bbe07946ed84c30e96191a261c77d11ea1e2c24a83c7098515063778b1688870a143bc86750aa2156c594832319e10c8622b8453164d05460328077021e0c841ae815108ae114c1494151821e01941ac81510ef226e2190c10f00ca05443bc835900ee01d41be8ac50e620c845f78946864318c42118ba90aa105461ac877915aa326c190807080cb0194308893f0a91019613a864d0cb6043c03281d102a20fbc00987790cea154c14b81d9165232320a8c64d0cb601941428275044205444958641036608dc61681d882a31de433a855300160a5c5fa805680cb01940a8820b891612343f24151821e0c543bc82750a81019613a806509161234242806d0885019632c864d04ea043c0a88133026a0c8c5fb806517522b820a8c6590c9a09d408787790ab615542128ba90b2a082c0a8804500da2fde01a8c6e9623095c37d47538ea62fda56ac48d050e326a087c653021d132630986150991251e2a483590fca26f41f8c3f115a9152630485488ceb09e458844c38e96293a087c32f021d110e24586590c9a31ba087c44304ea365c0874461801a002c01a410f890a1de461885510aaa043c1fa8c8508ae11845938034821f)))) (q (q (ReplayFast.packedGroup 6 0xc2205fc64d08fe02fc3b887330ca604c425185251eee11ec0eb865b01a904c63b287c104c503563b8847f0e6611ec73d81e1094611e40e5837500de1d7427f40bf8c9a194c22f80d502621ccc0f0865b0ee211fc23d8f77017e19d44aa861300de072a05fc41f1b76172c2e481e108fe1dc42498287026a002405186f906ea02fc3dc8edd1ef5124e3b8847f0e6611ec0f081cb06ea1d7416342eb9522295470889dc8397172c2e48597082e245c56f84a711ba21c42498b7a82631ccc23f8765095e1ec41f4828704f2032a06ac77101aa1b8c58340d5883e117c098865b09ba1dc423f873308f63ddc0f0849d0cea255413c86130ae2307c17581cb11fe005446d8927115a241c44f826905920294236803d01aa1a4c3858b3f01f912763ae831c88bf3ddc20f81e10e6611fc292845f0cb626042e580471dd638ca23dc28502050c763b881b303c20c745eb87bb0f6e09bc49f8917001a129c4388e5b0d9623ac17980148263117c7bb86530cb630b4399847f096a0294257855d11420784133841f01960a1c5b181c9069a04c41fb8ab0826311ec5248a9914022aac55189e5143632540988e9488f711ec165839d142228344a98913132627345048a15030a14041ca83ef1425117e7bb841f03c21ccc23f87710a4a0d8c329865b114212bc25a8267008e1574052844b12661efc365868b08be0fde1fb8a4488bf117c23dce13140e3dc44f6445f98c21afc3c1845e88970524719441f8e6611fc3b88ce70c9a107c225877108fe1ccc7498ac488970bbc17d82a30e661dc41b9827f08961d8418e8bd708f61802225c47f114212bc06583e916c5107e3b8847f0e66107c225449396da005223dc379058d107e326841e88e30a04081445f90c61c043818af705a63a5473b89f688970dcc562827f0c2a0adc67c84438ada0aa220fc73308fe14946f786530f821b0407d841f095d10e650687971411107e399847f0ee20dcc562827f07d218e43df441b84fe0fa220bc5c90b9600321fbca2f18aa285a1d4c47f0ee20ea21f7cb8716d62d342ae88f087531724379842311ca156c30b88e6829306640a4814d09650e766108784872b11b445288cf0b42179c2f48c710b4a2f4205ec0bd09690d8e292847f1c4e1dac29280fb10b902b673d80ad1cf6175c34742558bae03ea0f0c7710f9a07845e6831d001a00240d7800b082e095218ec7710b922e8a12ac7710f9a2f3432d8331063a194c0f08051001a00240058adf11ba21c401c82550a6a2da469480d5059e335c004800b001a00e429a8d2909d600544c888eb0d2a1ccc365864d0cb21b045bd80fb08da00f443c87010aba23447b28c63014a03f218ec57b0a3a16d437f83951eed098e36080fa84ab07843e687710c060da417a85c50f72368412a41e18f9a1dc42e58c2483ab1b3453c897d14ad073e1f98c411059043e0ea895081df1bc43474065808a01942e5837717ae038c37f87c1011304cc2e58075021d01963298045011201940778373180607b4674825d0ebe31d2077c045011201941b9827f05461de40f085c90c0233e43af82c6811301143bc87cd06c63c2416385c50b92316a032c0450ef2019404485c50b9219640f280ef039d09265248a0114ba2a645b689e483cb004c00583f70df21e320e7c0450112171407886590cb6011c32685c90b2e01943bc81cf06ea1e54186806f058e184c3e0875d0ebe19d40ce82df104a13940f28a65147227c45268a6716da27520f2c2671b0a23d435f885103ca152450941e59ac2117c4f781c11411073e00688dd035e2dbc253891716f621c400a803908da18b447586931ac23b3c45a40ef802200241ba8795058e1f04077411b86ea0b1a044c065008a1de40d981cf0cb6193432c81e10c2a0a1400586f71746110c5ea87bf0eba1d7c1d4834d090a03c4616842b04ce011c0ce8825023613940448a67148230545484089811228e44f888b314150226044841f0ade35845658bfc83c319643268065039e1de402281b303c21c9c30986390ae2161400a890d00e2227c46d8bd508560f1c4c8857d1115078603281cf0ef201140d981e1001a23742208b6f122e2dec00a86cb0dda18a447541e1808a1de437b835900e20fc45ea89bc839f1de402281b31862002437b8bd51b2d06ce1ba8be882a3299433d8a6a81131df444688fb14a628dc4f781e113a5019602286ff0ef216d43e58ba312f23172022c779008a019430986150c220224099817501a10226329808881df365c41c408980ca184430a86130e521de404480ef06ba0bd439b8037026a0aa2077c0ef0112019430486110cb20cc40e740ef8112019439487270e3601142d885b30492196c32c8047073a03bc0a8813501460cac13141518c2a184c23d82ea8113019430480450cb218f40448c67036605442e184c716b5054603286090cb20224633865b0c7a06cc59e8611008a1d14215849d0aba377c6ee815115c506ce32c80650c12022432d861103660cdc0e7c34303ca1d345118a29145e28841f18a2a836711c40d98a4b16562872044c0650c22184c39480450b6216cc04484c90ef204d4004836f0eae3b7418e41b388e229c450e8a5f1406333c55240d180e601b414382a8819f11b443c4065865e194c13a8065008a1de4068872b091612142a680cf036601cc0ba83290812) (q (ReplayFast.packedGroup 6 0xa4201ac37704de003401a426d81aa08740338d1f063a04cc3b887bb090a09b218ec9c908de0bfa18ac2a306e62014628860080cf0cbc033431386e603da148c7bf063e1eea033c0d505221b8c033430d8e3618544a842918ee209d43f680d50f6e08745eb83f684db1e4c2aa425994b60f1c550424794ca2b5c548421d81aa07963b881b2832318244a640d5800e019410e8795065e064432981910c9603520cfc73f194d035661680d482ff2a5c52d8ab503c20f1c4b28aa881ab064432a80070b8a06442e585c90ee20794186865706ea05fc3a180d504fe07bc5628613048d035612c830b04da20940cf856f01a909b6023852d136238ca12cc00314d906460038065032109167678c70846f0cdc55841e384ea2ac20e5ca931522284474a89f683930f0453541918df20dd463a82750fd904c66068a64802f005c2ad406799a603da003c0070caa019a014c9931d12263a003c0070322001c098890b0052001c3ca83ec826311fc1f785810959044e1de8abf1431001e23f8771000e15ec2da8b5702260c542f74113800e1dc42da8b570266019c28d857b08fe12c427e8741028615440d980cf085211cc1f585ff0226104a00bc453075a1892003c0070c9e019a003c0070052000c5548aa104ea00a455a8aaf08fe1dc40d98b530d961bdc31981330aaa156c2ae84150ffa2c2c5874007985a00a40018c3d06ea019c00383d50e7a11fc00b81e307d20a1c19781310396032a00bc0070e7a11fc00b82870391005e23f80168263150c03383750262102c2f541e386e6106a0e5c06707aa1cf423f8523096a150c2e585c500520dd409885eb0cce103467b844a839318240e440178e7a019c723852307aa25747b24007985a001c00b858104c5005e0038e1d00ce0f3c01480030ee2005c2e585c908f204b44798c13046e0a5a003c02900062a5c61e80070df200a461e837503c5001e0148c3d06ea28642e28a7d00ce1dc445082450396137429187c7014a278c52382d7030a25743ab82870126093415e8a311742001a098c54700b61dc44278130848b160439c86b70f35084e21b84310bbd078e1ca8c7483af242c31941918de6108c58b83a8817f0dd43dd409b818a31aa033c06701361bb430885c50ee206cc4728af51691026e05f864b013502fe04d80670dc600a405f85c508fe1dc40d9831d15ea2d241fa84db09a614342c985550aba30b432b80d48137019c0eb85c50ee206445ab85af013605ac1fa83f308de00e41378d1e83af00a40f185810ee2019c2e281d708fe2d4c37b863f09b60e744e441e380ce11fc3b885c50aaa154401481b3186204cc1228035068e002c37b8b5283af1be45f487b706d61fb205fc7c30d65019e3b880670c221bb43ca80bf11ca038c1bb8440817f17242e5844080cf00a43b880670c96195c05f8f3505220c4c2ae8c2d01ab000c06a40cf8c260fc400640bf80ce00a423f85c90b960794067805b0a86075c05f813186ea04c403741d78dc6184c2bb841711aa084c136871304b203ec32183b4819f172c2e481e50052033c10e883900dd033e03380cf0b6a195c32586e3005211fc3b886130aee105c46a87d10e2a1c4c07d81d70e3e078c2a783ad0dce0ca20f1c0fb0c260ed42ac8643025a363460941d788fe10443098ac51eca02940eb40cf8e720cea033c02908fe1dc41f781b3019e1cf430480670e5a0a1c0f185810af62d4c37b8787005200341cec39517ad078e3b8847f15f9033e1f7847f0ee2033c07d8e7b19321b02067c0290cde0fbc3b881b308fe033c2bd8b570aa230c409981e30006310a0f1c39d03ca078c37b8f68873b0f741f640cf80520fbc1ce841f0aba16045a986cb0006033a20fc0290ee20fbc0d9847f0aa215546188133068e2d4c1fbc6f707d90d1e39c8347039218544634347850a0d1a1cec77107de06cc014847f0c260fc40068bd702660e742aa43ef8052087401485b50ee20dd4163827507290e762c08395865e1fb206acaa915422ad44ff81e111e2035447a431d8ee206cc1518cd306e609fc37b88bd0c01033e1338a5b152e2abc0678ab483af075c183c00303c32aa4550869b1569075e0eb8003148d075e0018a31156a28645fc8f1e839711fc2c08739096d067e0018a9681ab1afc31080030382286205fcc3d0e8e34a2014c6590052171465683f307ea142c399847f0ee211ec05f893f123500a601480bf8e6611fc6cf86ed0c221dc460b8795050e0ea448a8417177d00a6326865300521adc07d40298ca602fc06a802906c60c1c3af831c805311fc3998ac901aa072c257805b044a12d4052855d03c2228413380bf057e107c3b880290602032c0a1828716c6156c0e4834d082a145c1fb8b8d03ae0e541f7819f073a28421f7c39d1425067e23688790da223c41f78be115d223dc430801f078a230c4398677033e08444248f4110210e561ce8a1483af0e7450440298e6611ec18486750182184c2b888ad113e0054435885f0052241c47f88db124e240c478818509d62dac1ca41cb8ec602fa06ac47f0e662b2405f841f0ec6228425784b5014a03541b183070aba099c2cb80bf057e1ccc23f81cb17fa1e145588a7f14ba2a8c50d816d0f2e1ffc45241cb91ea23e442887fb051a284421c8a1681ab11fc39984af00b6078432d80d482630a1c1f440d58666) (ReplayFast.packedGroup 6 0x1563b787b880770dec006403980ee0df201bc3c713a500ce2af8e111776351a011c6a31afd00560c285010bd1003600483ec8017221411b40098012002c01140098c0200241e4400b884e00260058009001a00ec00a85150a32144401987590c9a196c4648279021d00ce3b1801580aa00cc00a86008067002c00680090072272426c80550b7623740d784a7123612144d6803b121a157c2cb871d006e00cc3b287c1132204642f18177030a047c56f4119989e229200ac75f0016003400480391392136402a85bb11ba06bc253891b090a26b401d890d0abe165c38e80151e660c0456f89b51cb5005615f82a30016003400480391392136402a85bb035e00ec0198871002a0c2417289b1023100560d784a7001600240068653002a09a401c89c909b201542dd88dd123612144d6803b121a157c2cb803719d62b7c0c28cd0835f0034004800b123612144d6803b121a00e44e484d900aa16ec46e871d0f9a386c5c78b3115be396c5b481571126215c1fe4055801a0024005891b090a00e44e484d90e3a008c2e98055094e1f8c598832c80ab0034004800b1236008c329801500aa00e44e484d90b2e1cac0d782a7120a07a415c834d057e0be43d388710faa2402261c163061100ee28584c2806f0024005800d09ba0fb401d84c31a5213145bd84c709ce23747bb8023065a0034005800904fe00da263c4c700760fb42628b7b0012002c00684dd098634a42778adf0e66139c46e897516f9131e3af83ec854f1d34011403b8016002400683ed121a00ec69484e1054d00ee1f6803b11ba13cc153c65916f500ee00684dd0012002c1f6891b054e00ec39584c516f613ec56f860f0659131632c83ec898711f448d44ad8d722f02254c4af0a860ed2251c1c517611276538856f157112661f884948927297c5048a370922274c0228a510abe16744da44798d323a02049c27705fa1cd463d8b5f03da024a225c50b0606036c063844b023a04843ec8eee88e7298c54183e3151911be0a6819488c31cbc5a7445f8032054c30b83a70951116e39e8e4488af168c2cc8a35000e289a229c4f11465112e23e852501b60d8c2c88e2688831df45658e1e887331f477244378a3a3a5a218c76f168d107e02c8590866b06a413c837d06520cd409b44179572167454644139b8e2ae2049c9510126043a208cb391c41103602788871a29102e532824705e212521fbceff09320fc652e83c715450fbe2b382cc87d7275c53a8cb514750f762de851109a90f560328dd4877b3b744d243a98ef22f8a1acc47d09ae134c0b98358873b15746ad43959d3632b21acc0eb00220f62162c9e7058a214467e8a02817b149439984830179062e1ac818a872701945474359954a1afc5388b2303820d1e32d8a02867702cc27d8498864703840ce431d83821a8c63e4315892214947708bd8862715945e442ff938a2a3454c855f14dd0bc66088a5309f6276a148c71d0e3e381c15c82b70b7a16e40ee42378eda1cbc3eb879b0672162a05dc65b066e2ac42b1861b046e2a9c13b873505f616642ec80bb001e004c30c82911bde031c150878112da23bc15a8d4d103a1fac29d876f0f5e2e22148c61904ee1cd425d8537091e1cb43b7874b156502ee30d83371562158c11b8aa704ee1cd417d859912a2029406380bb14d6261426f849711122d1440e88a50a7610543a58ab30dda1dbc4c68290853b02944a84237853a2dac6078236853b0cdc45286710c36099c558865b0523196417d80470cb2296427385630b3235fc2f188f502ee1e2c64e82910f3229aa148c4dd0a56149452c8e7f14d509b60b982598ba2001c2ea421d954a29c40bf82f11815052e228845d0c09036e06483030a4a052c090408581b602120f2c50d158d075e1348f73070905fe5388abd1549035612c8a6c806b1124003c00700ca03540bf800303ae1dc401a85b501aa1edc3dd86f506ee18ca0ebc0350f8a000c06a879503ad05fe21186f3006a16d43b88b1706b22d042ad88c511cd035606a817f00ea00d42da877104da12146c4821d0f6d05fe13681e501aa01d409a817e84db00d406a85b50ee21bdc18987be81ab000c06a863317ae0354001863304da04cc0f2426d80062aa401a87c5156a1f3c557869501aa18cc2da877102660ddc6c288f711861efc07b86cb053905fe3b883f51d8a0dcc0bf421d9612115c28482ff0ab6144c1b9859283cb121401a85b50ee2155400b85f909a505fe24280350b6a0bfc4a184d281ab00d42da81e4819f19642154035800e019401a408983da1d7c15a40678e9e288201ac007000629b454b8067043a03543b8808906e6334c3dd8275156a0c542b78aa9006a1ba422d8aaf0fda0bfc75b80e111ea278c3c5832b1c1e2862044c003043a035413a8089019e0c740eb40cf8112192c13a80d516a61bdc148408984ea000c033821d000e02240eb86f308462dd44028393162e04b409a832304da23ca044c77101aa08740338003000e29b413a8aa105220cec03a8485137a033c044800f183605fa19dc48507ea0fcc319831f8266189218ec6f30a662d4a136c90f15c1022606a800717de01c201ac067090a087406a8089006a242c01a80d510ce019a044c00908c100d60338485043a0354003893f006a09b404484608523019c06a821d090a24fc01a8771065e))) (q (ReplayFast.packedGroup 6 0x41617f8c1103d204142ce818f082d041626182ab13a2041452242ab936a1e045c289e083d30bfc1c48a6f1a0612e20dcc47d008a299417889db016612145418b01032b27145ff418f947a32f44ec416785fe27345078a111416287450d84f70b3a340c0dc414b9732351a093c3010a79018e6088e0f092a00de01b89dc808b194c28880450fc6053438e8ea5090a12242a1872b0e46049c24484850a861cac391814b00c5053603a818f0b7a30d2093c5b900c7003410d835f1891011632d80450b7216f426685110912121c2a1871d00c61f7c0a6853880c701142dc85bd001a13342658489090e150c393864d0c8a018c3788c03024d05360e881e8808b122428880450296150c39186530c9a196c0a6863f099e049c1108544824f144438e83090eca1f5c098847d1606121409381670e9a0d220a6c1310ca612240a585430e561c8c39384d901d6164c039817109be322c324414b80ea1422022c511026211f424285430e3a1c9c0f6865b0ca619340a5834d03a20fd42a38b2705561b2c3eb8b0304ce049c022814d0d15011650a8a07142e283c0228a12829b053451c89d1146e0014709414d96fe3ab447a8ed5153d052e329854303da14443958c03056a133c074875f164e05340a584510791053661a814d03290aae26c82ab0ec914e642a87648a6717345cf44c9956229244f28a990a0a2972261cab113ca286c54c810514dd0a6e2a18723192215120e3c6f30dea0032098c723038e0b1c762829b0cb61f2c3e487c1098611f4242864d02610a6e24484870e4e132c2e787ad0c8904c614d82ff0f7e038c365812704ce152c3be8c2b11ea23dc35f878b1a7604c4652848e838f150c26487af0a66071c1fa8b268a6713243ae87b10912150c13783770a130fd407584d889931c8c29144c38e461f342d744938a6629c2234c493149910663b687c10a45103e3bb850287fb1064643433b93960f1c19d43898992298a1acc4d706b205cc43684b4869328144f58a23139e0014510421187fa28320f5c74b13e5028e051806c837b2a6c5788a708373284465a8a06819b1dcc3e68cd6808b1a4c65288cf117e372446688fd0f4e2dac29c859d11e21a4c65289090e9a1d2c00188d9100609a430d8045066e07cc55a8a3314fe2a6417785110cb20e141c4804707e20b840bb8a6f0f322792022c693194a234400188d910061afc179861b143206f41a68353019a283c02283b71211033617981bd06aa0d5c4a989930d26329446788bf162a372420c8ad1108e03340df81b904210116502827f0ce209a43ce81f3008a2b240e5874b18e628344e689591bfd06f63498ca511a2000c1798a19119e22fc6e4841511ae1fec46688fd16d61afc1bf879d0dfa07cc3d385970e961d345068a05037a283c02284850ef2390c2a8857b15d6157428441bd8ce21bf430d85390b3a23c40e58a1b0eda19642078a091ac2282a0b3c66f04062a940b384d909ae16e42de87270e56150c2438489001a07ac3228257057a113a0b3c66f0ea2295410181bd18a62a8c3eb87650c860fd431d816718da130a0b3c72b099630d40a6819502ce130a101c3490f9616ec7ac863f09b106f64ee8a41153e2e2c5428aa50b6606f45338203069a0d4c515827f18060af42a1864309ad080e4ee82e104d234d47c141bd88fa2c741ee84d708b2190c006823d037a1a4402b41bd94820b8401e8269089e2c945098ead0efe1b4c47a88f711f62ecc69d880304061c2c7668385037a11a41ab8bde8b671dec5208a9f04ce08e4756412793fa27bc4fc89cb13e227d450089fb078e13ec093414d986a053459a45af979a2e94163836d001916962428bb68b4316143dc4037806e27522cac8010a09163e458854284f709ec13e806c8afb16fc2be458588ba09622c0c505030a14e42f3457d8b820032208c411114d0a1e143806c8aef11640b9800c8ae30dbc006441395722a6c54784131afe340479e408f8eca19a43f5401b81fe0404047801a8aa7150c666454f8fae0a520b3c16702ca0af22a6ce9f0ef900e603a80388a931d3451343bf8fe60efc40545478dde36522a2c727090e12144c445438912121c03641fb84d207ea2a0c5250606031c08e45338abe2a3a25cc4b914c908765598aa5155a1a4c10e452d8232332a295c32b141111ce54484731509123e52c8d47153d04167078b45114a26d40824103850a123c0814523974a0b1c1bac37706ea0032163cba50f760b1c2e7800c8a37234c2ef4509942e27345088a0714121416236801489ff1fec70844fd9b020ef227aca7114ca298c0e4849e89d7122c5ac44e58ac63a7c6bf44e193ce1b344ef44df88121bea0f8c00d03e22082021c04313c629b427d8a5a8993167453244c794a6167452f44c596c224b225cc1c90bbd12c6378800c80e30824324807103b91236246848b00d901c60ba8d1a80df1b34557406d80da01c4037800c82531dd40948558894f07041618cdd168630a2237c567151d109e5368567151508be258871d0971051e5ba84230eea170c2428551028e1bbc3088631045e246435d86c887fb275c4f98a4f14c2001453b43ed8cae07c2035ca8914f6278454a8ab109d6166403543c988de17f2196ca4b000e28f2180c81d11dd0b962e785cd00190a9e51d874b149508de236856310f106be00685bf1331) (q (ReplayFast.packedGroup 6 0x30c326846100e20bac086877908f6140c10481cf09ae14d4254883b01f6128c36040c3845218ec61340638cb6030c181864d00c5032e683878080c7285c4fe847d14d612145448a9f0382196452c8063078e157c2798b4a81871c7432d847d14d6150c24284890e561c8c39380710a321964326876514b22a7c1e380c301be133c06586490f1a06840d480d70542053c45b8aa7021e0cd477a846101d1043e5538a9f14d61f043e580e99562099c4b28a9481af296423e8a6b078e27f42428a8900c6285c2af818e819733a406440c38e3a196452c847d14d614643268a9f078e196c023876509121c8c0388a2f033a047408f80c30196035c26c83f50c7e0e6c07489330f7e066a074ca9f08fa29ac2428a8913620a6c3eb826715620f6c41f40d7890a1c7439385f702d23bac4108ec30ba5032e32184d9073617dc77540c980062abc559874b0e9a29ec51780c900e30bec07080710e562f2c2a1407185f614647038ac707ea032c0ba80710e52183a065c8e3078501c628c8ac707ea381c0ba860f16120a0414180708193000c55780cb01922acc3a68a2f00062abc39a865b01ae1c8439386090555035e06b8003155e0324535834f14b2278427d864d00062abc559874b14f63bd40648a6b069e296454f834115621c3408c8bab1939035e522810f15661d34517874b14f6000c557865b13fa03a41a680c914d627842ec8511172e19343eb8a9f1562035c5bf86110231035e1a78a59078e0b8401e84fb137624d447a88fb0d7e318c5d98b3910061aac06b818d08190466559874d145e09dc0018aaf0e6a0324535874b14f63e0c5bf85a51511043e4f08a45069e29640648a6b09f62a540c28a951566000c55780c914d6019419b8a8915621c342ce81190bc503a60648ab30e9a28bc3a58a7b00062abc074873505de09dc32d8c7b11c607b4326810e81d3000c55780cb8c9a000c557834f142e0324535865b0c8d0326559874d145e1d2c53d8003155e1ccc285847d0c9a0e240648e09195a190c0748c7b1d36032a074cab300062abc3a58a7b019232b43a68a2f071208241fa81d081932acc1c4822900062abc3268a9f0cb627f43a58a7b08fa142c399874d145e0d3c52c89bb126a165c074843b08ba20841fa85b908aa170c59381db09ae079454a8a8900da034c15682b113c214041cf83b5007a0edc1dc8a1712a202940648c13044a0f2407e82e1067a29121e4c5011056318c43d88a708060c4c701842d07cd0ee60e082db0ffe20f40ff40e995660e240018aaf0c9a1d2c53d847d0a161d34517834f07720f0c26b80e915661d34517874b14f611f41c48003155e0d3c32d864d07720f0c0f289e10a162a7c4fe8733001a07bc63d8a170382032c16d83b718090f0e10484d118050ee6114847d0a161ccc0ba81dd001a095c324807107e613441408c070c1e0f64065438980062abc3a58a7b08fa142c3a68a2f01ce2c7426b84590c862d6c0ba857086bf158c1a9c781175a25221a7c0030cb22aba1a4c55f078e2fb21a2c0c71e29023e3998521011d0c8e7278626863f2ab45528c8115710c76514845714490c063bc831e85e3050c1de42eb890a146406f8dd885570bbc13b8471021e1cb431e8b3c846b293c53b8a7514f208d453d424594962a6c5018df514bd08a6309861500d902fe3dd8ba3017e0ddc00641e984d21a4c1228e94831f13cc787418189e622320b3c0df0b7a1362082c0010a861cac17d818f179e011a031c65b04ea0004023818f020a018c28c847d090a1c8c38e8181140a281c50789e914360b243298a1704d2059c5058567140e281450e878103730d4c69a41818002011c0c781b913d606043a68a0283730004023818f0ca606e40f48a33040702a43268a2a83d30004023818f0ca606e43a681e880670f1c01941e983022ae4054804e837328bc0c0819b8e9a2aca0c7c51908fa122417d832283031c7432985190e46059e2dd87cb163e080c5d2810b1869041650889f704ea2a6408281318ca62a52082c0a90c9a2a42058c0390a8902a656d831d11e9018e000847d090a1c7470d81170fc21f8c17f8a99152a28444fb864d048e2a44019c6a308810006022800108fa29941788a1113b602cc082848506620bfc54c8b99092d000623e8c11026200cc5388543090a194c0008a8f13ce055c5a288a50926297c559846d0bbe09d420b888d009f193455240338e3a150c242847d0ca6304408280450e5600cc02786cb0a4e018c2ae82ff0fb20d12031ca63071212e4452882f0a76105458b404f8712304403184b9114623f43d3874d069a288c17a81ed056900ce2a1848508fa04c4329800118220414022803313b2013c031c4f105fd013e2428a51151212ec027865b13e9013e2368e0f168a22942f481810bbe169c2d4888f10f634ec4d5896b124a38841e1804f10ea232a027c04f0ff21b5411440338a86121423e81310ca60004022865b0abe1674326806311262d1442b88a50c8e332c17589d317ce27ba000cc110336264c4a98913142e27345078a0b14122874236855f0b3a384401988a7114a22a4509878b105e34ec24a84970a760ee41e180b1015200043f788831012059c33289e882cf11e411486d308390416022813108fa1214082827502cd0416242847d0262011432981b908d209d4082834f14e1) (ReplayFast.packedGroup 6 0x91600382750472099c360865b00ca15740038ab30cb22ab45018275157211c4109c8f115d223dc0e08d3b072e0cf4122420f84ce2a9c5588bf11725069e22081a683931cbc10741058a22121c36384d70b7a258204bc0970a2a2944288877b0a16193423940978192137428585150a32144424e8097020a0724109864d02fd084e2368d03093d041652c84c714be29344e982131a06178c0c28a37020a1e2c0ab852a820b226c47a87fd00460412109c1c9042629320e4c21313aa07244f8841109e9084e5cc8494820b167429d849f1c22084c1d1843d07962c6c20e40978a222a542058695152612ec3518bdd0c161cc428a81050a16144454a840b0d2a2a4c25d86a317ba182c398851905de025c2a1810e88171444285849d0a3214543be88f50f161934205449d8a16144403289c4885b0d5c47043f5800e03221f7c7010e16089c12087f4865b16642d1832c87af1de4032847f0e661cb21cac77306510cfe3bc832886131d3c50241ab95120d3c0ab8a1680d311f404e8511185a06ac03485ed0b122c746568eab1d3212d2034cd5b1d3201a217cc2d3143901a604e8c2d1dd214440a7806885a72ae455281b9893a2aca0d5c09d037206ac23e81b90d8e16f42dc800d0a221d94616809d02360c8417c83090aba16242c38069096a0edc7498de90d961bc4345826701922f841698d7680d3350c034833e861302742888ee917860f5a0dcc51108fa027418481b9064211dc5e183f507e6190c61a800d018213441b782bc861311f42888e9c837314443b28c2d013a196c1978308835711f428886c709ae16f4436896107b212d20b3c3331801027628884a3172a0c0c0b3847d1c4e06ac06385fb0bda02741ca41678c9a128c2888b950fae12a408d806500e202c439d81b914e205fc1f78a8e816301c4288811b01621bc4377863f02ce00320dcc0710946196c18184a900c612e4351842d147227c45118269059206e43bf442d80ca10b42b38548885b1a8c13c811b0efa23d447b86bf0f1634ec216874d144227ac03c8ca50d9602c2216ca37078e38bc216849a81631ddc30886750a86088405888b08973019452082d313f228ac5338a85059206e47c144a384ea128a1ebc3d70c0d128e32d84a289531f8c70d44a38236193403880630e76128c3a6813d1455128e08d864d00e21cec0318aa5143a12760548a028927134c5da8c34891728ec75689f28913095c27c411b8f961dcc05f811b0af90c862888ea483a31844399827f021e1ddc02b81370cf2088419081d1001a2cdc601420786ba081a1cecb8716d6187c3be83b70739120e52a89ef03ea282204cc09f0132047223bc5bd12d10b2e3e4880d0ee614cc165447181f62b22234c6e308c31f3c3b986810afa1eda159cb2701ce0acc3098648860f1dec18386531ac9116e2e385c3001911661f980c088af1a8434d8bde86cf0d941b3800c82d7115c0b5800e88af1a9c0b58010889b141c1fa84d2832b02cc0ca41e38c22078a076c2ef04ee07b4076444b85c232fa220c2770e6611c4396861300d90f2617782770e66356c2578723026e0f24076c2b5164a05c4076443b8a4a350a218c2011cc6100a216c1b518b1105e2d48cf2881b06a434343e78c26185431b43db82e607121ebc477089a16e461743d18a26381a1e4c63d03da0f0e09b872c87732a642368ab08503122c25441d785aa075a044c281011109ee13d8ac0866b121c19a43b585ae3372067c0cf15750e7e1408bce81a304bc068433f8a860cfa0c7c47f031d0e6e37684308713120422d428382e61b8209bc48105050306140813680db0304036412b825601b2097c12f00d9039e073806c826b04d403640a1814201b204cc09900d90a0e241806c812b02540364137850601b204fc09f00d900460088136801f003c09b40eb801e03aa076c00f01d90dee2af86b083430f4c0d0436d951a2a642cc8a7e80d7018c03542098412279a1a7c06313c108264e989db041238521a0c9eb1bea288219acc6509a50b2e1728ad900110ac63b787cd132a1edc3dd86f306da0022082c105021d0aae1348294853705dc1c642959ae631c2148c7cd16610a1e25f8ca5146d01ae0358a44835f1dbc4ce837b035d09f616589d113da0b3c50f42298e9e28a2112c6c31b4601b2104c9db0b3a27620f2c49d1535078e3ba8e6b1cce01b20e7c003156906866a5817b850a0a1a0b2c4bb0bb216640b2817a833b0384148419b84f235220c7c0c50b0612ca0c6c0a518a905960038a8881e3031c18185250e66011c06d87990a82059408680f104fa0f5c150410d88fa043467540bd8a820c0c292879902ca02f40d580f082d3031c1e8410f8eee2b12061c82907b1021e3b68339110a163414a40638192078c3bd8063010e14a45ae8b950c9a2a9c1338a17153e1dfc47a86bf0cb602ee3c889fc810f2a5406180631bde29ac0038a890ac6193432c87811756123a031c0071512018c53d87c10f962ac454a85630ee6030c17d825d04fe0dcc326863d0c82079c15b8a9f0f7e27f405d826d142e11543c0898d010d030e16f80638a3201c451780630192001c544864d0cb6030c54f89fd021e2ac40b487cd0f96291454a82c90ac61dcc33a8d09142d05a606481198ee6148a087c4190191043618185191c4e112c074c5fb0f31035e28c83050e66))))) (q (q (q (ReplayFast.packedGroup 6 0x7de170803d030a14042368b8310fa1fec0808e210a0a029462b41d584ea1faa036c7290c2a184c036830c837f08a453a418182f60f5a0bccb450f16229447a877d0991059e23e850b0e663a4c25a40fb8c26185403640678abe123a020c067149d006e13a864d0036001c02081670629010602086cd07ea006a020c64d00361b040208a9308e20192020caa70036001c55686d30daa193411c8aab0cb627ec32c8a57136e24c44bb86c101f6099c2ec80410aba1e3c6ad873308fe29e425785a30a4a13843bf88f711f234ec3fd8c7104ca119a020caa7000e2ab43be88f90ff60104270879f1c21010655383e314d227ec1b18f711429006e32682670cb6196400d8041154e2aac54e8a5713f605e44ef81bf023601446dc8a93030229a20dfc305154e2a7454389fb14ae011c55681bf10a636e46fd877d0b3a23d447c878b10a21fec6a38f3d093e17945348a7909ba05dc038810d024228b450a80a50586330a0dfcaa7153a27ec52b8ea90e22149c50a8567006505e654e817903ea28520bccaa7150e295c0bc8aad031a2a4c77a8cbb0a3a149c2b381d4831b158c3be859d09fe23e20bcca8702362b3c6dc8a930efa23d447c878b0ff6351c79e8a690a1629e2020c01b0d96010406687b4817b01443998a0115461afc74a8a1b159e142c53f80bd0a1d0106365801b019a010205ec2fd0f9a0da45d780ed0f7a05cc5f9827a8083006c32682670cb6196411c80410d9a1b6436b834f14b227f454480bd02f22bbc47b877d0ace29ac399802700d20b7a0bcc7910c3e285c1e38cbb0a3a29aa05ec9bb126a25ec11c826710a6158c6bf859d0a022ee410788f90d7e06fc3fd86ab082e0c4c40b40418c9a08e400d82670cb2196c0238ab3130e271c0b38a0314be1b3c36881791b8e0d0c429841311e20b34574846d11ea23dc47c83b70382318c59c8d3b0ff60e5c63880bd03f207dc4f385010742010440c4179951e297c11c817911722d440c68a7102fe159c24a849b09f602944f383051eb90636399818c82f32acc74a8d61072e29c428e8cba8037193432d86590036046c0bc87b50036046c064864d0036046c11c86590cb605e4366816705a60e3c607811b14be23d435f8d6114e206360348d6882f3046c11c8267155627ec3bf8aa701520e3c47a86bf0c3e046c5568a57078e29a43a5806914f1006e32682670cb6196400d8aa715562a7452b89fb150e290c1228a9280371934133865b0cb205e400d818d153227dc54880a91421063610e8a0113ea27bc4fc89ed13d2158c6bf83e317c223dc47c89f1076e34ec3fd87330a0a3cf44e589f300e231340c68340843b087414a824b0906158c54281e9141d0a5651e85631491087610e8a4114923dc4503421d84d20874125caa314ba07a450d421d89060a543fe4179869e2ac452c89fd153e2a245228a9505c2061401e8501069235fc2b18a6b11ea23e463187fb01fe178c069859702ca2c7453d401b8c9a099c32c865b008e1b3c368821d1532294c5488a3f0036276c06d82ff048e2f8200dc65b13ee19345488a8312de24a44d7828902f2159c2b58569181e00f417088f511ee1afc6318d3b1726187c00d88b482f300f4170826917c223c41e283c711ea23dc47d86bf18c634ec4018b93116a3b3400dc1bf07f61fdc405882315a205e400d421d808e087450089f513de27e44f6856307c6008c4f888f901b61fec28289ca843b099c023821d127a270c5468aa314ba29241a4846d116a29bc46888d711b2036c5d98b390ff6200c12489e50fb6132464a85db037e15942b08447049508761448047043a27142b185750ae615bc06d89ab124a28f45288a8513b211b445a82e1030a00f428088d1119e318c5b586ad1bd6006a10ec047043a290451e8a371336256c1a4802308da28e447a88f901b62ce43fd89d11e7a38441d0859f10310876134821d053a16545288a550d8a008a14ec9dd13b2274c122c2ab004508761348735008e0c0c06d891f11ea23dc47d86bf0f1634ec40184c5116a31c41e08a5114aa2e4c0da81bf043a0fdc0528bd2843b09a4638895f116a10ac038834105920d445e340db8606149406d8344833f1dcc0cf42138b3e17920b3c65b0c9a084c0b382d3071d084e5568ab30c9a08e432c865b14062ae434a8343048a371c10941678c9a08e432c865b1572059c2ae829d043a0b4c1cb83a302d206d418f43a3955a297c5598a710f66358214ecab900d229c42b38392843b0e8c581821d04ee0bbc076829c8747279c52f8a8109de280c01e823915662ae455686cb004e147452582d304d20b841cb83c917360edc749883d10ee10c20b3caad1566193411c865b1406196455c869511e20b3447a83b702fe1afc28e86210f2206d41cb816902ce0f22122c315048a001c559865914be08e4556865b140609d455c86c101f6099c399847f08e2356c7b284af10a62a0405284dd0a4a11b44f3803d074623c457488f511ee23e46318b391a761fec2028c710f2e07dc25e80fc874711fc0038ab3155a1b4436782390cb6280c13a8ab9138e25044c3853707461e441cb8d57034d0e8e2b9857508da22e45c387fb119e11e44058b0508cd0c5612280070cb2297c32d8a0304ea2ae436080fb04ce28d4032873308fe3d9425780a509ba0c5429289e7007a0b3c07e87f1104d) (ReplayFast.packedGroup 6 0x1f04043400b844e002c13a89c2801730b44c9804b00c2013402f804900ba002c61f80290102020c32989bb00361c1c46886bf1d2a19344d9402980c2017c02e804d0092193422b400b8c22012c026805d00be0184024823917be002c113808100fa020c1c786530cb21cbc39981c11376267c4e189a30d460f1c70f88b911762e1c43e8845119e10040fe870507c22d52005c02900160cdc4c9400b8052002c16a8331133500a64e1800b005226fc17182dd13360cf44c940298096013402e805f00c2012411c8bdf0102020c32980291375002e025804d00ba017c030804904722f7c0408083000626fc32989bb0016058c4e180298d4635d4385400b801607cc00189bf0cb2011c4cf86531376012c026805d00be0184024823917be18440148bb311a204044e1807f0ed202040418e8f0e161b2c34886870a9e08c42c5407f83e626bc279850109ce268c4c589a700e203f2005c003137e19644cf86531376012c026805d00be0184024823917be07cc040807f01a600a44218841176621f43fd886511a23abc1e389a30202270c278899b0392002c3e080fe82030204041810081a7000c4df86531376012c026805d00be0184024823917be020403e808301a6076c1008bb311a2058c4e181018d461c2a07fc38b1d1e19cc3d2804e81a7000c4df8659133e194c4dd804b009a017402f8061009208e45ef8611010201f404180d310862ecc43e88d1080a0f8432486cb0e0a1a8c0b189c281a7000c4df804b009a017402f8061009208e45ef81f3010201f41008e3104f219644cf81b501a6265c32989bb010201f403f810105420bf4181899b1316042443f881b10060a9407f4109933e1844040807d010610141f0864902c61b2c44b89c28203267c0da80d30c22020403e807f010602940848eaf080a0f1c30e83e11346192407886cb13161c1459f81008213029403e807f10ee21fc5a2881b0202262c0638e591345034e040807d00fe020c13b8c7b05de2c941a681710542034c0e283e1080a21fc40d880301fe0e0c4c5899b0212353459842898c220fcc32484d307b6135a0e2c6110c92071415c42398c9a089e00189be824b089c1f7826b1096220440a841d024a167c29f4233876e08ba112ca670ace2a1210ec97f12722b4a027c65b009d07c6248806483cb11942cd85de83ab167c1bd41c998f21ddc442879a825312340a9814f02521094051418b81c20af460181ef031600320dec7370dca0ada0c5c5130a8611da0c0c0130c3208e208bc61101631ddc0bd872c809f19642558a03022e279c16d804f155a09d455c80b1154a070467d87908163013c32f818a809f193452f804f1502280c058811713ce2a9413a8653157200f454d84e7156611b43518413037a21f42038405076e0f843088233030106f635181c1117218820a4c8431ce207da08bc117009e35a204dc481013612ca08bc64d022e194c0588a9b14be013c5408ab308da29c45528b330725045e32980b1022e07546f741179bde1494399804f1502297c05887e103922acc0c58ab90c22193455286a3082611fc087404f809e087207ec6110ed21ccc08b847d0a32021c2078c1707e632b45b281730ebe05240f8812100ae031435d404f808e013c07e8a71021a2874326877b0ca60b4a0bfc611081d03f63268a03092202c413a81e502fe2a9454d8a5f09e630b47878a1c809f013c2558289016219340de404f9406297c4f3803d01622a6c280850b08fa03f402784d7195a034c2cb8295149606141128c63114e194c54d8bbd15650a5623e850b0e660f340c5824b8c22043a112c18505c203fa027c0fd04960e941f0847d0e66280c4f380b10ca6030452f803d15361404559818b03c62bb4547876915720894027424b81fa11f428587330162356c4c083f30182194c0c581e315da1da42c840fd8c9a03f2112c46d1676008a07ec1b901fa157474c8d5a837311f4285873306b232b207eca0313ce28d4167847d0a161ccc52f803d01622a6c28083e10ca62acc236840510fe21ec40d88a907e60f6425a80a501fa034c26a85971c2102c60588653156502c602786fd031602c40058ab88163196437e8a5f03160a5430880b115020b140dc818b0eee1dec30d873315920b3413c824b044a368c02c82210d9208e2166c77b0c360be20dcc65914be02c454081b9058b29c4032846f12f906e636586fd140614740dc8a1d19761c3c52540b18c361bf452f80b1053b1ccc03440b18a221a8c37e818b14e2019454785670efa223447a84fb053a279c65d80b0852b196430d829507bd0aae06f83dc852b1bf43bd86590316186c3bb861107b2120433a82f8849709e41128245844222da11cc6871bf21a320c5c275052a287411c88f5048a062c52f8295143a19b45ed82d2848b092c28e8733052a287411c88f5048a3aa4752864d0cb628d41628aa4848b2acc556823915721a5447b8d3b003609141a3429d943a062e326818a84972ab45598ab90d2a08e447b8d3b00360a741258a5e853b0a743368a02853b0a5450e8aad156608e447a86bf1d2a198c5524295847223dc69d8aad1566006c32d8a030c9a2a94349832b0489092e55984bf153509165598ca5149508e613a8aad1566361455c42298ee601dc03982590365087613a8ab8841f293c53f8a61111a29da0fcc74f139d)) (q (ReplayFast.packedGroup 6 0x2ecc42887fb03f6076c0b2836d14fe139c2ef855d15e608ba0b2c47d0866140a07dc0fb02bf196c50040fb94ba046c54c8a6f09e6001c17f8ab10772089c0f980fb1e7a177c53f859700e21934551849907e2223c5778d3b10f6358445a8cb907fe2aac34886cb07c2184431680e30ede103413940fb914e1e2c326849881f308943df40ef8ee601cc1bb82a881a71834243819e80db034c1ea806d0b2e34b2069c06d0b2e034c6968dd481a7001c03680d30e6611fc3bc8d6908f60bd41ae8ac516f209fc39b861301b2110a069c06d0b2e0ac46ea859700ca2264399847f04321dd430880b1084a059407784ec80db193403640bf8212216a036c65b017e0a540368dd50f92057c0698de501f21dbc2cb80fb0d961efc1a682390592334c18e40fb852a196c05f806d1baa1f240af870f01a503e603682951baa1f240af865b017e089c069801b01f61a5465288cf16d622fc07c877c82bf057c54a429f828a05aa14ac06d0ef6001c6a042878c2604d2141c47f0e661de413f8ccc82b71dcc64b40bf93ee02fc4f940fb952629e405fc5a30b32013c003822680db03ec05f804f0ca6057c03686a30c9a056a036c04f0b46375403680650e6611fc3bc8611158a1d9a036cdd500ca1ccc0af804f0b46006c141865b00da2bea141c15f009e168c332848a817f165c05f40fb8ca62a542cb865b0c9a27dc54880a914220e3c0368dd5017f1dcc05f406d84f2193432c865b00ca0f5c23f825501f601b43b184b484ef0a1c25f89ee848b1bb4066422784ea2a3432d89f50c9a2a146168a0f0152089a11cc6a304d21f72118c2db19b9089e3298a88829309a42ec8b6d02920a7a02ac6cb00aa006a112c07700e609620c8c0770df20642074c0e91c4d087601e8501080a2ce4468877704ce006c3804217964212ca0b8c46d0b0104fe31d813e81db069c0768136827f04fc39641658dde1a3a0afc16514f504a6236851b097d028e06082ad014500ee1bc803a80eb05f40b8406f803601ba01ac77900ea004c10b813300e604a40038035002e057a094c77900e604cc10b8035002e001c094807508fe156c1d9881e802f11fc22d8017195900d610e813308fe1de4039845b025201d42ad83b3158a00d210bc07508fe1de421286171cc2016c11d8556820f044408384b4825301d4009813300e61de438f828302520d8410b82a8825304cc03a80130e3e1d0439c8283025205d41d484a508fe1de4275801709a60892094c13300e61de476e82a902520d2a112c733043b001c192407582661de4003817b043a216476e837100ea1ccc22440758ef205ec03a847f15d9087603a817b02ea05cc10b407588fe1de40bd8075060205d41f484291cc101be0378aa8842f1de40998edd081204a460942018ef2123409a855882c32a5c53e81610b32001c5454125842e304a015c10d01ad002e015800b024907f6005821c83f3002c01583fc838b002c01583be8337002c01586da830f002c3fa41718056002c49b4163805611aa0a3c02b0fdd0476015800b15a10436005802b10290426015800b101d0406005880a81af002c40440d3947e0cb451d408d902623e43c04083860e1df2040c275146501ee3478455131100c62c7819a805b1f442998b19001900ae06981090056259c03d810107f200ac4b3802d0062001c08d896b12de020c27384c1112a21ec231407b8e96261a017c8a50bbd00ae017802b006219344b9865912be01ec4a5808112b6196c4a782e1011a258c27d83c7080621fc4228cbf0201023604687350102256c03d894b0cb6253c170865912be1934017802b08fa194c4bd8069197e25bc0fb8842811b02044ad807b1296196c4a7865912be19344b9802f0056254c000808d107a210c5c38c2912c61ccc329897b00d207dc4b740818cb601ec4a5865912be19344b9894f01ae1444285896f12c6177404040d781ae19644af864d12e601ec4a58b8f12a6000416d8e91107a2e1c086895705ea2d9c6148962821b193432c895f12e601ec4a582db1d2220f40e084a712c61ccc3ff407b81ae19644af864d12e601c4675895712a6196c4a7807b05863a440e0895b107a378c5c38b2312c501ee06b8ceb12a601c44ab82c10c9a25cc4a78e91038201ec41e40d784ea035c080c65312f5035e06b865b129d035e4c1864d03e604744ad87cd130e19644af804702c6252c086896b05d6040406b81470961040632689730d461bf4080896f12ee006c7058629119e0e744b1410d80e2255c32689730d4604044b78d7f07c623d44b18bb3021a254c1618e9081af257c37e810112de19344b98031090a1dd40b888f516722be406b896282e3260c32689730d461bf4080896f0efa320c2ae89630186356a0b1c95f130619344b986a30dfa04044b7818d0a0225ac231887716722dac468877d190612fc2ae89630d96006c6ad877501850476326897313061a8c37e810112de0dfc13487eb000e25ac6bf88f71a7631c4084c65912bd040632689730fbe1f5c4bd89830cb6253c054808081ff16e41e840fd85ee0e7a069c00312fd021e39382450a85020e2d58599009e046c4b74081985a254a03fcb131b1d017e02f8a3280fb1e0456d822480c313f408e405f89c628aa02ec1f913ad0136172818680971ccc1e140498e9a013a005c00b131e000c32d89be8053) (q (ReplayFast.packedGroup 6 0x15dc149405580a21bf4026803b012615bc248843f058e30ec02a842b0c9a0c1c092403f809a00ec04980510e321cc404c80cf007e018a092c1290081033e3e48b70807f15bc01f40998e3201340498755058d0136049800700a215bc04c871b0e321c7432c80cf0a32013403b86f906d6094c12786530866262406d8062819f196c32c8491085601b404c803b00a215bc023875b0eb224cc77e8e328133196404c403f892210ac3bd803e8133024c06787c900c61ec43d787ab0f9a00ec028856f0ef6193432d875f0eba011c49980db010f06cc0068099188a0664719808700990266308839b0d0e108411080990161043e13b86a314aa32e44fc40db8cb6193400d80831ae6193406d40cf8ca6014403186590076024c2b784910ef6046432680cf007f017c3a7820e8077024c1b9865b007e01c424886590856024c09287c900761ea4087806d05f6001c028856f008e09fc12e81bd056e07b422a80d90c9a184c4c6875d123e23d447c878b0ff6125c2f180a502ee0482092c093007e00ec63a810f80e20bec2c28641051d00ee01f82fb0126043c37b803b04fe06f2087ccd30125036e1838276807f024c06d803f01d70814172403f8126036c66986f70df206dc01d800d180629cc2a1803f08b2136a06dc093000e089c7c18491012603ac06d86590a5d03ae028856f00da23e43fd810f0ca603aa087c0510ade23e43fd8491027201b42ef85e308da043c0c28659146d043e32c89d281f715bc29640eb869e337c52240db86d20bd43e682911f1e1c6413885a0812f291452083e3146d024e329849100a2036c0498f7f009e0194113859d0ade23e43fd88f50f161cd40d58ccb071e055c197871d0546013c3a587311cae089c1c7809706be03ac32d89ca81d7013c3a580710cb2293a04bc9d100e20a9a049c04f0126193432c80970e9608d204bc0db0ef6193404b82f5040e18f432081ed16f2043c3bb809f0762363a04bc0510cb2024c248877b00ca10ac04b806a81d31d2c1f54097809e1dec248856f0e961934107409381b603a43bd84910cb601c40f880970c9a2e5c3f58391012503a606d80510ade124407588f511f21e2c3fd80710cb20194074804e81d73dfc02840e9844e06ac104859d02ae332c5044091812204ea06dc64d0cb20144027856f089e052c61c40cd9f06089a053c3091419014632c8050811303343e682f502b6081c5bc845d13410146028813080ff019411340518922193454882470f1100f619d89ee805709d4012c6590cb60094075864d185a2094015807114fd00ae0158696804b194c32d8025005600f432c873b14922ac43268a010a1601fc4f28733154600ac52e829d15321fac0a48b9702d900f6012805105ea00f41f980a70c86030415a403d8056193403f802500a20cf428587331662279432c8a5d053a2a6428083b908fa2a8c61784d702e603a404480e70c2600f400685d303de0a041448262807b184c500803d104237040ed83b7165e036a074c36505660d9c377883680a31934012807f0cb20a7454c8a5d07722ac4500847d0a16279439980e905fa01441f0821d027d014623e8c2f09ae05cc02840e9940201fc4f28a33059e1934012829d14ba142c3998aa3143605b40dc89e51532140423e83e103be1ffc43b407f8cb60cbc0758def05f61494326802b0cb2194c02387eb00fe031c3cc80e90bf612041ec822e80ff193403f81d1188a2faa075c02b0e7500960158024818704dc6cf402b8cb200aa05ec373116101fe00d868a8057194c015405181d6258413d402b81f601fc5588a5d00a21934551811b1532279428083b9000e089c0158a49017a2aac00d82670e02233c46b88bf0ff605c46e440bd81f6157403f80510c9a2a8c558811b000e196c376876f0492030c6ad836c80571f340158aab0dda1dbc092402b93ca196c500803d02362a6400382270ac215945588aa3077224f433886930036055458a88c1117e2ce405e88cf0dee1be40af8705001a29fc132825f00550556551869313ca196c500803d02362a6400382270ac2159449e81651b92230445f8b39017a233c37b86f902be1c140068a7f04ca08fc015c15507ca00aa0b2c6930f9a046c54c8007044e15942ae89e50a0224f40b288b9170e21f44678e210e0a0edc12d8265047e356c0fc8a7f02aa1d3c5198369032e34720b2ce9510dd03ee5588a5d0c9a046c54c80fb0036099c0b28d3b097d059603f811b1532297402889e50a020ee400388a909921f3432d80cd0dee1be4491815f06da29fc2f0874f02ee28cc7518d1c82bf1be4172863f195904965e687b90f6e0da4172851681f7014432689e514ba046c37680fb1152033426440fb8cb6280401e8ab11546046c54c85010772210443d840507c218b40ed80db0656112c52440db9402286c0b682db03fd01fe52e80510c9a046c54c89e50a020ee400382ff14de12641f8888f10f638840af40519562297408d8a99000e01fc524805105fe29bc279864d154612644478aef1ac20914555407f82362a64558837f14ba0ee400380fb0e66196c32685251402011c55180db143605b40f48aab0c221bb43b780c302ca22d43488687024a1dbc37686110e66046c003859100fe260432481a9026d0496257822f026e0314092416595622a640f48aab0c220b541dc88d111ae) (ReplayFast.packedGroup 6 0x23dc06486bf1a7608dc43184e914123a544f7403f8ca6009c61680c700aa000439986590cb6120c01f847d0496006c0728237019100fe616877b004e196c027806b007e029a013c04f00021ccc01386530c9a19640348dda807f0004399827f0eee2bb423e803e804f000403887770c36009c027865b0ca601143a58a3b0036186c1838a7b13e62bfc53c40458ca60112038c0710ca60322063c0010d22074418340718cb6013c03886a30c36000428e8733007e03b40b480c7066606d41918c01046501c630d86530002011632c829c8003000432d872f004a001475389f1071e02a43298a6a800309d40128005019e377c077877704ea0094002827f008a28e4780865906560004576404581e209fc0778777185a01c432c804515d903c61bf8275004a196c00289f100ca0bfc6168a0b05aa1e0447d8803019604040a08a6b0cbe299a067c0ef0eee09d4012800500ca196c08d808905fe033c535878111f6200c0788101800a2994038867a81e3019413a802502360bfc3c08275004a046c0028a6100ca03bc3bb80cf14d6299417f805511f21fec79e8100819f0dcc06740ef84ea0094002806504fe03c43b9811b06e60bfc08180ef019e29aa077c11b00da01940028a650ee629a402a884d11de207429e8123045203bc1544103800a046c0448a3914ca29a432d89f100ca01541658a6b0036213447b8d3b1972040632c8a4c81e3196c13a8025000a27c402780f10ca600145348a6b0a4e3022078c275004a03c4027800500ca015451c83211e02196400289d514ca29a4526865314d61a540c640f184ea00940028dde81df019408140e5952a28fc5488a1115260bcc4fb40db82fa0d5c1c340cd8026120402583ab095e10ec25b40a78ea2028c3a5801b0cb62bea051c04f156d027636889208067015c34280330caa11d204cc619055d025e13f8ac515da185430980d101ce349415e409381c209fc70384db07e606946ff82bd18060454051812f125d00b63b987d1005a0b943758b72805b1f44612802c810b10240b7800f828a003a040c16f01dd01fe3b781af0f7501f610f860b122101e613f8067853e0ca2031c25702ea117400640618afa1fb202fc7090e0608ac21a810080bb001c02ac22700062a2a029c2850d7901460288653145e196c4f58053140a080c229405386560146329805100560014511865900aa193414e40518ca602043268a29145e28ac32c8a210d46287c0028a230e66014c113847f00ba273c028846d03ee235c45a405d800a288c32d80f10279014e23686a3143e008c47b8d3b116a014632d89ea807b0e140ac838c80730bc410b40378eee08840c04005985a0012019c687045a1c5a002c653000a1d6c01b80050e3a00cc02982ab00a2003432c865b008e14a438f87190e3612443bd805d007200f4126825100be0214030405f806e001438e803300a60aac028800d007a196c0e9829680a316e42f9403d800a1c6401b86590e3600cc32d805100c61cc408d804f00be00f43488687060d00f601b811b009e196400287310066196c031805100be00e44d4803702361dfc47a86bf000a1cc432c865b090601440198063007a013a02fc6f1060e2dfc241805f11e900e624880370cb2001438d87190e3a1c7c019865b00a60174028873100c6011c294811b009e24cc01c8f1b01ca0df42198065049e01f44c488f51872017e35f803c80bb011c29487e3032605347ae8493023e36042dc84d1001a20ec194848903ba1922029c03300c6196c02f40518066018c32d80370a52001439882fb033a014201ec74d00f100ce32d8005071e196401981f1007a23d4066403d8d7e1e2c428803d038208c40e08b2313a500ce002838f0e62196424889dd0c4602cc019878b1dfe01fa019c49111ea3e0c03f40058cb212443bd864d00ce07c4113856700a600144ee862301662e641fb400580a607c411385670066017401b87df0cd6019c32686590922033447a878b10a200f40e0800513a6366c1da821106421a72002c005193a0d4c6f8405383e2089c2b380670c9a19645098a09139a0f1c27d805280671244032864d0cb2196c0198a5914aa1a8c2414033844e159c32d80670c9a196424880930c4613ec4e689cb00660d3a049c2270ace196c033864d0cb2024c2b38a13111a285a049c4910c8e01f444688f513ba1e2c60c40678cb6196401b805d12ea1f7c04e806300bf1934028405d8ca6193432c80370236017401b811b0922032403286590ef600dc08d804f044e159c3a68a21139e13ec02f405d813a35a202ac11b1ad1014601b811b009e00fe3a58a0d14ee02a44f9403b887a111443c4037807e124401b81390076024c0038227185a029c0ca805c806f196c0498037009b1f3408c4037812600fc32c8007044e01443298037003619340264037812600ec01f86590ca6001c113879d00a2193401b8f831756019a01bc6710ef609f42488c110ade025c02f8f8311ea23dc47c88fb0f1634ec3fd8803092a043c0f281d5033609840c28036809b1dec2b78307010605e447b80671a7609da01fc659007e194c031403f81261dcc02886fd007e013401d8093000e089c2b7877b00aa1f34326865b0ebe1d7406d80470dda18440718f830b2e23bc47c881d0ff614ec66584150736263462284831dd600c44588229023e)))) (q (q (ReplayFast.packedGroup 6 0x400b837304fe1dcc003801904a209346698f9904ba35340048461044a039c06980e10cc20c3a004c00104fe001c3b98373002e00641288f99049a353412e8cd30b2e00243f685ed0be216ec3288001047a0a8c00380550f3a009c06c82ed0712000c5548aaf13fe28645238427004a1a540eb854d0076057405f402780e62fcc0c840258002001c02a8aa9155e109c0938d84803700042178aa880330aa4111805902d5005e1b9827f0ee6001c007821b002d003e59b800e802f30b43b980190afa2514669821504fe001c1b9806904ba006c06e810b0222005c006401b80321dcc2be8945000209fc003837300d20974328830e803309fc1b9800700d2097400c8cd302b6000437183990fd900660b982e50aee1614593400f801e0ca200bc06b00e1004e0008c7500c21efa004c001039d00160c1807480030004002864d060e00aa000c64d0ca609d432c80250012001400d807b0002005c00380550026010200bc04f0013001400d807b185a196c0048419009a00943bf88f511ee1afc69d865901ca09dc4318a1701762a7a009c2df046e06fa002c00100a201240098275004a00145c8801300ca09d4012800505fe1e0447d880300321cd4004801705961ddc000861111d2196c376865902a22bd401880470a320c0c3d8864d010d00660098275004a001451c806505fe00040288a0b0582032c32d81410c9a299a00bc275004a0014009800100a21d3c5304013800200d400980291ad1004e0098017026e11fc0428035000230b400c82b11ad100662048145006d005e3998117002e1ccc3bb831b1b45005e3998777002e004c02d8da304f2009c33f867d04760064442804b07a60624364404b8e66014c25b40278e661ddc009801700b6368c60b806d0112012c25a84b7011e1474013408f8f260722025c04b1825009e39980270b2102263998777182e004c00b805b004e01b46d182791a86149403d808910d2185c3bb868d16420e9c2574027804e2b82044c1c90f26026a03dc00100a2012608d804880db053c036407188ba11442ff406d8e66004c00b805b00da0e9c672406d8e661ddc009801700b6368c30b8d20806b005c00987330eee000423e8c17165a00d4036812b00b501b6399847d0a16260402c8617079e0f4c1d383a5037218d426b84d3031e031428f833501be11742e9405b8eee016a01ac0351825016e0bd8ced016100d659687330eee11f460b850b0026086401a84af1a7e01b4025c72902f60e9c2ab4035802611f42858b2d067208643998777000200d476e872902f6155c570845f075a164426b84d3020a041c2f68764806b11f428587330eee0c6c6d1817e802f005c18c801311621ddc308804a804f087c10c8777006a226402d800d08aa2b9c10083271739005e00988b10e661ddc00b80270e522ec40bd40278eee368c09a833e802f004c45887330eee005c013806d9b4602541944027804e005c00988b1026e1ccc3bb872904f205ec34783a700a712bc292814f1a85009e00b801302a6304c11d88b10eee1a1c6168275065e1ca430b80950779005e0138153002d009e00988b1026e1ccc3bb84b3096e14840d080ac802f004c45881370e661ddc609861101622b941058829096e12d428e859080271ddc00b8027044206041978027110a1ccc3bb8c1708fa088430c8013185a005c5f5804f04de1bcc03d8bc50c9a3112027c0011ad1009e3998777004e0c446d14027826e1ccc08b4017800e002602780010e9a0142000c27f00021ccc013877908fe00246d181e28013009c3bc80010e6609fc13a800905de0bd417d801705e2014c76e805b11bd014e013827504fe1de4000873308fe1cb432c805300120bd417d82ef002e0bc40b3856d057a06b4143401780120bbc0138275004a014c32c82fb05ea196c13f877900021ccc23f872d000e013c01a836f001a005c0968143086e059c0368071019a0f647b2407188fe15740418e9311f212d43fd84dd01d1005e13a8025060e001c027801715ce157404188f503d61d2c6ee8ed51419014e01382830001002601382750002001c00486630cd21b04238832f011d002613f80270ef20004399847f0e5a002412a8d5b0c76000401380350a6a32b41b7841a80130004013827f0ef21ccc23f872d0c12009c13a80250cb609fc3bc80010e6611fc3968007009e00d430a8613034e04d4029836f06ba0024573855d03d61d2c1538ddd06a62832029c27f0e6e0aa201cc29f0551009e000803918f2000402981370072009c1b9808902361dcc399827f083e054c0358c7b16ee05ac1ca824d15da0aa2035c153069500e6013837301121dcc13f8275007201ac05e84090442071c0a28b3716ee00de5f5803680d70004399802704fe030c01cc0270ee60dcc08d80010e6609fc029804b007201ac07383ab1ab501ae09b806b0d4e15b41d580f280d71dcc1ca8edd0552357c07c4039804e1dcc000827f009604dc13a83730112046c3998b77056e0bec17880391a7e12dc3b083ab192e1ee4068858480d306a414f839480a7009c3b9811b06e60004399827f180618540f6847b094209744b8826d0ebe056a022c61900a5009e013802a807f2dac6bf40278c9a009c02a80010e66031c616803f00420bd410386530cb207b409b824b0036011454a87b3039501160278d7f11ea) (q (ReplayFast.packedGroup 6 0x20c47a88f70d7e34ec6718051004600840324023802e002c03886210376338c028861f0182012434f837f009a00b401b865d004e12fc63880ad07761b440c3826b10963c7c055814680170dfc060805d002e19c400380370d46008c47a88f70d7e34ec67180510062002c32e802680171a8c01188f50d7e1884477881d11ee34ec2b18be1097e31c4120800a8063158c1c0803b09c900be32e802e801711b405683bb00150076001804f002e003c060804d01460cbc025801d006e1a8c56d80a911ea23dc47d805110a234ec40180db00d2019c78f828b00c6070c0088d99015e1e841aa81631d41007619780310006005c32b804b009e003c060805106be00740fa402f84ea00ba009c275002500c613a8034805309d4014401d8d220c1c308801d0dba00ca015c2750006003c0158031006e1a8c00b807511ea1afc0078ce30c3e014432e807280eb09d456d802a806309d40018031009e00ac00c856f0f0223d43c58655004e01cc2798494808b15e405a4043838610e2018c4690006006400b800f0062019c32a806904ea144c015806301c2014402380431966159c1a9804a8087027c04484d4806311a413a803100ce000c0078017003200440218655004e011401c84a70179010e001807100d209d400180110032019c01886550086195400b80b304ea00ac03a809f0112025a022c6dd0c22195c125807b0a8607640f68044812f021c04b40778112023c03b80b7014e003204ac27f0129022e2a9865103da300c15a80e100a5016e04580b080b3016c15f800105aa016412e40ad8d4a317a04bcac50c2a2b1404b861306de0dc40738d2f09b5025607f806d031501de04a805480eb159c56683f680c3184437780ac807f013408680750156035a017c02b004e00dc027807700c211b42b1803f005d02b604a86848137026c60980ad016d0006197800080e301c406240c78e6e307415b40b1810e02c405b407184ea192c038409b8136304a062c0bb0181030e3ce8066816b02d4611400984ea0022060c27500550286044809301c217d4047c0a1011e003205fc01700ae02f632b80508177012434a803680f316ec0408af500f2003203fc07f133a15f2005c00b0e1502062dc808080ab154402a40b78aaa0152058c13500a902b60968054814f04cc02a40a18b8e015204fc5b100a9026e2bf8054813315ec02a409588460152047c5c300a9023621280548117123402a4089890a0152043c77900a900763ba805480170074005405f803a017a042c2d70859007e00f81c4810311f4226407b8eee082a031c2f700c501e63b981b280c7038407e854303ce14c415d872901820fcc219806309b50006000811280ef00040b04075800207f2021c001008501ce00080d480e300040f0406d800222aa035c00105a101a6000844880cf00041924065800203da030c0010345016e00080f480b3000418b4057800239b2029c001061d014600089fe809f000454b404d800224e2025c001148d01260008aa8808300041854039800228c201bc001155d00d600087e8806300043a1402b80022ad2014c0010fd9009e0008a5a804b000453e4019800229b200bc0011431004600089e2801f0004550400780221b7c3b7809900ae001c57a82e51a5e334c1f6862c800f0004008839b082a09d423480070006003a008c003000209d455a800700aa192c348846900222a5c6bf88f510a22a8432b8c2d13fe252450c40118002000c0458a46801f2ad40078dd30119003e000800700aa058455a8dd30a75002600081cf0006000400880070ee609fc1b98027003200e4007820d00d200a4004805515522abc0128243002e15f44a2402580022abc3b980130d961a0a008c27f000e0dcc0138773003200e4034825d0532004200cc02700220dcc3b9800700f2093412e8299000200640038773004e0dcc03c825119a600ac11287d30be217b4126800900221d0c018822f076e0092018c27f0d5e0bc2015c001000e1dcc013837300f209341288cd3003200a413f85bb0fda090c001802a8053004438d802708d20dcc13f8773000e1b8c669817301d6089412c803900d22082013c003000209fc1b982bd03ce00240f08ab503de1dcc60182a90246009c0148cd302b61b2c01587d3003500ae0008aaf0012001c02a835b002d00a6000800904fe0dcc15e81ef0ee6300c1548123156a07840138aaf03ce001c02a82e90afa0b9400b85850656004a013c001000e015423486e3152e374c6698d7f0b2e049a012c003004900461b9827f00220b6400880070ee60dcc03c821b049a09fc05b80010022001c3b9837300f20944669821b0032002413f822508d217b42f88267004e1cb40018ab514fa30b450c877f07ce184c47a84b301b21e2c2138a6d1b36278a013c0070ee60dcc03c825104361c9c04f83af1bd10066039807706e609fc3b980071f3230dc1288078802309fc3b983730022001c01c800f036208340348009000600643658cd30afa0b94410826c804b0004173401980022ad45548c4b1541004613f8373057a1dcc008863d0e59005e0008ab515522a844ff8a97143221345658790802309fc1b9877318060aa4050874906e6300c13f82bd000e016400880810c82334a004c64b001209fc1b982b7057a1dcc32081ef1f320e64009400986e609fc3b9800700ce) (ReplayFast.packedGroup 4 0xcbc00180c11f0623bc40e88f510a2159c01b804b002e042408e8833106a008429e859d0f4a02e402f83b48043000c06080170122308a00fc32f04fe1ddc045802300a6031c31780608037000c060832f000e01bc00d401d84fe000c0608b6b00421e0400c801d0ade013a006c007000600dc060832f0096005c0158005001e11f428380810d4602a456d8439008611dc78f805111ea23ec0dd800d014a018c35f8851100608f4008861f010a30cc75c83b7003e08bc08e855d013216b401d854c802709fc1b980090dda004a011c089012602841b7808e80271dbc197800700fa004a00ec0190182001c3bf87811f0602ec2ae8087013e022400e808d00a90086060800716d61dfc00580ba803b1ddc305809f003a01dc02d8021039a3712010c777095900763bb8089013e026a005c27f0e7a11f46a54007800e0cbc00180be800f192c002846900060014015806700d20cbc13f847d0102025403680c70cae014a002c003009e030400e805d002e003c005804b06be014400380c1009e01742b1878111ea1afc038861f009223e43fd88f71a76032c0dd81c306be0144611804d0cba009c35583bb0cae00dc018809d08da31c40028213007d001e02e80c1000e00dc01486a311d200ba005c003009e030400e805d0ac6005c007800b00e2))) (q (ReplayFast.packedGroup 3 0x28c39e800d009e01943b9847d0a0e16ec28183f309a5003600180050c9e009c39e800b01461dcc3048009007201740038037065e012c00b80c10ac611b43c08c5511f202943fd80151e7a0044012847d0a1a31341e98502800b00240328003000a00ac00580a308fa141c2dd8d3100f10026001800b0146004c00180c1002e003c003803715b623d4428828d014a1afc35180050056002c051861f076e0dcc004807f01c617c42f6822e8017030c0358007000600dc060832f0096005c006865100a2006c134801d001621844678019070a00f41c68045069a1e843d18355003e1c247c18567004210f474f4021800e) (q (ReplayFast.packedGroup 2 0x24032800f0006003400c8017000e0cbc00480390182012c00580a300ba159c62a80b3002202947c188fb1006001401b864f0a2619440288041008e09a414d8120801f00240328003009e0cbc0038029001a0064060800b014601743b98005006e193c5d2802706ea30ec07d400d800a182400180090016) (ReplayFast.packedGroup 0 0x616832f0006005c02580050002015c16b80510022018c02c8066800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h64 h93 h94 h102 h115 h116 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z976 u52 52),Z4046,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1822 u52 52),Z2484⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3661,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u121 Z1257 121),Z4131,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u121 Z2098 121),Z2739⟩,⟨⟨Z553,Z3886,Z553,Z553⟩,Z1416,Z2241,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z752,Z3974,Z752,Z752⟩,Z1604,Z2361,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3415,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u93 Z1048 93),Z4065,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1890,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u65 Z412 65),Z3757,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1319,Z4150,Z1319,Z1319⟩,Z2147,Z2762⟩,⟨⟨Z579,Z3919,Z579,Z579⟩,(R u93 Z1466 93),Z2263,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z821 65),Z3992,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),Z2387,(R u59 Z3229 59)⟩⟩,⟨⟨⟨Z187,Z3512,Z187,Z187⟩,⟨(R u7 Z1120 7),Z4095,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1967 7),(R u116 (R u115 Z2627 115) 116)⟩,⟨⟨Z457,Z3805,Z457,Z457⟩,Z1376,(R Z2192 u41 41),(R Z2800 u102 102)⟩,⟨⟨(R u6 Z651 6),Z3937,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u94 Z1520 94),Z2303,(R u121 Z2982 121)⟩,⟨⟨Z860,Z4010,Z860,Z860⟩,Z1701,Z2418,Z3291⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3615,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1172,Z4113,Z1172,Z1172⟩,Z2011,(R u116 Z2686 116)⟩,⟨⟨Z510,Z3860,Z510,Z510⟩,Z1392,Z2225,Z2835⟩,⟨⟨(R u7 Z706 7),Z3956,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1563 93),Z2331,Z3097⟩,⟨⟨Z926,Z4028,Z926,Z926⟩,Z1746,Z2457,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z995 116),Z4051,(R u116 Z995 116),(R u116 Z995 116)⟩,(R u116 Z1828 116),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3707,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1269,Z4136,Z1269,Z1269⟩,(R u121 Z2106 121),Z2749⟩,⟨⟨Z557,Z3900,Z557,Z557⟩,Z1422,Z2251,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z761,Z3978,Z761,Z761⟩,(R (R Z1611 u30 30) u64 64),Z2368,Z3195⟩⟩,⟨⟨⟨Z88,Z3434,Z88,Z88⟩,⟨(R u6 Z1073 6),Z4069,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1901 u69 69) u102 102),(R u116 Z2568 116)⟩,⟨⟨Z425,Z3761,Z425,Z425⟩,⟨Z1353,Z4159,Z1353,Z1353⟩,Z2158,Z2768⟩,⟨⟨Z610,Z3923,Z610,Z610⟩,(R u93 Z1480 93),Z2268,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z830 65),Z3996,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1675 65),Z2392,Z3240⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1142 71),Z4100,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1978 7),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,Z1380,Z2205,(R Z2805 u102 102)⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u94 Z1526 94),Z2309,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z875,Z4014,Z875,Z875⟩,Z1710,Z2422,Z3295⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1181,Z4118,Z1181,Z1181⟩,Z2023,(R u116 Z2690 116)⟩,⟨⟨Z519,Z3864,Z519,Z519⟩,Z1402,Z2229,Z2840⟩,⟨⟨(R u71 Z721 71),Z3960,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1567,Z2337,(R u121 Z3136 121)⟩,⟨⟨Z935,Z4032,Z935,Z935⟩,(R u115 Z1775 115),(R Z2461 u64 64),Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4055,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u116 Z1839 116),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨(R u1 Z373 1),Z3713,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1295 u30 30) u58 58),Z4140,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,Z2117,Z2753⟩,⟨⟨Z563,Z3906,Z563,Z563⟩,(R u94 (R u93 Z1455 93) 94),Z2255,(R u116 Z2891 116)⟩,⟨⟨Z777,Z3982,Z777,Z777⟩,(R u94 Z1617 94),(R Z2379 u102 102),(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4074,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R u6 Z1918 6),(R u116 Z2579 116)⟩,⟨⟨Z434,Z3775,Z434,Z434⟩,⟨Z1362,Z4163,Z1362,Z1362⟩,Z2165,Z2780⟩,⟨⟨Z619,Z3929,Z619,Z619⟩,(R u94 (R u93 Z1511 93) 94),Z2272,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z837 65),Z4000,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1684 65),Z2409,Z3247⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1152 71),Z4104,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1994 71),(R u116 (R u115 Z2677 115) 116)⟩,⟨⟨Z473,Z3828,Z473,Z473⟩,Z1384,Z2214,Z2810⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1540,Z2323,Z3052⟩,⟨⟨Z886,Z4019,Z886,Z886⟩,Z1722,Z2430,Z3299⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1210,Z4122,Z1210,Z1210⟩,Z2035,Z2700⟩,⟨⟨Z526,Z3874,Z526,Z526⟩,Z1406,Z2233,(R u115 Z2845 115)⟩,⟨⟨(R u71 Z729 71),Z3964,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u93 Z1572 93),Z2342,(R u121 Z3143 121)⟩,⟨⟨Z945,Z4037,Z945,Z945⟩,(R u115 Z1784 115),Z2467,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3385,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u93 Z1039 93),Z4060,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1866,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z403 65),Z3735,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u94 Z1308 94),Z4145,(R u94 Z1308 94),(R u94 Z1308 94)⟩,(R (R Z2141 u41 41) u58 58),Z2757⟩,⟨⟨Z575,Z3910,Z575,Z575⟩,(R u94 (R u93 Z1459 93) 94),Z2259,(R u121 Z2931 121)⟩,⟨⟨Z789,Z3986,Z789,Z789⟩,(R u94 Z1626 94),Z2383,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1102 70),Z4091,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1925 6),(R u116 (R u115 Z2621 115) 116)⟩,⟨⟨Z446,Z3782,Z446,Z446⟩,⟨(R Z1372 u123 123),Z4167,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2169,Z2786⟩,⟨⟨(R u6 Z635 6),Z3933,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u94 (R u93 Z1516 93) 94),Z2278,(R u121 Z2978 121)⟩,⟨⟨Z849,Z4006,Z849,Z849⟩,Z1695,Z2413,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3609,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1158,Z4109,Z1158,Z1158⟩,(R u71 Z2002 71),(R u116 (R u115 Z2681 115) 116)⟩,⟨⟨Z503,Z3832,Z503,Z503⟩,Z1388,(R Z2221 u123 123),Z2821⟩,⟨⟨(R u7 Z694 7),Z3950,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1559,Z2327,(R u116 Z3092 116)⟩,⟨⟨Z897,Z4023,Z897,Z897⟩,(R Z1742 u102 102),Z2435,Z3303⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3654,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4127,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R Z2061 u102 102),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z542,Z3878,Z542,Z542⟩,Z1410,Z2237,(R u115 Z2850 115)⟩,⟨⟨Z745,Z3970,Z745,Z745⟩,Z1578,Z2348,(R u121 (R u93 Z3150 93) 121)⟩,⟨⟨Z963,Z4041,Z963,Z963⟩,Z1799,Z2473,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z977 u52 52),Z4047,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1823 u52 52),Z2485⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3670,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 Z1258 121),Z4132,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u121 Z2100 121),Z2742⟩,⟨⟨Z554,Z3896,Z554,Z554⟩,Z1417,Z2242,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z755,Z3975,Z755,Z755⟩,(R Z1608 u30 30),Z2362,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1053 u69 69),Z4066,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1892,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z417,Z3758,Z417,Z417⟩,⟨Z1322,Z4151,Z1322,Z1322⟩,Z2154,Z2764⟩,⟨⟨Z580,Z3920,Z580,Z580⟩,(R u93 Z1468 93),Z2264,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z824 65),Z3993,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2388,(R u59 Z3230 59)⟩⟩,⟨⟨⟨Z188,Z3514,Z188,Z188⟩,⟨(R u7 Z1127 7),Z4097,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1968 7),(R u116 (R u115 Z2630 115) 116)⟩,⟨⟨Z459,Z3806,Z459,Z459⟩,Z1377,Z2200,(R Z2802 u102 102)⟩,⟨⟨(R u70 Z664 70),Z3938,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u94 Z1522 94),Z2304,Z2998⟩,⟨⟨Z863,Z4011,Z863,Z863⟩,Z1704,Z2419,Z3292⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3616,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1174,Z4114,Z1174,Z1174⟩,Z2016,(R u116 Z2687 116)⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,Z1393,Z2226,(R u115 Z2837 115)⟩,⟨⟨(R u71 Z714 71),Z3957,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u93 Z1564 93),Z2332,(R u116 Z3098 116)⟩,⟨⟨(R u115 Z928 115),Z4029,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1748,(R Z2458 u64 64),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,Z4052,Z998,Z998⟩,(R u116 Z1833 116),(R u121 Z2519 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3708,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R (R Z1291 u25 25) u30 30) u58 58),Z4137,(R (R (R Z1291 u25 25) u30 30) u58 58),(R (R (R Z1291 u25 25) u30 30) u58 58)⟩,(R u121 Z2107 121),Z2750⟩,⟨⟨Z559,Z3901,Z559,Z559⟩,Z1423,Z2252,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,(R Z1612 u64 64),Z2371,Z3196⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3436,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1076 6),Z4070,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1902 u69 69) u102 102),(R u116 Z2570 116)⟩,⟨⟨Z427,Z3762,Z427,Z427⟩,⟨Z1354,Z4160,Z1354,Z1354⟩,Z2160,Z2770⟩,⟨⟨(R u93 Z612 93),Z3924,(R u93 Z612 93),(R u93 Z612 93)⟩,(R u94 (R u93 Z1508 93) 94),Z2269,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z832 65),Z3997,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1676 65),Z2394,Z3241⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3545,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1144 71),Z4101,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1988 71),(R u116 (R u115 Z2674 115) 116)⟩,⟨⟨Z468,Z3825,Z468,Z468⟩,Z1381,Z2207,Z2806⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3943,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R u94 Z1533 94),Z2310,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z876,Z4015,Z876,Z876⟩,Z1716,Z2424,Z3296⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1184,Z4119,Z1184,Z1184⟩,Z2025,(R u116 Z2691 116)⟩,⟨⟨Z521,Z3866,Z521,Z521⟩,Z1403,Z2230,Z2841⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1569,Z2339,(R u121 Z3137 121)⟩,⟨⟨(R u115 Z937 115),Z4033,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u115 Z1778 115),Z2462,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1032 93),Z4056,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1847,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨(R u65 Z396 65),Z3715,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u94 Z1296 94),Z4142,(R u94 Z1296 94),(R u94 Z1296 94)⟩,Z2135,Z2754⟩,⟨⟨Z564,Z3907,Z564,Z564⟩,(R u94 (R u93 Z1456 93) 94),Z2256,(R u116 Z2896 116)⟩,⟨⟨Z784,Z3983,Z784,Z784⟩,Z1618,(R Z2380 u102 102),(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1093 70),Z4075,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1920 6),(R u116 Z2581 116)⟩,⟨⟨Z437,Z3776,Z437,Z437⟩,⟨Z1365,Z4164,Z1365,Z1365⟩,Z2166,Z2781⟩,⟨⟨(R u93 Z622 93),Z3930,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u94 (R u93 Z1512 93) 94),Z2274,(R u121 Z2975 121)⟩,⟨⟨Z840,Z4001,Z840,Z840⟩,(R u65 Z1685 65),Z2410,Z3253⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1153 71),Z4105,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1997 71),(R u116 (R u115 Z2678 115) 116)⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,Z1385,(R Z2217 u123 123),Z2814⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3947,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1541,Z2324,(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨⟨Z892,Z4020,Z892,Z892⟩,Z1727,Z2432,Z3300⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1212,Z4123,Z1212,Z1212⟩,Z2042,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z527,Z3875,Z527,Z527⟩,Z1407,Z2234,Z2846⟩,⟨⟨(R u71 Z730 71),Z3965,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u93 Z1573 93),Z2343,(R u121 (R u93 Z3144 93) 121)⟩,⟨⟨Z951,Z4038,Z951,Z951⟩,(R u115 Z1786 115),Z2468,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3386,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u93 Z1041 93),Z4061,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1869,Z2541⟩,⟨⟨(R u65 Z405 65),Z3737,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1309,Z4146,Z1309,Z1309⟩,(R (R Z2142 u41 41) u58 58),Z2758⟩,⟨⟨Z576,Z3914,Z576,Z576⟩,(R u94 (R u93 Z1460 93) 94),Z2260,(R u121 Z2932 121)⟩,⟨⟨Z792,Z3989,Z792,Z792⟩,(R u94 Z1629 94),Z2384,Z3205⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4092,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1958,(R u116 (R u115 Z2623 115) 116)⟩,⟨⟨Z450,Z3783,Z450,Z450⟩,(R Z1373 u123 123),Z2170,Z2788⟩,⟨⟨(R u6 Z638 6),Z3934,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u94 (R u93 Z1517 93) 94),(R (R Z2297 u41 41) u61 61),(R u121 Z2979 121)⟩,⟨⟨Z854,Z4007,Z854,Z854⟩,Z1696,Z2414,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3610,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z1163,Z4110,Z1163,Z1163⟩,(R u71 Z2003 71),(R u116 (R u115 Z2682 115) 116)⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,Z1389,(R Z2222 u123 123),(R Z2832 u51 51)⟩,⟨⟨(R u7 Z695 7),Z3953,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1560 u29 29),Z2328,(R u116 Z3093 116)⟩,⟨⟨Z898,Z4024,Z898,Z898⟩,Z1743,Z2436,Z3305⟩⟩,⟨⟨⟨Z315,Z3656,Z315,Z315⟩,⟨(R u121 Z1251 121),Z4128,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z2063 u102 102),Z2727⟩,⟨⟨Z550,Z3879,Z550,Z550⟩,Z1411,Z2238,Z2856⟩,⟨⟨Z746,Z3971,Z746,Z746⟩,Z1579,Z2356,Z3158⟩,⟨⟨(R Z973 u52 52),Z4043,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1810,Z2477,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z986 116),Z4048,(R u116 Z986 116),(R u116 Z986 116)⟩,(R Z1824 u52 52),Z2486⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3690,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4133,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u121 Z2102 121),Z2747⟩,⟨⟨Z555,Z3897,Z555,Z555⟩,Z1420,Z2243,(R Z2882 u52 52)⟩,⟨⟨Z758,Z3976,Z758,Z758⟩,(R (R Z1609 u30 30) u64 64),Z2365,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3422,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1057,Z4067,Z1057,Z1057⟩,Z1895,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z421,Z3759,Z421,Z421⟩,⟨Z1339,Z4152,Z1339,Z1339⟩,Z2155,Z2765⟩,⟨⟨Z584,Z3921,Z584,Z584⟩,(R u93 Z1470 93),Z2265,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z826 65),Z3994,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1670 65),Z2389,Z3231⟩⟩,⟨⟨⟨Z189,Z3515,Z189,Z189⟩,⟨(R u7 Z1129 7),Z4098,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1974 7),(R u115 Z2636 115)⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,Z1378,Z2201,(R Z2803 u102 102)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3940,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,(R u94 Z1523 94),Z2305,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z870,Z4012,Z870,Z870⟩,Z1705,Z2420,Z3293⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3617,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1176,Z4115,Z1176,Z1176⟩,Z2019,(R u116 Z2688 116)⟩,⟨⟨Z513,Z3862,Z513,Z513⟩,Z1394,Z2227,(R u115 Z2838 115)⟩,⟨⟨(R u71 Z717 71),Z3958,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1565,Z2333,(R Z3101 u123 123)⟩,⟨⟨(R u115 Z931 115),Z4030,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1751,(R Z2459 u64 64),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z4053,Z1004,Z1004⟩,(R u116 Z1835 116),(R u121 Z2522 121)⟩,⟨⟨Z368,Z3710,Z368,Z368⟩,⟨(R (R (R Z1292 u25 25) u30 30) u58 58),Z4138,(R (R (R Z1292 u25 25) u30 30) u58 58),(R (R (R Z1292 u25 25) u30 30) u58 58)⟩,(R u121 Z2109 121),Z2751⟩,⟨⟨Z560,Z3902,Z560,Z560⟩,Z1426,Z2253,(R u116 Z2886 116)⟩,⟨⟨Z772,Z3980,Z772,Z772⟩,(R (R Z1613 u30 30) u64 64),Z2374,(R u94 Z3197 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3437,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1909 6),Z2573⟩,⟨⟨Z431,Z3763,Z431,Z431⟩,⟨Z1356,Z4161,Z1356,Z1356⟩,Z2163,Z2771⟩,⟨⟨(R u93 Z616 93),Z3925,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u94 (R u93 Z1509 93) 94),Z2270,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u65 Z834 65),Z3998,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1679 65),Z2396,Z3245⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3546,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1148 71),Z4102,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1991 71),(R u116 (R u115 Z2675 115) 116)⟩,⟨⟨Z469,Z3826,Z469,Z469⟩,Z1382,Z2209,Z2808⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1534,Z2315,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z878,Z4016,Z878,Z878⟩,Z1718,Z2425,Z3297⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1193,Z4120,Z1193,Z1193⟩,Z2028,(R u116 Z2693 116)⟩,⟨⟨Z522,Z3868,Z522,Z522⟩,Z1404,Z2231,(R u115 Z2843 115)⟩,⟨⟨(R u71 Z726 71),Z3962,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1570,Z2340,(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨(R u115 Z939 115),Z4035,(R u115 Z939 115),(R u115 Z939 115)⟩,(R u115 Z1780 115),Z2464,Z3316⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u93 Z1035 93),Z4058,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1852,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨(R u65 Z399 65),Z3721,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u94 Z1301 94),Z4143,(R u94 Z1301 94),(R u94 Z1301 94)⟩,(R (R Z2138 u41 41) u58 58),Z2755⟩,⟨⟨Z569,Z3908,Z569,Z569⟩,(R u94 (R u93 Z1457 93) 94),Z2257,(R u116 Z2903 116)⟩,⟨⟨Z786,Z3984,Z786,Z786⟩,Z1619,(R Z2381 u102 102),Z3201⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4076,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u6 Z1921 6),(R u116 Z2583 116)⟩,⟨⟨Z440,Z3778,Z440,Z440⟩,⟨(R Z1370 u123 123),Z4165,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2167,Z2783⟩,⟨⟨(R u93 Z625 93),Z3931,(R u93 Z625 93),(R u93 Z625 93)⟩,(R u94 (R u93 Z1513 93) 94),Z2275,(R u121 Z2976 121)⟩,⟨⟨Z845,Z4002,Z845,Z845⟩,Z1687,Z2411,Z3257⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3569,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1155 71),Z4106,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1999 71),(R u116 (R u115 Z2679 115) 116)⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,Z1386,(R Z2219 u123 123),Z2815⟩,⟨⟨Z686,Z3948,Z686,Z686⟩,Z1543,Z2325,(R u116 Z3089 116)⟩,⟨⟨Z894,Z4021,Z894,Z894⟩,Z1733,Z2433,Z3301⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1213,Z4124,Z1213,Z1213⟩,(R Z2059 u102 102),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z539,Z3876,Z539,Z539⟩,Z1408,Z2235,Z2847⟩,⟨⟨(R u71 Z732 71),Z3966,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u93 Z1575 93),Z2345,(R u121 Z3148 121)⟩,⟨⟨Z952,Z4039,Z952,Z952⟩,(R u115 Z1789 115),Z2470,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3388,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1043,Z4062,Z1043,Z1043⟩,(R Z1875 u5 5),Z2560⟩,⟨⟨(R u65 Z408 65),Z3739,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1310,Z4148,Z1310,Z1310⟩,(R Z2143 u58 58),Z2759⟩,⟨⟨Z577,Z3916,Z577,Z577⟩,(R u94 (R u93 Z1462 93) 94),Z2261,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z795 1),Z3990,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1638,Z2385,Z3211⟩⟩,⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨Z1110,Z4093,Z1110,Z1110⟩,(R u7 Z1962 7),(R u116 (R u115 Z2624 115) 116)⟩,⟨⟨Z451,Z3801,Z451,Z451⟩,(R Z1374 u123 123),Z2188,Z2794⟩,⟨⟨(R u6 Z644 6),Z3935,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u94 Z1518 94),(R (R Z2299 u41 41) u61 61),(R u121 Z2980 121)⟩,⟨⟨Z856,Z4008,Z856,Z856⟩,Z1698,Z2415,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3611,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1168,Z4111,Z1168,Z1168⟩,(R u71 Z2004 71),(R u116 (R u115 Z2683 115) 116)⟩,⟨⟨Z506,Z3858,Z506,Z506⟩,Z1390,Z2223,(R u115 Z2833 115)⟩,⟨⟨(R u7 Z700 7),Z3954,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u93 Z1561 93),Z2329,(R u116 Z3095 116)⟩,⟨⟨(R Z923 u51 51),Z4025,(R Z923 u51 51),(R Z923 u51 51)⟩,(R Z1744 u102 102),Z2450,Z3306⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3658,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u121 Z1252 121),Z4129,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u121 Z2093 121),Z2729⟩,⟨⟨Z551,Z3880,Z551,Z551⟩,Z1414,Z2239,Z2859⟩,⟨⟨Z749,Z3972,Z749,Z749⟩,Z1585,Z2358,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z974 u52 52),Z4044,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1812,Z2482,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z992 116),Z4050,(R u116 Z992 116),(R u116 Z992 116)⟩,(R Z1825 u52 52),Z2487⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3696,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4135,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R u121 Z2104 121),Z2748⟩,⟨⟨Z556,Z3898,Z556,Z556⟩,Z1421,Z2250,(R Z2883 u64 64)⟩,⟨⟨Z760,Z3977,Z760,Z760⟩,(R (R Z1610 u30 30) u64 64),Z2367,Z3187⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3433,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1069 6),Z4068,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1900 u69 69) u102 102),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z424,Z3760,Z424,Z424⟩,⟨Z1351,Z4158,Z1351,Z1351⟩,Z2156,Z2766⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3922,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u93 Z1471 93),Z2266,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z828 65),Z3995,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1673 65),Z2390,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z190,Z3519,Z190,Z190⟩,⟨(R u7 Z1130 7),Z4099,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1976 7),(R u115 Z2639 115)⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,Z1379,Z2203,(R Z2804 u102 102)⟩,⟨⟨(R u70 Z668 70),Z3941,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u94 Z1525 94),Z2306,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z873,Z4013,Z873,Z873⟩,Z1707,Z2421,Z3294⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3618,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1178,Z4116,Z1178,Z1178⟩,Z2022,(R u116 Z2689 116)⟩,⟨⟨Z516,Z3863,Z516,Z516⟩,Z1395,Z2228,(R u115 Z2839 115)⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1566,Z2335,(R u121 Z3132 121)⟩,⟨⟨(R u115 Z933 115),Z4031,(R u115 Z933 115),(R u115 Z933 115)⟩,(R Z1772 u51 51),(R Z2460 u64 64),Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,Z4054,Z1008,Z1008⟩,(R u116 Z1837 116),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z370 1),Z3712,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4139,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2112,Z2752⟩,⟨⟨Z561,Z3904,Z561,Z561⟩,Z1427,Z2254,(R u116 Z2890 116)⟩,⟨⟨Z775,Z3981,Z775,Z775⟩,(R u94 Z1614 94),(R Z2377 u102 102),Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3439,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4073,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1915 6),(R u116 Z2578 116)⟩,⟨⟨Z433,Z3764,Z433,Z433⟩,⟨Z1360,Z4162,Z1360,Z1360⟩,Z2164,Z2778⟩,⟨⟨(R u93 Z618 93),Z3926,(R u93 Z618 93),(R u93 Z618 93)⟩,(R u94 (R u93 Z1510 93) 94),Z2271,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z835 65),Z3999,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1681 65),Z2408,Z3246⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1150 71),Z4103,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1993 71),(R u116 (R u115 Z2676 115) 116)⟩,⟨⟨Z472,Z3827,Z472,Z472⟩,Z1383,Z2211,Z2809⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3945,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1539,Z2317,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z880,Z4017,Z880,Z880⟩,Z1721,Z2427,Z3298⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3635,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1194,Z4121,Z1194,Z1194⟩,Z2033,(R u116 Z2699 116)⟩,⟨⟨Z525,Z3873,Z525,Z525⟩,Z1405,Z2232,(R u115 Z2844 115)⟩,⟨⟨(R u71 Z727 71),Z3963,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u93 Z1571 93),Z2341,(R u121 Z3142 121)⟩,⟨⟨(R u115 Z942 115),Z4036,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1783,Z2466,Z3317⟩⟩⟩,⟨⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨Z1037,Z4059,Z1037,Z1037⟩,Z1860,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z402 65),Z3733,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u94 Z1307 94),Z4144,(R u94 Z1307 94),(R u94 Z1307 94)⟩,(R (R Z2140 u41 41) u58 58),Z2756⟩,⟨⟨Z574,Z3909,Z574,Z574⟩,(R u94 (R u93 Z1458 93) 94),Z2258,Z2909⟩,⟨⟨Z787,Z3985,Z787,Z787⟩,Z1620,Z2382,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3491,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4090,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u6 Z1923 6),Z2592⟩,⟨⟨Z442,Z3780,Z442,Z442⟩,⟨(R Z1371 u123 123),Z4166,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2168,Z2784⟩,⟨⟨(R Z628 u69 69),Z3932,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u94 (R u93 Z1514 93) 94),Z2276,(R u121 Z2977 121)⟩,⟨⟨Z847,Z4005,Z847,Z847⟩,Z1693,Z2412,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3570,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2000 71),(R u116 (R u115 Z2680 115) 116)⟩,⟨⟨Z500,Z3831,Z500,Z500⟩,Z1387,(R Z2220 u123 123),Z2820⟩,⟨⟨(R u7 Z688 7),Z3949,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1544,Z2326,Z3090⟩,⟨⟨Z896,Z4022,Z896,Z896⟩,(R Z1741 u102 102),Z2434,Z3302⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3653,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 Z1246 121),Z4125,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z2060 u102 102),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z540,Z3877,Z540,Z540⟩,Z1409,Z2236,(R u115 Z2849 115)⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,(R u93 Z1576 93),Z2346,(R u121 (R u93 Z3149 93) 121)⟩,⟨⟨Z962,Z4040,Z962,Z962⟩,Z1794,Z2471,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3390,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u93 Z1045 93),Z4064,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1889,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u65 Z409 65),Z3756,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u94 Z1312 94),Z4149,(R u94 Z1312 94),(R u94 Z1312 94)⟩,Z2144,Z2760⟩,⟨⟨Z578,Z3918,Z578,Z578⟩,(R u93 Z1465 93),Z2262,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z798 1),Z3991,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1640,Z2386,(R u59 Z3228 59)⟩⟩,⟨⟨⟨Z162,Z3510,Z162,Z162⟩,⟨(R u7 Z1113 7),Z4094,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1965 7),(R u116 (R u115 Z2626 115) 116)⟩,⟨⟨Z454,Z3803,Z454,Z454⟩,Z1375,(R u59 Z2190 59),Z2797⟩,⟨⟨(R u6 Z648 6),Z3936,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u94 Z1519 94),(R Z2300 u61 61),(R u121 Z2981 121)⟩,⟨⟨Z858,Z4009,Z858,Z858⟩,Z1699,Z2416,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3613,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1170,Z4112,Z1170,Z1170⟩,Z2005,(R u116 Z2684 116)⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,Z1391,Z2224,Z2834⟩,⟨⟨(R u7 Z704 7),Z3955,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1562 93),Z2330,(R u116 Z3096 116)⟩,⟨⟨(R Z924 u51 51),Z4027,(R Z924 u51 51),(R Z924 u51 51)⟩,(R Z1745 u102 102),(R Z2456 u64 64),Z3307⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3660,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4130,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u121 Z2096 121),Z2730⟩,⟨⟨Z552,Z3881,Z552,Z552⟩,Z1415,Z2240,Z2863⟩,⟨⟨Z751,Z3973,Z751,Z751⟩,Z1587,Z2359,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z975 u52 52),Z4045,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1820 u52 52),Z2483,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
